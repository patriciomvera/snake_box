import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s26151 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 98959536521223) (lf 90117) (lf 90117)) (node (lf 33538393350157) (lf 1022418279878557708) (lf 33538393350157) (lf 33538393350157)) (node (lf 8781587041621250719886) (lf 1153043559927758862) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8523800663) (lf 1153043563014766652) (lf 8523800663) (lf 8523800663))) (node (node (lf 113260302033034) (lf 11677319212) (lf 113260302033034) (lf 113260302033034)) (node (lf 103366442524836) (lf 1044959918455324698) (lf 103366442524836) (lf 103366442524836)) (node (lf 2040025) (lf 720658406972850198) (lf 2040025) (lf 2040025)) (lf 9445881521099734106334)) (node (node (lf 102815008776339) (lf 113261777895476) (lf 102815008776339) (lf 102815008776339)) (node (lf 8523341883) (lf 891816086956720188) (lf 8523341883) (lf 8523341883)) (node (lf 1876195) (lf 8191210137324945391642) (lf 1876195) (lf 1876195)) (lf 3309863)) (node (node (lf 8191210140627843104910) (lf 139651802185806) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1908933) (lf 990868890009862156) (lf 1908933) (lf 1908933)) (node (lf 8389501029) (lf 1153035864956862502) (lf 8389501029) (lf 8389501029)) (lf 3490139))) (node (node (node (lf 1597603) (lf 1035940071326973957) (lf 1597603) (lf 1597603)) (node (lf 91277957943850287122169870) (lf 1022425976594284558) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1761491) (lf 828750296124751892) (lf 1761491) (lf 1761491)) (node (lf 13872496543863466033208) (lf 8560280156475442823248) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1812111379) (lf 117655261069356) (lf 1812111379) (lf 1812111379)) (node (lf 1107989974287171734) (lf 140752723378208) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 9224362949183415074970) (lf 882787994900496406) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3547567)) (node (node (lf 103364831690892) (lf 1144013269855240244) (lf 103364831690892) (lf 103364831690892)) (node (lf 17114325151) (lf 1022425980218163268) (lf 17114325151) (lf 17114325151)) (node (lf 57731273252903) (lf 972865486348222496) (lf 57731273252903) (lf 57731273252903)) (lf 3522869)) (node (node (lf 29140078370853) (lf 1035945569556414550) (lf 29140078370853) (lf 29140078370853)) (node (lf 14698537163) (lf 720654007852498958) (lf 14698537163) (lf 14698537163)) (node (lf 7449927759) (lf 972881979022753840) (lf 7449927759) (lf 7449927759)) (lf 3211625))) (node (node (node (lf 9740061028098951397380) (lf 7527055295275178770462) (lf 9740061028098951397380) (lf 9740061028098951397380)) (node (lf 62125695672361) (lf 124808529051668) (lf 62125695672361) (lf 62125695672361)) (node (lf 14765670596) (lf 120952453464084) (lf 14765670596) (lf 14765670596)) (lf 2072827)) (node (node (lf 10256524826167014998022) (lf 8412526041208705155118) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 32439015923739) (lf 1022425978204897318) (lf 32439015923739) (lf 32439015923739)) (node (lf 1826911) (lf 7674728322658879438870) (lf 1826911) (lf 1826911)) (lf 3244303)) (node (node (lf 52231030448159) (lf 138550948364346) (lf 52231030448159) (lf 52231030448159)) (node (lf 4765294659) (lf 1022439175700070488) (lf 4765294659) (lf 4765294659)) (node (lf 66528037642281) (lf 1153025968949411872) (lf 66528037642281) (lf 66528037642281)) (lf 3178821)) (node (node (lf 10847144907794660253702) (lf 126459138850916) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 121510062301325) (lf 1153006176531857422) (lf 121510062301325) (lf 121510062301325)) (node (lf 13577312604388730732592) (lf 140752253059120) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 3539313))) (node (node (node (lf 7453250302387237781643) (lf 119857371365406) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550824083) (lf 1022439171270885398) (lf 12550824083) (lf 12550824083)) (node (lf 122609976631447) (lf 972891874627551252) (lf 122609976631447) (lf 122609976631447)) (lf 1139548160517701820)) (node (node (lf 5972959257) (lf 11677859886) (lf 5972959257) (lf 5972959257)) (node (lf 8389107771) (lf 17180876848) (lf 8389107771) (lf 8389107771)) (node (lf 140202699612367) (lf 738675004505620506) (lf 140202699612367) (lf 140202699612367)) (lf 3195163)) (node (node (lf 122606352326807) (lf 1026932872743518284) (lf 122606352326807) (lf 122606352326807)) (node (lf 56630687948871) (lf 693631311650439180) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941731) (lf 7674674287159932289060) (lf 1941731) (lf 1941731)) (lf 3490127)) (node (node (lf 3154485291) (lf 9150621013826612281444) (lf 3154485291) (lf 3154485291)) (node (lf 52232104534031) (lf 1044913185855242254) (lf 52232104534031) (lf 52232104534031)) (node (lf 2056403) (lf 8560226100085774745656) (lf 2056403) (lf 2056403)) (lf 3416479)))) (node (node (node (node (lf 155655) (lf 125351036813317) (lf 155655) (lf 155655)) (node (lf 90673421184014633310388236) (lf 1022435872064864268) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1712209) (lf 828744798566531092) (lf 1712209) (lf 1712209)) (node (lf 16712130775) (lf 8191246185913173721150) (lf 16712130775) (lf 16712130775))) (node (node (lf 1140973581) (lf 927840484519739436) (lf 1140973581) (lf 1140973581)) (node (lf 12416508055) (lf 1022418281220735008) (lf 12416508055) (lf 12416508055)) (node (lf 104576584825608357357961290) (lf 7305631311597431685142) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 9408965512754617893054)) (node (node (lf 120409073868939) (lf 8412679166894570913844) (lf 120409073868939) (lf 120409073868939)) (node (lf 34638576082975) (lf 1022435875286089788) (lf 34638576082975) (lf 34638576082975)) (node (lf 1876069) (lf 8117504225823265783834) (lf 1876069) (lf 1876069)) (lf 3440941)) (node (node (lf 1297054836638023696) (lf 9150621001731984375886) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 1663051) (lf 8560117989505461846028) (lf 1663051) (lf 1663051)) (node (lf 8389500973) (lf 882806686598234160) (lf 8389500973) (lf 8389500973)) (lf 3162463))) (node (node (node (lf 303109) (lf 15435874309) (lf 303109) (lf 303109)) (node (lf 105015105872015) (lf 124804636262420) (lf 105015105872015) (lf 105015105872015)) (node (lf 14698602707) (lf 990879885126008852) (lf 14698602707) (lf 14698602707)) (node (lf 141303956185305) (lf 1153049062720471132) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10403111059) (lf 15301640236) (lf 10403111059) (lf 10403111059)) (node (lf 3825639449) (lf 846766896543399972) (lf 3825639449) (lf 3825639449)) (node (lf 191321265094732) (lf 999881586956959766) (lf 191321265094732) (lf 191321265094732)) (lf 3227913)) (node (node (lf 120958896783500) (lf 113262180548666) (lf 120958896783500) (lf 120958896783500)) (node (lf 4228358177) (lf 1044959921273897028) (lf 4228358177) (lf 4228358177)) (node (lf 9076870068535266394278) (lf 140748226166816) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3391803)) (node (node (lf 88255274378863047984037892) (lf 125358956118106) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1679437) (lf 140747017977870) (lf 1679437) (lf 1679437)) (node (lf 7449731119) (lf 140750239547440) (lf 7449731119) (lf 7449731119)) (lf 3391851))) (node (node (node (lf 2885787659) (lf 6862999530218191224862) (lf 2885787659) (lf 2885787659)) (node (lf 7583703057) (lf 127558583386132) (lf 7583703057) (lf 7583703057)) (node (lf 52232775721031) (lf 855785088431357972) (lf 52232775721031) (lf 52232775721031)) (lf 2072701)) (node (node (lf 118208171532435) (lf 918829989012013102) (lf 118208171532435) (lf 118208171532435)) (node (lf 94905178115550791936065562) (lf 1044959919260631078) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 69825364451407) (lf 8560226081394077073430) (lf 69825364451407) (lf 69825364451407)) (lf 3178773)) (node (node (lf 34636696870927) (lf 1144016568390123578) (lf 34636696870927) (lf 34636696870927)) (node (lf 55530505150531) (lf 140754334580840) (lf 55530505150531) (lf 55530505150531)) (node (lf 136355080093924) (lf 7969930276531855818784) (lf 136355080093924) (lf 136355080093924)) (lf 3293509)) (node (node (lf 126455515504802) (lf 139653278580836) (lf 126455515504802) (lf 126455515504802)) (node (lf 8707854109071898132676) (lf 7674566188674247294990) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 958515) (lf 8560136028093227171896) (lf 958515) (lf 958515)) (lf 3539315))) (node (node (node (lf 9887797121270329483268) (lf 136350046027806) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 31339638464533) (lf 1022407285701640218) (lf 31339638464533) (lf 31339638464533)) (node (lf 8191327264458147414166) (lf 1044953867785797652) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 14093884496544902529118)) (node (node (lf 50031738707987) (lf 1026916380069101614) (lf 50031738707987) (lf 50031738707987)) (node (lf 4094074925) (lf 1022424879901212728) (lf 4094074925) (lf 4094074925)) (node (lf 122609976598687) (lf 936833390257504282) (lf 122609976598687) (lf 122609976598687)) (lf 3178785)) (node (node (lf 87421577519247) (lf 9150621000632472748108) (lf 87421577519247) (lf 87421577519247)) (node (lf 12027736550504854511622) (lf 7674566187574735667212) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1958115) (lf 7674701308757696561188) (lf 1958115) (lf 1958115)) (lf 3342673)) (node (node (lf 3959808043) (lf 9298276031209849946212) (lf 3959808043) (lf 3959808043)) (node (lf 100949364644900102929465358) (lf 8560117990604973473806) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1126035161941164210) (lf 8560289150480558047288) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 3539325)))) (node (node (node (node (lf 286731) (lf 1026916379263352839) (lf 286731) (lf 286731)) (node (lf 1433647) (lf 124804099375118) (lf 1433647) (lf 1433647)) (node (lf 1513271052884099088) (lf 140747554865172) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 2089207) (lf 1153043563148984382) (lf 2089207) (lf 2089207))) (node (node (lf 2214731789) (lf 13690830892) (lf 2214731789) (lf 2214731789)) (node (lf 12013854871) (lf 1022425977802244128) (lf 12013854871) (lf 12013854871)) (node (lf 104576584825607806998102042) (lf 8560009908611962896406) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 141304291885304)) (node (node (lf 14832378011) (lf 125356405981236) (lf 14832378011) (lf 14832378011)) (node (lf 12819325103) (lf 140750105632828) (lf 12819325103) (lf 12819325103)) (node (lf 107598678076771388835266596) (lf 1153049058291286042) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3359023)) (node (node (lf 3422855203) (lf 125358687682646) (lf 3422855203) (lf 3422855203)) (node (lf 6107553867) (lf 7674701295563557027852) (lf 6107553867) (lf 6107553867)) (node (lf 16980484301) (lf 999900278654697520) (lf 16980484301) (lf 16980484301)) (lf 3375461))) (node (node (node (lf 319495) (lf 1117018059967332359) (lf 319495) (lf 319495)) (node (lf 1071952929991475342) (lf 124805710135316) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14698569875) (lf 882795691481792532) (lf 14698569875) (lf 14698569875)) (lf 1153058410315186392)) (node (node (lf 14161240211) (lf 16912449580) (lf 14161240211) (lf 14161240211)) (node (lf 16711622837) (lf 1022435873675477028) (lf 16711622837) (lf 16711622837)) (node (lf 1810651) (lf 8191183113528157863958) (lf 1810651) (lf 1810651)) (lf 3178765)) (node (node (lf 18144022454287) (lf 9150548933142830039098) (lf 18144022454287) (lf 18144022454287)) (node (lf 4094107697) (lf 1022439174492110918) (lf 4094107697) (lf 4094107697)) (node (lf 62129454243941) (lf 8560118000500578123808) (lf 62129454243941) (lf 62129454243941)) (lf 3522875)) (node (node (lf 15302172834) (lf 138553095848026) (lf 15302172834) (lf 15302172834)) (node (lf 51132727140365) (lf 6789077437138304417806) (lf 51132727140365) (lf 51132727140365)) (node (lf 17114718415) (lf 936857579513495600) (lf 17114718415) (lf 17114718415)) (lf 3539307))) (node (node (node (lf 10403029131) (lf 102265185058846) (lf 10403029131) (lf 10403029131)) (node (lf 1482931) (lf 1022405086409916438) (lf 1482931) (lf 1482931)) (node (lf 103367511432038939215151126) (lf 140749836845076) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 14020088513050138345532)) (node (node (lf 1677910037) (lf 8486430111093989425198) (lf 1677910037) (lf 1677910037)) (node (lf 9224227824150620029098) (lf 104460248924208) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 52232641437727) (lf 1153043560464629782) (lf 52232641437727) (lf 52232641437727)) (lf 3293461)) (node (node (lf 52231030431759) (lf 981896876469731404) (lf 52231030431759) (lf 52231030431759)) (node (lf 1614019) (lf 720652908340871180) (lf 1614019) (lf 1614019)) (node (lf 892971) (lf 1153035864554209312) (lf 892971) (lf 892971)) (lf 3227975)) (node (node (lf 7046766631) (lf 139653412798566) (lf 7046766631) (lf 7046766631)) (node (lf 8707854107422429315212) (lf 8560027918612425900046) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811091) (lf 1153025970560024632) (lf 811091) (lf 811091)) (lf 3424633))) (node (node (node (lf 43433863667727) (lf 9150611968144450551838) (lf 43433863667727) (lf 43433863667727)) (node (lf 93091568025196665124454420) (lf 846761398985261082) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076798001593970114710) (lf 140753058463764) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 115457101795695841518534718)) (node (node (lf 10671579275) (lf 7600896326860307644468) (lf 10671579275) (lf 10671579275)) (node (lf 12685107381) (lf 1022435875017654328) (lf 12685107381) (lf 12685107381)) (node (lf 1004422578034032798) (lf 1044919782925008922) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3195173)) (node (node (lf 122606218076303) (lf 9150548944137946316878) (lf 122606218076303) (lf 122606218076303)) (node (lf 127008023109831) (lf 7231862344203410636812) (lf 127008023109831) (lf 127008023109831)) (node (lf 1859755) (lf 1153049058962374692) (lf 1859755) (lf 1859755)) (lf 3211609)) (node (node (lf 12550791339) (lf 124805308178464) (lf 12550791339) (lf 12550791339)) (node (lf 114912858267791) (lf 7305766415188206534670) (lf 114912858267791) (lf 114912858267791)) (node (lf 8389566565) (lf 1153029269363392572) (lf 8389566565) (lf 8389566565)) (lf 3441023)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12080021511) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 34637770743823) (lf 846754801915494414) (lf 34637770743823) (lf 34637770743823)) (node (lf 1728595) (lf 1044919782924828692) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 1153035867104346182) (lf 2039929) (lf 2039929))) (node (node (lf 5436088337) (lf 13825065004) (lf 5436088337) (lf 5436088337)) (node (lf 855785096216887446) (lf 1022438072430329888) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 122610245001371) (lf 8560036930209727168534) (lf 122610245001371) (lf 122610245001371)) (lf 3195139)) (node (node (lf 12684894349) (lf 138550545711156) (lf 12684894349) (lf 12684894349)) (node (lf 140200551866543) (lf 1022431477373730878) (lf 140200551866543) (lf 140200551866543)) (node (lf 1062977070778040484) (lf 828750296124882976) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3309873)) (node (node (lf 11476983971) (lf 138552827412566) (lf 11476983971) (lf 11476983971)) (node (lf 13758980291) (lf 8560226075896518934540) (lf 13758980291) (lf 13758980291)) (node (lf 8523751535) (lf 999902477677985840) (lf 8523751535) (lf 8523751535)) (lf 3359079))) (node (node (node (lf 204805) (lf 837756396002181150) (lf 204805) (lf 204805)) (node (lf 3288719405) (lf 124807186710548) (lf 3288719405) (lf 3288719405)) (node (lf 14832836805) (lf 107756703318036) (lf 14832836805) (lf 14832836805)) (lf 1024123)) (node (node (lf 10182836929063844724740) (lf 139646433361964) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 34638710399003) (lf 140752723410980) (lf 34638710399003) (lf 34638710399003)) (node (lf 16980353229) (lf 8560136009401529499670) (lf 16980353229) (lf 16980353229)) (lf 3293453)) (node (node (lf 34636831121431) (lf 125356808634426) (lf 34636831121431) (lf 34636831121431)) (node (lf 11806195463340117327904) (lf 1044959922079203408) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 62129454243881) (lf 8560136014899087638560) (lf 62129454243881) (lf 62129454243881)) (lf 3473729)) (node (node (lf 1368103) (lf 9371972930014716657754) (lf 1368103) (lf 1368103)) (node (lf 100344827939109294114947084) (lf 1153003977508569102) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13577312605488510992464) (lf 1044949469739221040) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3441009))) (node (node (node (lf 11476787339) (lf 8412634118803669221406) (lf 11476787339) (lf 11476787339)) (node (lf 1532083) (lf 1022424877619511318) (lf 1532083) (lf 1532083)) (node (lf 135804653084887) (lf 1044939574134423572) (lf 135804653084887) (lf 135804653084887)) (lf 1153060609606910172)) (node (node (lf 2214797333) (lf 119858445107246) (lf 2214797333) (lf 2214797333)) (node (lf 9224227823600260169882) (lf 114357464334384) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12913288357382577569822) (lf 7010483408616565243930) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3227927)) (node (node (lf 105014166282395) (lf 136353133035596) (lf 105014166282395) (lf 105014166282395)) (node (lf 1679557) (lf 1044912086343385100) (lf 1679557) (lf 1679557)) (node (lf 811051) (lf 846766893926055972) (lf 811051) (lf 811051)) (lf 3457357)) (node (node (lf 3825606697) (lf 138555109113976) (lf 3825606697) (lf 3825606697)) (node (lf 44535523139599) (lf 891790796242944014) (lf 44535523139599) (lf 44535523139599)) (node (lf 2023651) (lf 7674737348549831868472) (lf 2023651) (lf 2023651)) (lf 3187075))) (node (node (node (lf 113810124955787) (lf 9298194927933650157598) (lf 113810124955787) (lf 113810124955787)) (node (lf 846777897163571364) (lf 1022425977399590938) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1549304248486510616) (lf 7010456384819777716246) (lf 1549304248486510616) (lf 1549304248486510616)) (lf 141304358887615)) (node (node (lf 14698111123) (lf 918833287546896436) (lf 14698111123) (lf 14698111123)) (node (lf 138551150198964) (lf 140752723574840) (lf 138551150198964) (lf 138551150198964)) (node (lf 827491) (lf 1153022670011826202) (lf 827491) (lf 827491)) (lf 3162407)) (node (node (lf 122608365592727) (lf 126457662455886) (lf 122608365592727) (lf 122608365592727)) (node (lf 1777863) (lf 882782497342357516) (lf 1777863) (lf 1777863)) (node (lf 7584194661) (lf 8560118003799113007142) (lf 7584194661) (lf 7584194661)) (lf 3359067)) (node (node (lf 837765199679471754) (lf 1022405085738827788) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 122609439694991) (lf 1153029266276384782) (lf 122609439694991) (lf 122609439694991)) (node (lf 8523817079) (lf 1153035866433257532) (lf 8523817079) (lf 8523817079)) (lf 10603446277))))) (node (node (node (node (node (lf 155653) (lf 102258474057733) (lf 155653) (lf 155653)) (node (lf 33538124849165) (lf 1022420478901846028) (lf 33538124849165) (lf 33538124849165)) (node (lf 8781650092566125297806) (lf 1153049057485979662) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7986798679) (lf 1153049060572987452) (lf 7986798679) (lf 7986798679))) (node (node (lf 113261375774858) (lf 1135002771930857516) (lf 113261375774858) (lf 113261375774858)) (node (lf 12416606359) (lf 1022407286104293408) (lf 12416606359) (lf 12416606359)) (node (lf 1794139) (lf 6789122477532624715798) (lf 1794139) (lf 1794139)) (lf 9445881521099734106302)) (node (node (lf 102815008776331) (lf 9298086853637220974644) (lf 102815008776331) (lf 102815008776331)) (node (lf 4228243487) (lf 936852083230507068) (lf 4228243487) (lf 4228243487)) (node (lf 1892579) (lf 8560145018799807512602) (lf 1892579) (lf 1892579)) (lf 3326247)) (node (node (lf 1318945) (lf 8486529207877977800782) (lf 1318945) (lf 1318945)) (node (lf 1777873) (lf 1044912086343614476) (lf 1777873) (lf 1777873)) (node (lf 7315693645) (lf 8560280133385698639910) (lf 7315693645) (lf 7315693645)) (lf 3539291))) (node (node (node (lf 106663500726410) (lf 1026938369496236037) (lf 106663500726410) (lf 106663500726410)) (node (lf 91277957943850287122137102) (lf 1022431474152505358) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1794259) (lf 882793492458504212) (lf 1794259) (lf 1794259)) (node (lf 141303956300009) (lf 1153043564356943952) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 3422724115) (lf 1144031961552699436) (lf 3422724115) (lf 3422724115)) (node (lf 1107989973884518550) (lf 1022408385884373028) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 9224371956382669815962) (lf 891795194289455126) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3383707)) (node (node (lf 120957017735308) (lf 112162668904506) (lf 120957017735308) (lf 120957017735308)) (node (lf 140200551768223) (lf 1022431477776384068) (lf 140200551768223) (lf 140200551768223)) (node (lf 108203214782563847118798918) (lf 990879885126139936) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3309881)) (node (node (lf 55528357437477) (lf 9150621006130030886998) (lf 55528357437477) (lf 55528357437477)) (node (lf 13893197963) (lf 78068546961422) (lf 13893197963) (lf 13893197963)) (node (lf 7449927727) (lf 990896377800671280) (lf 7449927727) (lf 7449927727)) (lf 3309929))) (node (node (node (lf 1138699) (lf 95668115193886) (lf 1138699) (lf 1138699)) (node (lf 3288702993) (lf 124809065988116) (lf 3288702993) (lf 3288702993)) (node (lf 14765719748) (lf 122052099309588) (lf 14765719748) (lf 14765719748)) (lf 2089211)) (node (node (lf 84023517438318590189256710) (lf 102266258800686) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 94905178124558541550665770) (lf 1022431475763118118) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 52232909938767) (lf 7969930271034297679894) (lf 52232909938767) (lf 52232909938767)) (lf 3260687)) (node (node (lf 17044242358287) (lf 139650460008506) (lf 17044242358287) (lf 17044242358287)) (node (lf 13356277955) (lf 1044959922616074328) (lf 13356277955) (lf 13356277955)) (node (lf 13282196222757368004648) (lf 7674728328156437577760) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3195205)) (node (node (lf 11745419427) (lf 15301738596) (lf 11745419427) (lf 11745419427)) (node (lf 130306155323533) (lf 720654008926339086) (lf 130306155323533) (lf 130306155323533)) (node (lf 974965) (lf 140752387293232) (lf 974965) (lf 974965)) (lf 3359091))) (node (node (node (lf 1155085) (lf 125354929586206) (lf 1155085) (lf 1155085)) (node (lf 1482805) (lf 1044959918186889238) (lf 1482805) (lf 1482805)) (node (lf 118211661586583) (lf 990906273405468692) (lf 118211661586583) (lf 118211661586583)) (lf 2089087)) (node (node (lf 5973155865) (lf 136351119769646) (lf 5973155865) (lf 5973155865)) (node (lf 33539064504365) (lf 17181925424) (lf 33539064504365) (lf 33539064504365)) (node (lf 122610245034143) (lf 7674584209669826576410) (lf 122610245034143) (lf 122610245034143)) (lf 3244315)) (node (node (lf 105014166282383) (lf 9150611993433217990732) (lf 105014166282383) (lf 105014166282383)) (node (lf 12027664488512300269574) (lf 7674539165976971395084) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 2056429) (lf 8117396144929766834212) (lf 2056429) (lf 2056429)) (lf 3211601)) (node (node (lf 3020251171) (lf 9298194966416557129828) (lf 3020251171) (lf 3020251171)) (node (lf 52232104501263) (lf 140747018207246) (lf 52232104501263) (lf 52232104501263)) (node (lf 1859795) (lf 1153035866164822072) (lf 1859795) (lf 1859795)) (lf 3441021)))) (node (node (node (node (lf 286727) (lf 7516553223) (lf 286727) (lf 286727)) (node (lf 90673421238059478307651596) (lf 1022439170599796748) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 62127843434573) (lf 936831191234035732) (lf 62127843434573) (lf 62127843434573)) (node (lf 2040055) (lf 8191291221909447508030) (lf 2040055) (lf 2040055))) (node (node (lf 2214731791) (lf 12080021548) (lf 2214731791) (lf 2214731791)) (node (lf 16577405079) (lf 846764697520144416) (lf 16577405079) (lf 16577405079)) (node (lf 104576584825608357357961242) (lf 7674566193072293806102) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 141304359002361)) (node (node (lf 8043618172539877081226) (lf 8486466143189543338036) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 69823216705583) (lf 1022438074309378108) (lf 69823216705583) (lf 69823216705583)) (node (lf 57731139018789) (lf 8191291202118238208026) (lf 57731139018789) (lf 57731139018789)) (lf 3457325)) (node (node (lf 1319070) (lf 9298194954321929224270) (lf 1319070) (lf 1319070)) (node (lf 5302231115) (lf 1153022669072302092) (lf 5302231115) (lf 5302231115)) (node (lf 7315497005) (lf 936849882931986480) (lf 7315497005) (lf 7315497005)) (lf 3277151))) (node (node (node (lf 565253) (lf 16912449541) (lf 565253) (lf 565253)) (node (lf 131403384938639) (lf 124804904730644) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134467) (lf 999887084514967572) (lf 14430134467) (lf 14430134467)) (node (lf 141303956185273) (lf 1153049062854688862) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12013723795) (lf 15435874348) (lf 12013723795) (lf 12013723795)) (node (lf 8120639541) (lf 1022420480512458788) (lf 8120639541) (lf 8120639541)) (node (lf 191323345494092) (lf 1044917583901753366) (lf 191323345494092) (lf 191323345494092)) (lf 3260681)) (node (node (lf 120958896832652) (lf 927843785336537146) (lf 120958896832652) (lf 120958896832652)) (node (lf 4228325425) (lf 140752723673156) (lf 4228325425) (lf 4228325425)) (node (lf 9076843046387410583718) (lf 7674674284960909033504) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3440955)) (node (node (lf 88255274414891845003001860) (lf 126458467762266) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535388921869) (lf 5682272792713718054926) (lf 44535388921869) (lf 44535388921869)) (node (lf 17114718439) (lf 936856480001851440) (lf 17114718439) (lf 17114718439)) (lf 3441003))) (node (node (node (lf 5033271307) (lf 98966650126366) (lf 5033271307) (lf 5033271307)) (node (lf 91882494582086001678942224) (lf 138004279394324) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 52232775720983) (lf 936849882931986452) (lf 52232775720983) (lf 52232775720983)) (lf 14020088513050675347548)) (node (node (lf 14429642899) (lf 9150503890549486485550) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124557991190806554) (lf 124806918242352) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 52232909873183) (lf 1153035863883120662) (lf 52232909873183) (lf 52232909873183)) (lf 3195157)) (node (node (lf 52228882915343) (lf 113263388508236) (lf 52228882915343) (lf 52228882915343)) (node (lf 1459208065340948484) (lf 5903597691702104670220) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 909421) (lf 8117504229121800667168) (lf 909421) (lf 909421)) (lf 3342661)) (node (node (lf 2751782949) (lf 15435956326) (lf 2751782949) (lf 2751782949)) (node (lf 8117504253868195217548) (lf 8191075022739054264334) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 974947) (lf 1153024871048380472) (lf 974947) (lf 974947)) (lf 3252619))) (node (node (node (lf 13758472331) (lf 138549069316126) (lf 13758472331) (lf 13758472331)) (node (lf 33538661720085) (lf 1022408385213284378) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798002144061571222) (lf 140751984590868) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 14093884496544902529086)) (node (node (lf 10404224882845061103626) (lf 9298185929530488422446) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 8389107765) (lf 1022425979412856888) (lf 8389107765) (lf 8389107765)) (node (lf 140202699579551) (lf 972862187813339162) (lf 140202699579551) (lf 140202699579551)) (lf 3211553)) (node (node (lf 105014032031895) (lf 117661569302606) (lf 105014032031895) (lf 105014032031895)) (node (lf 14430101703) (lf 8560009903114404757516) (lf 14430101703) (lf 14430101703)) (node (lf 1958091) (lf 8560172045895129923620) (lf 1958091) (lf 1958091)) (lf 3424599)) (node (node (lf 3959775267) (lf 9372063007504822370404) (lf 3959775267) (lf 3959775267)) (node (lf 100949364644899552838074382) (lf 1153022669206519822) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8389599349) (lf 1153049060304551992) (lf 8389599349) (lf 8389599349)) (lf 3359103)))) (node (node (node (node (lf 548875) (lf 918833285130780677) (lf 548875) (lf 548875)) (node (lf 26941189349391) (lf 1022401787338113038) (lf 26941189349391) (lf 26941189349391)) (node (lf 1513271052884082704) (lf 720660604922314772) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 16577781975) (lf 1153049060707205182) (lf 16577781975) (lf 16577781975))) (node (node (lf 3288473613) (lf 112157702848556) (lf 3288473613) (lf 3288473613)) (node (lf 12819161239) (lf 1022431475360464928) (lf 12819161239) (lf 12819161239)) (node (lf 122610379350227) (lf 1153009475603660822) (lf 122610379350227) (lf 122610379350227)) (lf 17249059068)) (node (node (lf 12684845197) (lf 126455917625396) (lf 12684845197) (lf 12684845197)) (node (lf 12819325087) (lf 140752723607612) (lf 12819325087) (lf 12819325087)) (node (lf 130307766132901) (lf 7674584212968361459744) (lf 130307766132901) (lf 130307766132901)) (lf 3408175)) (node (node (lf 11208532131) (lf 126458199326806) (lf 11208532131) (lf 11208532131)) (node (lf 6107521091) (lf 8560145011103226118156) (lf 6107521091) (lf 6107521091)) (node (lf 138554371768524) (lf 1044936275599491120) (lf 138554371768524) (lf 138554371768524)) (lf 3391845))) (node (node (node (lf 581639) (lf 1135032458745249799) (lf 581639) (lf 581639)) (node (lf 1071961176664260750) (lf 15234105364) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14832836819) (lf 1044925280483049492) (lf 14832836819) (lf 14832836819)) (lf 1153058410315186360)) (node (node (lf 945853788618670227) (lf 17046683692) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 16644513972) (lf 1022438072698765348) (lf 16644513972) (lf 16644513972)) (node (lf 139103053766861) (lf 8560117995003019984918) (lf 139103053766861) (lf 139103053766861)) (lf 3195149)) (node (node (lf 34636831121435) (lf 119859250413626) (lf 34636831121435) (lf 34636831121435)) (node (lf 4094107681) (lf 1044959921408114758) (lf 4094107681) (lf 4094107681)) (node (lf 66527500755045) (lf 1153022670414479392) (lf 66527500755045) (lf 66527500755045)) (lf 3350935)) (node (node (lf 125356406513826) (lf 139652607492186) (lf 125356406513826) (lf 125356406513826)) (node (lf 51132458639373) (lf 7010438366023221690382) (lf 51132458639373) (lf 51132458639373)) (node (lf 17114718383) (lf 140750776483888) (lf 17114718383) (lf 17114718383)) (lf 3285391))) (node (node (node (lf 11476770955) (lf 8412553054010376405022) (lf 11476770955) (lf 11476770955)) (node (lf 12550840499) (lf 1022407285433204758) (lf 12550840499) (lf 12550840499)) (node (lf 103367511432038389123694614) (lf 936852081955274772) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 114852565098911132447113276)) (node (node (lf 2214797335) (lf 117659421818926) (lf 2214797335) (lf 2214797335)) (node (lf 9224227824150620029082) (lf 124807723647024) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825364418591) (lf 1153049058022850582) (lf 69825364418591) (lf 69825364418591)) (lf 3326229)) (node (node (lf 86441664369572614550798350) (lf 125358016593996) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 13758931139) (lf 738667307118788620) (lf 13758931139) (lf 13758931139)) (node (lf 909411) (lf 1153043561135718432) (lf 909411) (lf 909411)) (lf 3260743)) (node (node (lf 3288670245) (lf 16643981424) (lf 3288670245) (lf 3288670245)) (node (lf 8707854109071898083468) (lf 1153011674090078222) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 811059) (lf 7674728341350577111096) (lf 811059) (lf 811059)) (lf 3449251))) (node (node (node (lf 81604190059559036492267526) (lf 9298185920734395400222) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 103916265447603) (lf 1022420479841370138) (lf 103916265447603) (lf 103916265447603)) (node (lf 1777753) (lf 5903651740395191353366) (lf 1777753) (lf 1777753)) (lf 141304358953183)) (node (node (lf 12550660251) (lf 7896044232040197341236) (lf 12550660251) (lf 12550660251)) (node (lf 139100906021045) (lf 1022439173552586808) (lf 139100906021045) (lf 139100906021045)) (node (lf 1144036915530088606) (lf 140747823513626) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3260709)) (node (node (lf 122608365592731) (lf 119860592590926) (lf 122608365592731) (lf 122608365592731)) (node (lf 1035945575865442498) (lf 8560027917512914272268) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1663147) (lf 828753594659766310) (lf 1663147) (lf 1663147)) (lf 3227993)) (node (node (lf 11745452171) (lf 138001326563388) (lf 11745452171) (lf 11745452171)) (node (lf 122609573945487) (lf 7674701296663068655630) (lf 122609573945487) (lf 122609573945487)) (node (lf 8389566517) (lf 8560181066288524214332) (lf 8389566517) (lf 8389566517)) (lf 3473791)))) (node (node (node (node (lf 1204363) (lf 12482723845) (lf 1204363) (lf 1204363)) (node (lf 34637770711055) (lf 1022420479036063758) (lf 34637770711055) (lf 34637770711055)) (node (lf 6107619411) (lf 140747823333396) (lf 6107619411) (lf 6107619411)) (node (lf 66527500640313) (lf 1153043563685855302) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5436219409) (lf 1135020364117164076) (lf 5436219409) (lf 5436219409)) (node (lf 1107989974287270054) (lf 1022439171941974048) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 9224371956933029675210) (lf 828744798566744086) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3227907)) (node (node (lf 14832377997) (lf 139650057355316) (lf 14832377997) (lf 14832377997)) (node (lf 140200551866527) (lf 1022435875420307518) (lf 140200551866527) (lf 140200551866527)) (node (lf 1044961022799544484) (lf 855771894291759136) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3375413)) (node (node (lf 8338730055520019054755) (lf 139652339056726) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14698520779) (lf 1153035863212032012) (lf 14698520779) (lf 14698520779)) (node (lf 7584211023) (lf 140750105313328) (lf 7584211023) (lf 7584211023)) (lf 3408231))) (node (node (node (lf 204817) (lf 10603560990) (lf 204817) (lf 204817)) (node (lf 62125695688749) (lf 124807320944660) (lf 62125695688749) (lf 62125695688749)) (node (lf 120960776290500) (lf 108856349163540) (lf 120960776290500) (lf 120960776290500)) (lf 1040507)) (node (node (lf 1243022085866012676) (lf 1144052852273938476) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 33539064487963) (lf 124805710217254) (lf 33539064487963) (lf 33539064487963)) (node (lf 1810637) (lf 1153024868766679062) (lf 1810637) (lf 1810637)) (lf 3326221)) (node (node (lf 52229017165847) (lf 126456320278586) (lf 52229017165847) (lf 52229017165847)) (node (lf 1441185969646010416) (lf 1130531063778312272) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 66527500754985) (lf 1153024869437767712) (lf 66527500754985) (lf 66527500754985)) (lf 3506497)) (node (node (lf 10846892702916925472774) (lf 9371981937213971415130) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 100344827939107644646129676) (lf 5903651735997144842254) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13577312605488510992432) (lf 140751447654448) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3457393))) (node (node (node (lf 13624270987) (lf 113260301500446) (lf 13624270987) (lf 13624270987)) (node (lf 1466531) (lf 1022425977131155478) (lf 1466531) (lf 1466531)) (node (lf 122610110881943) (lf 936856480001851412) (lf 122610110881943) (lf 122610110881943)) (lf 1153060609606910140)) (node (node (lf 3825410069) (lf 9371927869829187059758) (lf 3825410069) (lf 3825410069)) (node (lf 1548349) (lf 127558583386160) (lf 1548349) (lf 1548349)) (node (lf 122610245099727) (lf 7674566195271317061658) (lf 122610245099727) (lf 122610245099727)) (lf 3277079)) (node (node (lf 122606352326811) (lf 138552156323916) (lf 122606352326811) (lf 122606352326811)) (node (lf 1876165) (lf 675616913140924428) (lf 1876165) (lf 1876165)) (node (lf 614443) (lf 936838887815643172) (lf 614443) (lf 614443)) (lf 3408207)) (node (node (lf 7046832169) (lf 139654620758136) (lf 7046832169) (lf 7046832169)) (node (lf 52232238784583) (lf 936826793187737614) (lf 52232238784583) (lf 52232238784583)) (node (lf 2023635) (lf 1153030368606601272) (lf 2023635) (lf 2023635)) (lf 3219847))) (node (node (node (lf 113811198697611) (lf 1144001175227334686) (lf 113811198697611) (lf 113811198697611)) (node (lf 103366442524850) (lf 1022431474957811738) (lf 103366442524850) (lf 103366442524850)) (node (lf 189124053770264) (lf 7674539171474529533974) (lf 189124053770264) (lf 189124053770264)) (lf 141304358756543)) (node (node (lf 12550627467) (lf 9371864822732938641460) (lf 12550627467) (lf 12550627467)) (node (lf 1564735) (lf 855787289937690684) (lf 1564735) (lf 1564735)) (node (lf 843875) (lf 7010609509406131847194) (lf 843875) (lf 843875)) (lf 3211559)) (node (node (lf 122608365592719) (lf 13825343566) (lf 122608365592719) (lf 122608365592719)) (node (lf 1908935) (lf 891789696731316236) (lf 1908935) (lf 1908935)) (node (lf 8389533805) (lf 1153022670817132582) (lf 8389533805) (lf 8389533805)) (lf 3391835)) (node (node (lf 26941055131661) (lf 1022407284762116108) (lf 26941055131661) (lf 26941055131661)) (node (lf 122609439662223) (lf 1153030365788028942) (lf 122609439662223) (lf 122609439662223)) (node (lf 8121147495) (lf 8560262131081817030716) (lf 8121147495) (lf 8121147495)) (lf 10603446279))))) (node (node (node (node (node (lf 548869) (lf 360453) (lf 548869) (lf 548869)) (node (lf 90671650296583557193433100) (lf 1022424876948422668) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8781650092566125265038) (lf 720658405899026452) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17114800375) (lf 7674728344649111994430) (lf 17114800375) (lf 17114800375))) (node (node (lf 113261375897743) (lf 837768490630152236) (lf 113261375897743) (lf 113261375897743)) (node (lf 12819308711) (lf 1022408385615937568) (lf 12819308711) (lf 12819308711)) (node (lf 52233044189211) (lf 6936696430122569564182) (lf 52233044189211) (lf 52233044189211)) (lf 9445881521099733975230)) (node (node (lf 120409073901723) (lf 8043744285419708792884) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523341871) (lf 1022431477239513148) (lf 8523341871) (lf 8523341871)) (node (lf 1859779) (lf 1153025968546758682) (lf 1859779) (lf 1859779)) (lf 3375405)) (node (node (lf 2214846489) (lf 9150611994532729618510) (lf 2214846489) (lf 2214846489)) (node (lf 1908945) (lf 140746883989516) (lf 1908945) (lf 1908945)) (node (lf 7315693613) (lf 1153049059096592422) (lf 7315693613) (lf 7315693613)) (lf 3277149))) (node (node (node (lf 106501) (lf 1026938369496236039) (lf 106501) (lf 106501)) (node (lf 96218744414351) (lf 1022435872199081998) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728707) (lf 936836688792256532) (lf 1728707) (lf 1728707)) (node (lf 141303956299993) (lf 1153049061915164752) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 5570207763) (lf 14630469676) (lf 5570207763) (lf 5570207763)) (node (lf 1515577) (lf 124805575999524) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 936831191234248726) (lf 1810525) (lf 1810525)) (lf 3178761)) (node (node (lf 120958896832666) (lf 7896134307331279798330) (lf 120958896832666) (lf 120958896832666)) (node (lf 4228358201) (lf 1022435875822960708) (lf 4228358201) (lf 4228358201)) (node (lf 108203214782563297027211302) (lf 999887084515098656) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3326265)) (node (node (lf 55528894341157) (lf 9298194958719975735382) (lf 55528894341157) (lf 55528894341157)) (node (lf 14698504387) (lf 936826793187508238) (lf 14698504387) (lf 14698504387)) (node (lf 8523735119) (lf 999903577189630000) (lf 8523735119) (lf 8523735119)) (lf 3342697))) (node (node (node (lf 1006739467) (lf 8412499010814847860766) (lf 1006739467) (lf 1006739467)) (node (lf 7583703085) (lf 124809334456340) (lf 7583703085) (lf 7583703085)) (node (lf 1761367) (lf 127550328537108) (lf 1761367) (lf 1761367)) (lf 2056411)) (node (node (lf 10256777027746147745798) (lf 837765195719196718) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 94905178124558541550665754) (lf 1022435873809694758) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825364451415) (lf 8117504223624242528278) (lf 69825364451415) (lf 69825364451415)) (lf 3293455)) (node (node (lf 34636696870935) (lf 1026922977138868282) (lf 34636696870935) (lf 34636696870935)) (node (lf 14161600707) (lf 1044959923018727518) (lf 14161600707) (lf 14161600707)) (node (lf 136904835916005) (lf 8560172043696106668064) (lf 136904835916005) (lf 136904835916005)) (lf 3227973)) (node (node (lf 15503515811) (lf 136354743648356) (lf 15503515811) (lf 15503515811)) (node (lf 121509793800333) (lf 6789122473134578204686) (lf 121509793800333) (lf 121509793800333)) (node (lf 958563) (lf 140753058463792) (lf 958563) (lf 958563)) (lf 3391859))) (node (node (node (lf 9887652990688889487364) (lf 126454441230366) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 33538930286629) (lf 140754333909014) (lf 33538930286629) (lf 33538930286629)) (node (lf 122609976533143) (lf 1044949469739221012) (lf 122609976533143) (lf 122609976533143)) (lf 69826975227999)) (node (node (lf 1269787) (lf 138550143057966) (lf 1269787) (lf 1269787)) (node (lf 68723570860085) (lf 846777891659677752) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202699612319) (lf 828746997589999642) (lf 140202699612319) (lf 140202699612319)) (lf 3277083)) (node (node (lf 122606352326799) (lf 9371972922318135263308) (lf 122606352326799) (lf 122606352326799)) (node (lf 12027736546106338197510) (lf 720652909414711308) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1941707) (lf 8560118002699601379364) (lf 1941707) (lf 1941707)) (lf 3244369)) (node (node (lf 3959791659) (lf 9371981942711529554020) (lf 3959791659) (lf 3959791659)) (node (lf 100949364644900102929465414) (lf 7674674275065304383502) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1859763) (lf 8560280143281303289912) (lf 1859763) (lf 1859763)) (lf 3473789)))) (node (node (node (node (lf 548871) (lf 11677319175) (lf 548871) (lf 548871)) (node (lf 90673421238057828838834188) (lf 1044959917515800588) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 62127843418129) (lf 972859988789870612) (lf 62127843418129) (lf 62127843418129)) (node (lf 17114783975) (lf 8560226103384309628990) (lf 17114783975) (lf 17114783975))) (node (node (lf 3288473615) (lf 927843783054671916) (lf 3288473615) (lf 3288473615)) (node (lf 12819259559) (lf 1022420480244023328) (lf 12819259559) (lf 12819259559)) (node (lf 104576584825608357357895706) (lf 7969714098252183502870) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 141304291885304)) (node (node (lf 10805797005) (lf 963869283820683316) (lf 10805797005) (lf 10805797005)) (node (lf 69823216705567) (lf 1044938474623098940) (lf 69823216705567) (lf 69823216705567)) (node (lf 107598678076773038304280644) (lf 1153035864151556122) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3506477)) (node (node (lf 1335331) (lf 9298276019115222040654) (lf 1335331) (lf 1335331)) (node (lf 5167996995) (lf 7674692288364302270476) (lf 5167996995) (lf 5167996995)) (node (lf 16980484325) (lf 972878680487821360) (lf 16980484325) (lf 16980484325)) (lf 3318163))) (node (node (node (lf 122887) (lf 17046683653) (lf 122887) (lf 122887)) (node (lf 855780147877691534) (lf 124805307432980) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14430134419) (lf 1044923081459761172) (lf 14430134419) (lf 14430134419)) (lf 141303956054201)) (node (node (lf 14161207443) (lf 917548) (lf 14161207443) (lf 14161207443)) (node (lf 8120639529) (lf 1022424878559035428) (lf 8120639529) (lf 8120639529)) (node (lf 14832853197) (lf 140747555078166) (lf 14832853197) (lf 14832853197)) (lf 3293449)) (node (node (lf 1302559) (lf 117660227125306) (lf 1302559) (lf 1302559)) (node (lf 4228325409) (lf 1022431477910601798) (lf 4228325409) (lf 4228325409)) (node (lf 9076870067985174806694) (lf 7969822190140798730272) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3473723)) (node (node (lf 125906229436579) (lf 14630649946) (lf 125906229436579) (lf 125906229436579)) (node (lf 51132727140421) (lf 5903633721598635327502) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040911055) (lf 990899676335603760) (lf 16040911055) (lf 16040911055)) (lf 3457387))) (node (node (node (lf 1812062219) (lf 8412526032412612132894) (lf 1812062219) (lf 1812062219)) (node (lf 1466419) (lf 17181925396) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 972878680487821332) (lf 48934106488855) (lf 48934106488855)) (lf 14020088513050675347516)) (node (node (lf 14429708439) (lf 9371864819434403758126) (lf 14429708439) (lf 14429708439)) (node (lf 105016045559963) (lf 103360737280048) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825364451359) (lf 8560262110191096102934) (lf 69825364451359) (lf 69825364451359)) (lf 3227925)) (node (node (lf 34636696838159) (lf 117661435084876) (lf 34636696838159) (lf 34636696838159)) (node (lf 1459221259480481796) (lf 639588116121894924) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 893027) (lf 8191291205416773091360) (lf 893027) (lf 893027)) (lf 3162439)) (node (node (lf 3288670247) (lf 136354877866086) (lf 3288670247) (lf 3288670247)) (node (lf 8707800064226900869260) (lf 8560009904213916385294) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974931) (lf 7674701319752812838968) (lf 974931) (lf 974931)) (lf 3375481))) (node (node (node (lf 13691363466) (lf 139648580960286) (lf 13691363466) (lf 13691363466)) (node (lf 93091568025198314593337380) (lf 124804904910874) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076770979996205891734) (lf 1044956066809085972) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 14093884496544902398014)) (node (node (lf 10404368998033136959498) (lf 1135002771931398190) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 8389107757) (lf 1022431476971077688) (lf 8389107757) (lf 8389107757)) (node (lf 140202699514015) (lf 990876586591256602) (lf 140202699514015) (lf 140202699514015)) (lf 3244321)) (node (node (lf 122606218076311) (lf 8412679181188222074958) (lf 122606218076311) (lf 122606218076311)) (node (lf 127007486173379) (lf 1153009474932572172) (lf 127007486173379) (lf 127007486173379)) (node (lf 1958059) (lf 1153035864822644772) (lf 1958059) (lf 1958059)) (lf 3473751)) (node (node (lf 3959775243) (lf 1144040757645934694) (lf 3959775243) (lf 3959775243)) (node (lf 114912858300559) (lf 7674692289463813898254) (lf 114912858300559) (lf 114912858300559)) (node (lf 8121131109) (lf 7674701321951836094524) (lf 8121131109) (lf 8121131109)) (lf 3383707)))) (node (node (node (node (lf 286739) (lf 918833285130780679) (lf 286739) (lf 286739)) (node (lf 26941189316623) (lf 1022405085873045518) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027448525) (lf 84665616777236) (lf 14027448525) (lf 14027448525)) (node (lf 2023655) (lf 8560226106682844512324) (lf 2023655) (lf 2023655))) (node (node (lf 5435957261) (lf 1117004865827602476) (lf 5435957261) (lf 5435957261)) (node (lf 16577454231) (lf 1130517866417356832) (lf 16577454231) (lf 16577454231)) (node (lf 122610379350171) (lf 738672805482364950) (lf 122610379350171) (lf 122610379350171)) (lf 17249059064)) (node (node (lf 14832328845) (lf 12080513076) (lf 14832328845) (lf 14832328845)) (node (lf 17114325179) (lf 140754334220348) (lf 17114325179) (lf 17114325179)) (node (lf 128108474179749) (lf 8560027928508030550048) (lf 128108474179749) (lf 128108474179749)) (lf 3457327)) (node (node (lf 11476967587) (lf 14362214486) (lf 11476967587) (lf 11476967587)) (node (lf 6107521035) (lf 8117504218126684389388) (lf 6107521035) (lf 6107521035)) (node (lf 1957999) (lf 140749836845104) (lf 1957999) (lf 1957999)) (lf 3424613))) (node (node (node (lf 204807) (lf 783713199668428830) (lf 204807) (lf 204807)) (node (lf 1071961176664227982) (lf 124806918242324) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14564352197) (lf 101158828245012) (lf 14564352197) (lf 14564352197)) (lf 1153058410315055288)) (node (node (lf 10182836929063844724740) (lf 1117019159478976556) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1531963) (lf 1022439172210409508) (lf 1531963) (lf 1531963)) (node (lf 14832853197) (lf 7010609507207108591638) (lf 14832853197) (lf 14832853197)) (lf 3244301)) (node (node (lf 52229017165851) (lf 9298140900131284402234) (lf 52229017165851) (lf 52229017165851)) (node (lf 4094042145) (lf 1022435876628267088) (lf 4094042145) (lf 4094042145)) (node (lf 57731273498665) (lf 7010609512704666730528) (lf 57731273498665) (lf 57731273498665)) (lf 3375425)) (node (node (lf 125356406513826) (lf 8486529214475047567450) (lf 125356406513826) (lf 125356406513826)) (node (lf 100344827939109294114947140) (lf 7305586271203111387150) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040714415) (lf 990906273405468720) (lf 16040714415) (lf 16040714415)) (lf 3375473))) (node (node (node (lf 13624254603) (lf 9297996769550045495326) (lf 13624254603) (lf 13624254603)) (node (lf 12148170915) (lf 1022418280549646358) (lf 12148170915) (lf 12148170915)) (node (lf 122610110882003) (lf 1044938474622779412) (lf 122610110882003) (lf 122610110882003)) (lf 141304224653501)) (node (node (lf 3825410071) (lf 8486466139891008454702) (lf 3825410071) (lf 3825410071)) (node (lf 9224227824150619963546) (lf 114355853721648) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825364353055) (lf 720660605996105754) (lf 69825364353055) (lf 69825364353055)) (lf 3162391)) (node (node (lf 88521357615255) (lf 126457528238156) (lf 88521357615255) (lf 88521357615255)) (node (lf 125907840311491) (lf 76969035333644) (lf 125907840311491) (lf 125907840311491)) (node (lf 909387) (lf 1153049058693939232) (lf 909387) (lf 909387)) (lf 3293511)) (node (node (lf 3825541157) (lf 16912449648) (lf 3825541157) (lf 3825541157)) (node (lf 1695823) (lf 1153012773601722382) (lf 1695823) (lf 1695823)) (node (lf 679987) (lf 8560172056890246201400) (lf 679987) (lf 679987)) (lf 3473785))) (node (node (node (lf 81605370651179753903570950) (lf 9371972897029367824414) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 103915996995749) (lf 1022421579353014298) (lf 103915996995749) (lf 103915996995749)) (node (lf 66526426882073) (lf 693636809208578070) (lf 66526426882073) (lf 66526426882073)) (lf 141304358953151)) (node (node (lf 14698143899) (lf 102266661453876) (lf 14698143899) (lf 14698143899)) (node (lf 16980091067) (lf 1044959920468590648) (lf 16980091067) (lf 16980091067)) (node (lf 1144036915530023070) (lf 7674674281662374150170) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3309861)) (node (node (lf 105014031999119) (lf 9298140911126400680014) (lf 105014031999119) (lf 105014031999119)) (node (lf 1630405) (lf 747674507178983436) (lf 1630405) (lf 1630405)) (node (lf 9224444023323630321834) (lf 1044926379994775590) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3277145)) (node (node (lf 12550758563) (lf 124803965157388) (lf 12550758563) (lf 12550758563)) (node (lf 131405666967695) (lf 8191210130727875624974) (lf 131405666967695) (lf 131405666967695)) (node (lf 7852564533) (lf 1153030368875036732) (lf 7852564533) (lf 7852564533)) (lf 3506559)))) (node (node (node (node (lf 1335435) (lf 12482723847) (lf 1335435) (lf 1335435)) (node (lf 91276186993368266130636814) (lf 1022421578547707918) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 6107586627) (lf 738678302235164692) (lf 6107586627) (lf 6107586627)) (node (lf 13872496543863466164312) (lf 1153049061244076102) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1204243) (lf 14362001452) (lf 1204243) (lf 1204243)) (node (lf 1107989974287270038) (lf 1044959918857977888) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 9224371956933029675162) (lf 846759197344661526) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3416479)) (node (node (lf 14832607393) (lf 8486529193584326639668) (lf 14832607393) (lf 14832607393)) (node (lf 12819226783) (lf 1044959920871243838) (lf 12819226783) (lf 12819226783)) (node (lf 1062975421309026468) (lf 882793492458635296) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3424565)) (node (node (lf 1351717) (lf 9150611998930776129622) (lf 1351717) (lf 1351717)) (node (lf 13758980235) (lf 8560262104693537964044) (lf 13758980235) (lf 13758980235)) (node (lf 7584210991) (lf 891817184522125360) (lf 7584210991) (lf 7584210991)) (lf 3424615))) (node (node (node (lf 335889) (lf 1035914782559272990) (lf 335889) (lf 335889)) (node (lf 7583703087) (lf 124807723646996) (lf 7583703087) (lf 7583703087)) (node (lf 14765719762) (lf 114354578391060) (lf 14765719762) (lf 14765719762)) (lf 1007707)) (node (node (lf 1243022086067363844) (lf 7527082325669036064814) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 34638576115755) (lf 846767996055027750) (lf 34638576115755) (lf 34638576115755)) (node (lf 2072797) (lf 8560145016600784257046) (lf 2072797) (lf 2072797)) (lf 3162383)) (node (node (lf 34636831121423) (lf 12483166266) (lf 34636831121423) (lf 34636831121423)) (node (lf 1441185969646010400) (lf 140752723771472) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 66528037642341) (lf 7674701306558673305632) (lf 66528037642341) (lf 66528037642341)) (lf 3522881)) (node (node (lf 88859811084653856798556166) (lf 1144034160576168026) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 112713566560397) (lf 693632411162066958) (lf 112713566560397) (lf 112713566560397)) (node (lf 13577312605488510795824) (lf 999917870841004080) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3482023))) (node (node (node (lf 11476885643) (lf 117658348077086) (lf 11476885643) (lf 11476885643)) (node (lf 1466515) (lf 1022431474689376278) (lf 1466515) (lf 1466515)) (node (lf 119311441649815) (lf 1044943972181000212) (lf 119311441649815) (lf 119311441649815)) (lf 1153060609606779068)) (node (node (lf 5972893717) (lf 125356003328046) (lf 5972893717) (lf 5972893717)) (node (lf 4094124085) (lf 17180680240) (lf 4094124085) (lf 4094124085)) (node (lf 140202699612375) (lf 8191075029336124031002) (lf 140202699612375) (lf 140202699612375)) (lf 3326231)) (node (node (lf 88521357582479) (lf 139651667968076) (lf 88521357582479) (lf 88521357582479)) (node (lf 15369609413) (lf 7674521151578461880332) (lf 15369609413) (lf 15369609413)) (node (lf 109412288176133264657432618) (lf 1044925280483147812) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3440975)) (node (node (lf 7046897705) (lf 139654889193596) (lf 7046897705) (lf 7046897705)) (node (lf 44535523106831) (lf 972855590743572494) (lf 44535523106831) (lf 44535523106831)) (node (lf 2023603) (lf 8117504242315940200504) (lf 2023603) (lf 2023603)) (lf 3375485))) (node (node (node (lf 113811198828687) (lf 918829986595848236) (lf 113811198828687) (lf 113811198828687)) (node (lf 101167217918116) (lf 1022435873004388378) (lf 101167217918116) (lf 101167217918116)) (node (lf 1777879) (lf 8559982887014198624278) (lf 1777879) (lf 1777879)) (lf 140204310257855)) (node (node (lf 14698111115) (lf 7896134304032744914996) (lf 14698111115) (lf 14698111115)) (node (lf 4228341807) (lf 882808887701962812) (lf 4228341807) (lf 4228341807)) (node (lf 811075) (lf 7674692296060883664922) (lf 811075) (lf 811075)) (lf 3227943)) (node (node (lf 7010483411371519295630) (lf 136353267253326) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1712325) (lf 936825693676109836) (lf 1712325) (lf 1712325)) (node (lf 7584194637) (lf 1153024869840420902) (lf 7584194637) (lf 7584194637)) (lf 3440987)) (node (node (lf 33538124898317) (lf 124803965386764) (lf 33538124898317) (lf 33538124898317)) (node (lf 8781650092566125297862) (lf 1153035863346249742) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8121147479) (lf 1153040264479834172) (lf 8121147479) (lf 8121147479)) (lf 95660598984711))))) (node (node (node (node (node (lf 90119) (lf 360455) (lf 90119) (lf 90119)) (node (lf 90673421238059478307651620) (lf 1022431474018287628) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8781650092016033906830) (lf 82466593488916) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130791) (lf 7674737351848366751806) (lf 16712130791) (lf 16712130791))) (node (node (lf 927837191354310794) (lf 918833285130780716) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12819308695) (lf 124805307564064) (lf 12819308695) (lf 12819308695)) (node (lf 52232909840411) (lf 7010483406417541988374) (lf 52232909840411) (lf 52232909840411)) (lf 9445881521099197104318)) (node (node (lf 120409073868947) (lf 117659824472116) (lf 120409073868947) (lf 120409073868947)) (node (lf 8523341855) (lf 972880880249536572) (lf 8523341855) (lf 8523341855)) (node (lf 1859747) (lf 7674728324857902694426) (lf 1859747) (lf 1859747)) (lf 3391789)) (node (node (lf 2214846481) (lf 1035941171509903438) (lf 2214846481) (lf 2214846481)) (node (lf 1908953) (lf 7674674273965792755724) (lf 1908953) (lf 1908953)) (node (lf 8389501005) (lf 855785088431358000) (lf 8389501005) (lf 8389501005)) (lf 3342685))) (node (node (node (lf 172037) (lf 15301640197) (lf 172037) (lf 172037)) (node (lf 105015105904783) (lf 1022439170734014478) (lf 105015105904783) (lf 105015105904783)) (node (lf 1728659) (lf 972865486348091412) (lf 1728659) (lf 1728659)) (node (lf 141303956299961) (lf 1153049062452035672) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1812127763) (lf 1144034160575987756) (lf 1812127763) (lf 1812127763)) (node (lf 3825639465) (lf 1022418281489170468) (lf 3825639465) (lf 3825639465)) (node (lf 68725718605901) (lf 972859988790083606) (lf 68725718605901) (lf 68725718605901)) (lf 3211529)) (node (node (lf 990895282853200012) (lf 8043708259921224646714) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 4228358193) (lf 1022438074846249028) (lf 4228358193) (lf 4228358193)) (node (lf 9076870068535266394310) (lf 1044923081459892256) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3359035)) (node (node (lf 88253503491431971867082756) (lf 1144031961552912470) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14698504331) (lf 1044913185855012878) (lf 14698504331) (lf 14698504331)) (node (lf 8523735087) (lf 1044939574134423600) (lf 8523735087) (lf 8523735087)) (lf 3359083))) (node (node (node (lf 1812045835) (lf 8486285987109820284958) (lf 1812045835) (lf 1812045835)) (node (lf 7583703081) (lf 124809468690452) (lf 7583703081) (lf 7583703081)) (node (lf 48934106587207) (lf 17180262420) (lf 48934106587207) (lf 48934106587207)) (lf 2056379)) (node (node (lf 10671546515) (lf 112161863598126) (lf 10671546515) (lf 10671546515)) (node (lf 94905178124558541550600218) (lf 1022439172344627238) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 52232909938719) (lf 8191291199919214952470) (lf 52232909938719) (lf 52232909938719)) (lf 3326223)) (node (node (lf 52228882915351) (lf 9298185936127558189114) (lf 52228882915351) (lf 52228882915351)) (node (lf 1613893) (lf 140753059471464) (lf 1613893) (lf 1613893)) (node (lf 15638257893) (lf 7674737335355692335136) (lf 15638257893) (lf 15638257893)) (lf 3260741)) (node (node (lf 15503581351) (lf 138553766936676) (lf 15503581351) (lf 15503581351)) (node (lf 130305886822541) (lf 7010483402019495477262) (lf 130305886822541) (lf 130305886822541)) (node (lf 958547) (lf 7674692312553558081592) (lf 958547) (lf 958547)) (lf 3424627))) (node (node (node (lf 9887797105876965343236) (lf 10604118046) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 33538930286613) (lf 1022405086678351898) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076798002144061571270) (lf 140751447654420) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 69826975096895)) (node (node (lf 50031738740763) (lf 139649654702126) (lf 50031738740763) (lf 50031738740763)) (node (lf 68723570860077) (lf 1022420481854636088) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202699579599) (lf 855768595756875802) (lf 140202699579599) (lf 140202699579599)) (lf 3408159)) (node (node (lf 122608365609119) (lf 1035940071998275660) (lf 122608365609119) (lf 122608365609119)) (node (lf 12027736550504384708614) (lf 6789122472035066576908) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1941675) (lf 7010609514903689986084) (lf 1941675) (lf 1941675)) (lf 3260753)) (node (node (lf 3020251147) (lf 1144039658134306916) (lf 3020251147) (lf 3020251147)) (node (lf 100949364581849158054887438) (lf 8191183109130111352846) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1728691) (lf 1153042463234687032) (lf 1728691) (lf 1728691)) (lf 3506557)))) (node (node (node (node (lf 155659) (lf 1026916379263352837) (lf 155659) (lf 155659)) (node (lf 90673421238059478307602444) (lf 140752723214348) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1513254010252525584) (lf 1044917583901540372) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 17114783959) (lf 1153035866567475262) (lf 17114783959) (lf 17114783959))) (node (node (lf 5435957263) (lf 12482723884) (lf 5435957263) (lf 5435957263)) (node (lf 12819259543) (lf 1022424878290599968) (lf 12819259543) (lf 12819259543)) (node (lf 104576584816600607743361050) (lf 8191075027137100775446) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 141304291885304)) (node (node (lf 12684894363) (lf 119858847760436) (lf 12684894363) (lf 12684894363)) (node (lf 69823216607263) (lf 1044959920737026108) (lf 69823216607263) (lf 69823216607263)) (node (lf 107598678076773038304280612) (lf 1153043560733065242) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3522861)) (node (node (lf 2617548835) (lf 119861129461846) (lf 2617548835) (lf 2617548835)) (node (lf 6107537483) (lf 1153024868095590412) (lf 6107537483) (lf 6107537483)) (node (lf 15906676941) (lf 990893079265738800) (lf 15906676941) (lf 15906676941)) (lf 3514795))) (node (node (node (lf 188423) (lf 17046683655) (lf 188423) (lf 188423)) (node (lf 1071961176664260774) (lf 124805575901204) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14698569923) (lf 140748226035732) (lf 14698569923) (lf 14698569923)) (lf 136904835801273)) (node (node (lf 12013756563) (lf 16643981356) (lf 12013756563) (lf 12013756563)) (node (lf 11511308765289616048152) (lf 1022431475628900388) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 16980353243) (lf 7674674279463350894614) (lf 16980353243) (lf 16980353243)) (lf 3326217)) (node (node (lf 18144022454295) (lf 963872582355566650) (lf 18144022454295) (lf 18144022454295)) (node (lf 4228259873) (lf 1022435875957178438) (lf 4228259873) (lf 4228259873)) (node (lf 1908841) (lf 8191183119025716002848) (lf 1908841) (lf 1908841)) (lf 3506491)) (node (node (lf 12080947362) (lf 136354072559706) (lf 12080947362) (lf 12080947362)) (node (lf 44535388872717) (lf 675618012652552206) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911023) (lf 140750642249776) (lf 16040911023) (lf 16040911023)) (lf 3506539))) (node (node (node (lf 9597722763) (lf 8486313008707584557086) (lf 9597722763) (lf 9597722763)) (node (lf 3959857203) (lf 1022401787874983958) (lf 3959857203) (lf 3959857203)) (node (lf 52232641372183) (lf 1044936275599491092) (lf 52232641372183) (lf 52232641372183)) (lf 14020088513050675216444)) (node (node (lf 117658348609682) (lf 113261375242286) (lf 117658348609682) (lf 117658348609682)) (node (lf 105015911276699) (lf 124807186710576) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825364418639) (lf 8560280124589605617686) (lf 69825364418639) (lf 69825364418639)) (lf 3277077)) (node (node (lf 52228882882575) (lf 119860458373196) (lf 52228882882575) (lf 52228882882575)) (node (lf 1459221259950268420) (lf 7674485122781442850828) (lf 1459221259950268420) (lf 1459221259950268420)) (node (lf 893003) (lf 8560226086891635212320) (lf 893003) (lf 893003)) (lf 3211591)) (node (node (lf 3825541159) (lf 138553901154406) (lf 3825541159) (lf 3825541159)) (node (lf 8707854109071898132620) (lf 1153009475066789902) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974899) (lf 8560145035292481929272) (lf 974899) (lf 974899)) (lf 3408249))) (node (node (node (lf 1171471) (lf 8486529181489698734110) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593337364) (lf 1022418280818081818) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798002144061472918) (lf 1044957166320730132) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 14093884496544365527102)) (node (node (lf 10671579283) (lf 1144009971320356910) (lf 10671579283) (lf 10671579283)) (node (lf 68723570810925) (lf 1130517868027969592) (lf 68723570810925) (lf 68723570810925)) (node (lf 1144036915530088654) (lf 999883785980215322) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3277089)) (node (node (lf 105014032031887) (lf 8486466157483194499150) (lf 105014032031887) (lf 105014032031887)) (node (lf 127008023044291) (lf 738667307924226060) (lf 127008023044291) (lf 127008023044291)) (node (lf 1859787) (lf 8560280132286187012132) (lf 1859787) (lf 1859787)) (lf 3178841)) (node (node (lf 11745452195) (lf 9372063008604333998182) (lf 11745452195) (lf 11745452195)) (node (lf 122609573945543) (lf 1153024868229808142) (lf 122609573945543) (lf 122609573945543)) (node (lf 8121131061) (lf 1153025970828460092) (lf 8121131061) (lf 8121131061)) (lf 3408255)))) (node (node (node (node (lf 548883) (lf 12080021509) (lf 548883) (lf 548883)) (node (lf 34637904994319) (lf 124804099604494) (lf 34637904994319) (lf 34637904994319)) (node (lf 14027440332) (lf 855768595756695572) (lf 14027440332) (lf 14027440332)) (node (lf 2023639) (lf 1153049061109858372) (lf 2023639) (lf 2023639))) (node (node (lf 3288604689) (lf 1144026463994478636) (lf 3288604689) (lf 3288604689)) (node (lf 16577257623) (lf 1022435873407041568) (lf 16577257623) (lf 16577257623)) (node (lf 122610245066907) (lf 8560027923010472411158) (lf 122610245066907) (lf 122610245066907)) (lf 17249042680)) (node (node (lf 14832607387) (lf 136351522422836) (lf 14832607387) (lf 14832607387)) (node (lf 105015911243935) (lf 1022424880303865918) (lf 105015911243935) (lf 105015911243935)) (node (lf 1062977070778040516) (lf 8560036935707285307424) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3522863)) (node (node (lf 12013838499) (lf 136353804124246) (lf 12013838499) (lf 12013838499)) (node (lf 13893214411) (lf 8191291194421656813580) (lf 13893214411) (lf 13893214411)) (node (lf 7584211047) (lf 855787287454646320) (lf 7584211047) (lf 7584211047)) (lf 3457381))) (node (node (node (lf 335879) (lf 810734797835304990) (lf 335879) (lf 335879)) (node (lf 8781505959233624260750) (lf 103360737280020) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832787653) (lf 104457765781524) (lf 14832787653) (lf 14832787653)) (lf 1121531562716496056)) (node (node (lf 1243006692703223812) (lf 138546787516460) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 34638710399027) (lf 1044959919126413348) (lf 34638710399027) (lf 34638710399027)) (node (lf 16980353243) (lf 7674692293861860409366) (lf 16980353243) (lf 16980353243)) (lf 3260685)) (node (node (lf 18144022421519) (lf 9371927876426256826426) (lf 18144022421519) (lf 18144022421519)) (node (lf 3825606689) (lf 1022439175163199568) (lf 3825606689) (lf 3825606689)) (node (lf 66528037642343) (lf 7674692299359418548256) (lf 66528037642343) (lf 66528037642343)) (lf 3408193)) (node (node (lf 15302295717) (lf 9298185953719744233562) (lf 15302295717) (lf 15302295717)) (node (lf 100344827885064449117683724) (lf 8191029986742780477454) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 62129454063665) (lf 999913472794427440) (lf 62129454063665) (lf 62129454063665)) (lf 3408241))) (node (node (node (lf 10403045515) (lf 112160789856286) (lf 10403045515) (lf 10403045515)) (node (lf 12148170899) (lf 846759199962005526) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748119) (lf 140750105313300) (lf 119311441748119) (lf 119311441748119)) (lf 141304224522429)) (node (node (lf 5972893719) (lf 963865985285799982) (lf 5972893719) (lf 5972893719)) (node (lf 9224218816401005428890) (lf 124808529051696) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12913148743045081579550) (lf 6936696432321592819738) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3211543)) (node (node (lf 88521357615247) (lf 13691125836) (lf 88521357615247) (lf 88521357615247)) (node (lf 15369543875) (lf 936825693675880460) (lf 15369543875) (lf 15369543875)) (node (lf 909355) (lf 828752495148138532) (lf 909355) (lf 909355)) (lf 3342663)) (node (node (lf 7046766629) (lf 17046683760) (lf 7046766629) (lf 7046766629)) (node (lf 52232238784587) (lf 855761998687109134) (lf 52232238784587) (lf 52232238784587)) (node (lf 111830139851395718072385586) (lf 1153029269094957112) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3539321))) (node (node (node (lf 96217938911371) (lf 9150620975343705309214) (lf 96217938911371) (lf 96217938911371)) (node (lf 103916265447589) (lf 1022424877887946778) (lf 103916265447589) (lf 103916265447589)) (node (lf 189121973370904) (lf 6936669408524805292054) (lf 189121973370904) (lf 189121973370904)) (lf 141304358887647)) (node (node (lf 12550627475) (lf 112162266251316) (lf 12550627475) (lf 12550627475)) (node (lf 16980091061) (lf 1130531062167699512) (lf 16980091061) (lf 16980091061)) (node (lf 1144036915261587614) (lf 8560117997202043240474) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3326245)) (node (node (lf 122606218043535) (lf 125358150811726) (lf 122606218043535) (lf 122606218043535)) (node (lf 1712327) (lf 828739301008605196) (lf 1712327) (lf 1712327)) (node (lf 1941613) (lf 140748628820006) (lf 1941613) (lf 1941613)) (lf 3342681)) (node (node (lf 12550758539) (lf 1022401787203895308) (lf 12550758539) (lf 12550758539)) (node (lf 113813078204559) (lf 1153025967741452302) (lf 113813078204559) (lf 113813078204559)) (node (lf 2023543) (lf 8560226102284798001212) (lf 2023543) (lf 2023543)) (lf 3539327)))) (node (node (node (node (lf 1335443) (lf 1026932871938015239) (lf 1335443) (lf 1335443)) (node (lf 91277957943850287122169894) (lf 1022424877082640398) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6107586579) (lf 87964151709716) (lf 6107586579) (lf 6107586579)) (node (lf 13872496543863466164280) (lf 1153040265822011472) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1543675923) (lf 1035945568885194796) (lf 1543675923) (lf 1543675923)) (node (lf 1107986675349635222) (lf 1130531060557086752) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 9224371956933029609626) (lf 855766396733620246) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3514795)) (node (node (lf 14832607373) (lf 1026919678603984948) (lf 14832607373) (lf 14832607373)) (node (lf 17114325167) (lf 140750239850558) (lf 17114325167) (lf 17114325167)) (node (lf 1892455) (lf 936836688792387616) (lf 1892455) (lf 1892455)) (lf 3473717)) (node (node (lf 29140078338083) (lf 9298185951520720978006) (lf 29140078338083) (lf 29140078338083)) (node (lf 13893198019) (lf 1153049057351761932) (lf 13893198019) (lf 13893198019)) (node (lf 8523735143) (lf 936853181466918960) (lf 8523735143) (lf 8523735143)) (lf 3457383))) (node (node (node (lf 335897) (lf 1134993975837818910) (lf 335897) (lf 335897)) (node (lf 3288703017) (lf 124807857881108) (lf 3288703017) (lf 3288703017)) (node (lf 14497235140) (lf 118753161773076) (lf 14497235140) (lf 14497235140)) (lf 1007675)) (node (node (lf 1237015) (lf 98967723868206) (lf 1237015) (lf 1237015)) (node (lf 34638576050203) (lf 1022424878693253158) (lf 34638576050203) (lf 34638576050203)) (node (lf 16980353229) (lf 1153025968278323222) (lf 16980353229) (lf 16980353229)) (lf 3211535)) (node (node (lf 52229017165839) (lf 136351925076026) (lf 52229017165839) (lf 52229017165839)) (node (lf 1441185969645944864) (lf 140754334384208) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 62129454227497) (lf 8560145022098342395936) (lf 62129454227497) (lf 62129454227497)) (lf 3547567)) (node (node (lf 10847144904496058220550) (lf 9372081016405773746266) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 114912724033677) (lf 7010456380421731205134) (lf 114912724033677) (lf 114912724033677)) (node (lf 13577312605488242360368) (lf 140751984590896) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 3506545))) (node (node (node (lf 13624369291) (lf 8486466131094915432478) (lf 13624369291) (lf 13624369291)) (node (lf 12550824099) (lf 1022435872735952918) (lf 12550824099) (lf 12550824099)) (node (lf 135804250415255) (lf 140750776483860) (lf 135804250415255) (lf 135804250415255)) (lf 9445872513899808129212)) (node (node (lf 3825475609) (lf 126455514972206) (lf 3825475609) (lf 3825475609)) (node (lf 4094124077) (lf 17181728816) (lf 4094124077) (lf 4094124077)) (node (lf 122610245099679) (lf 1153009475872096282) (lf 122610245099679) (lf 122610245099679)) (lf 3162395)) (node (node (lf 105014166282391) (lf 8486529206778466173004) (lf 105014166282391) (lf 105014166282391)) (node (lf 1630279) (lf 8559964867118130970636) (lf 1630279) (lf 1630279)) (node (lf 1958125) (lf 140748494602276) (lf 1958125) (lf 1958125)) (lf 3457359)) (node (node (lf 1400875) (lf 1035953266137808996) (lf 1400875) (lf 1400875)) (node (lf 52232238784527) (lf 999877188910448654) (lf 52232238784527) (lf 52232238784527)) (node (lf 2056419) (lf 8191291218610912624696) (lf 2056419) (lf 2056419)) (lf 3391869))) (node (node (node (lf 95668115988618) (lf 963865983540641836) (lf 95668115988618) (lf 95668115988618)) (node (lf 103366241173668) (lf 1022439171539320858) (lf 103366241173668) (lf 103366241173668)) (node (lf 16711885015) (lf 1153006177068728342) (lf 16711885015) (lf 16711885015)) (lf 140203773386943)) (node (node (lf 14698373275) (lf 8043708256622689763380) (lf 14698373275) (lf 14698373275)) (node (lf 4228341791) (lf 1022424880169648188) (lf 4228341791) (lf 4228341791)) (node (lf 811043) (lf 1153024869035114522) (lf 811043) (lf 811043)) (lf 3260711)) (node (node (lf 8191075032088930599054) (lf 138552290541646) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1777861) (lf 972854491231944716) (lf 1777861) (lf 1777861)) (node (lf 7584194605) (lf 8560226090190170095654) (lf 7584194605) (lf 7584194605)) (lf 3473755)) (node (node (lf 26941055082509) (lf 137998104920076) (lf 26941055082509) (lf 26941055082509)) (node (lf 8191291231262545068174) (lf 1153040261392826382) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8523800679) (lf 1153042463503122492) (lf 8523800679) (lf 8523800679)) (lf 98959536521221))))))
set_option maxRecDepth 524288 in
private def p26151 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3aea7bbcd3b1eeb372c19b8d9a9ee704ac0928f7180a201b27b7c3ed00b6020249ac63d0c7e24d27b6c585034a081a4dfc63d0c7626fa7b5c60908fe18d203cc3a300f20182705c3970805382621185e897eb2fd470583dd1c113bc624086308fd718e477847278c721faa351c6a30e4d3da627c87910e36143c136852f054a18ca7b3c5f10b02193631c864c9ecb0c1c7684e938e3e1c2e3de870a8c9f18e43274e5383d2394a3f5c64d1d261faa3afc7bd0ebd3d8e26286689de33bc43934f618fd21cf419d4ed18c723b443264f59834a3d627afc24f04d93d7621184409eb709b43cbc7970f7a1c7a7acc5f509f2161411c81e105d2143c1038f578f2a1f4c384479d84721e727aac7150e593d4e1288f528e231fb43884f53856209f27a8c1a515553d3e0e58ac89e7b3cf40204f4d9cd21cd23cec1e1043d1d763ce87d30eb93d2e23f84669e931ef43cb46a98f961aa40204f478be2160427c827d04f6067416d850f0c9a3d163ca87d30fc53d0e3b786d58fb21b523e2c7e10f8a175a355c6ab00813d063b886cb8fb61b2a79fc4a712b93cf679586a69e77027c0614f399e722604261899a9e731314264896a9e6f26cc743c973099e263a359ce870d653cd62fa87c78fa61f1c2eb47738f961dca799c6e90d7b1f6435e4f3183123cbe3b987cb0dd93cb63b18f2b8fb61aca794c0cd053d1aae35580b70f661b3a793c47b1d1f010474787749e4b1dcc3e587649e4738ec19d4f2183ca0b9c1634f1f8c8212f43304731858e1cc42484f1d8152033a1a2c345068610ea766c6430b663b32398c7310e7e1e0a78dc6430c1a16ac3414f198c8a12bc32c4e5183ca07ac0d34e2d8c8239423b5c7d30ed51e3e2118e2c8eb7166c205855d0eb60f923b0c78f0ec13c5e39f87308f3f1ef43cf4f158b5201c4789c23904411fae3f587270cd718ec33585cf05853c4673487dc8ac7158c2af83211c5d39b631f82ff01ce3c3c162855b1cd93c3e17f8e3e9d3f13ec74f4f0d8bfe167c3344f0b8ade178c2504f0986c2148a783c5310b75392632385671c913c161768f0384720cfa780c39707913bfe1cd8423095a128277ec2611d893bee17a8647097a1a5432e46df8fb21b7a719ce8f00811ea6323857303ea07dc719475b8f521f843ad47238f1a1c8a351c6a30e093be62cc86688f5b1eb42ae4ef78c1e1a0277ac6390c0219b2761c6470bce097c1308ec309451f7e323849d0bce0b6234ec69d0fbd3bce20585bc9d5b18f41c785871d593bc635187dd0c993bbe1cc85749ddb01f42014eeb86ba0f22774c0f31da93b9e2f3843c8ef31fb43bc466f8c7619ba772c3711c613b8e25e865c9dc316943374edf867e3b763ef87e10e6d3b6e210846a9db307dc0818ebc9daf03cc75ec3130c8e3af274cc64704b23a6276ac64704b20c4c169446f884a109c011446988de176c234439f87460e7c0114ed38c76192c768c7171d9f18ec2ff859f0cd5149627d85249d9b0c643414ecb863e1a0a764c5030a0e07223d3ce470cd11e0635187a70ab91a7e34f87809d5f191c7574e618b0e129c264863b1d92192c3ee86a30ef21fac7304ec989920e442d2863b0b86171c3348e6709113b1e3f0877a9d8b0e9c761c3a500450e661ce83990045399e733877a9d8309142dd4ebf9d461fc275ec25905b13aee282850700453ae630084cf0cd11d663de87589d6f10242014eb58fbe1f843db4eb39c721ed2758c57f1d4216ec38887ed0f693abe17a86609d5b1fbc34e877b0fd61a8c3ee84a70c96171c2444eab8b323aa631d866a9d4f09142de4e9784b2191c18981f11d2d3a96280858d0a311c5e74987ea8d431a8438b4ea38fa61e72750c1e10476087a722ce450ab93a7e1b085249d3b10242de4e9b8aba1dfc3de87ac9d330c4c16846698c7619a274bc0f305b13a563bc8e938fda1f7238ac7bd0e293a4638a87bd0fe53a3e3d986aa9d1b09742f480ad05393a2e0c981b29d131b2c743c7db0dd53a16214849c9d07094c1684e818c2e033a73fc251053938c630a8e3088b3115422c85e89cfb39f468c81dd1a4d39f60ec81db1a6139ee0c981b083f306640fc4e798b5a0e5c2ba4001802600041a54d17839a076c68b43c3878601b273bc011000207540d34e759aaa39ce2db8d509ce330bc33d8c2a9cdf140c321860d0bd11bc63ed86f08e9b1f643a64153861201c40a94e6d8baa123a735c6410b1a196a2a6c54d0ca61f7435187270f860b0c2ac85d68a9b15342a885d705861f1c3e9872a880f16d42034e698fda1c9a733c69d0fdd10c621884a29c9f13e42fa85851c9d145e28085169ccb185c2f44e638c8a0e6c2504e618c7616941c886690b9a122239ec6a10e79397e32885510585136e322842909b60e8424d4e5d8a020d7428e4e5b8be61624177864c9cb3191c12c82d09caf18ec336866f0b86152c3264e4d858a17247264e558fde1ca63f087289ca7093c1614e51897a1962727c1a50a21393616385510c99392e31d87790ef61a8c34e87dd0fde192c2a586689c93096416b4e478aba1fbc722c7e10f51390e2f585870c9939062f782ab0c4138fe31e80e7058d38f611c85a7060a0cec3358e3b8e6a38e63f687ea9c6f162417686509c6b12842f382d69c671284218c42f0862008a718c5030b5e071c2964e2f8c221a22716c4af0935) (q (ReplayFast.packedGroup 6 0x964732502584b2409281ec5ad038a14b281dc0b920731b2c36b4bc782862f1a81bc71d04dd40d617982530cb6159c16b503384b20a72818c1f11d053b360eb8e3286330c640f88ecd0bba0b62817c5eb0c9d40b612c831520164032169c2d305aa17742b68682a057096418a82d2a0531adc3675027849e0b741625025862207c416c5023922a270c0d288aca04317e4336501f849a0b5a7fac60b1fe9407612c83111fdd406e0e382a2a033161c3284fef83e23fbc7c6501785e240561588ffaa0271fd43f3866f0cda152c2e1864aa023039c17f87d8a01f13c42d8900d8c220c54341500b8ada0b623ecc2e10fb1402612c85e89ffb1e0c34f8f170fea3ff2803c5ad0c260dc42935005834a17d428750038ab60b2a7fec30d0cde19b42ab85cf05950c3e1878ffca003173c3384fff85ca1ef27fec5a70cdd3fee128827a8f8718442d987c29ff317ec3e34ff784b607227fac2b10c693fce12882b104f13fc60d2826c9d070bc47414fe385e23f8a7f7c11705b13fb621582d69fd7184c2f44fb98b5a3ee27f4c58712ad3f9e30286849fcb16243254fe384a60b4a71ac5a91c693f86297852880e301c42d482209fbf1e643ee4fdd8d521b027edc26d0e42175a7ecc39709e13f5e29785189fab156c2484fd3884210f21a9c35308753f46129827a9f9f1c5c77a4fcd8d961a927e5c2df03ca0b1a7e4c37f08813f1e1cd84b509413f1612985e89f870bfc7d14fc18bf217ac7254fbf8b0217c43254fbd897e19827ddc1f503ee11ba7dcc37107f93da61cd8f689f6f1e3c2b28f189f6b18342d586809f671624176864c9c97392c244854f0aaa192c38b86689f6339543364faf8a5e0d7c2934fad88e618727d5c7170c993ea60cb81ae9f4f093c1728fa2895b12b42118fa586ba1102228c12f08a13e8e3268f1105893e862d5860d06f20e1c2934f9f884210ea7cecec709113e6e1a5874b00813e662c686589f2f17b428647678ece1f327cac05700fd3e4e24086349f2317b4299861e9f1f0bc416b4f8d83e20b427c3cf8709193e2e12782c49f13015c0434f879d2a194a7c2c3a1084612c424d4f838d321afa7c0c09f018a1b5434d4eeb8b1e3baa7bfc05701013df630286809ed312b4211849a9e8f161c3254e518b1e394279dc5eb1e43161c2538eb11d2a192a784c75f0efd3b2e2c884bf0cb13ac620d84a71d430e3c2444e5f979e04e45dc4e5387221222728c35d0a2d39360f482ca9c7b181471bc5b10d0138d60f087ac87ff15ac1ff4e098bea3da23f6c6391e8d1cc631f87308eb70e2c3ad454d8c7215323f0c6391cbd1f6e11d8eb08863191421847d98c7239323e9c63b1c791f463018f088f97191c71a47c98c8a38223e1c6431d951ef631f8e528f7700bc79d47b3805239423d8c63f1e411ebe31c8e368f57167475042c78c7e0b1a286c4f90a19148e27d8522835300a40d441ab805206aa0d3c029034d0d2e015834a869b00ac1a64065804a0192033c02500cd01a60128068818b00bc06240c3805e030a060c02f018102e601380b880e700b40394075805a01d20dec031037906fe01881be837700c40dd40bd804e02f21a7c02b069d070601881c08177009c05d40b7804e02da1b2c03306c90d9e019836686c700cc1b1436980660da2336c63b0cd91c1e3f087068f271f843c947998fda1eaa3b3c7ed0f311d1e3d987468dff1ecc37f46f38f661bca35bc7b30d6d1b0e3d986c28ea71ecc3b347518f661d4a00cc7cb00311d163e587448dfb1f2c37e46d98f961b62366c7cb0d991cfe3e587508e431cfc390470f8e7e1c3a3d6c7bd0f591e963de87ba8f2b1f4c3e8471d8fa61c723c3c7d30f291cce39987868e971ccc3a547a38e661e923bbc7330eed1da639987688eaf1ccc3ab478d8f1a1e8a38cc78d0e311c063c687008deb1e3437a46998fb61a623a1c7db0e851b863ed86e08f131f643c446f98fb21be22ebc7c90bad1eae3e185d68abb1ec42ae46af8f5e1572356c7ab0ab9010635780408d4f1ab402046a58d4e010234dc6a50081006634d80188d331a6400c4f7b899a0c3407382c50baa18ec163855b0b9e155c338877b8fde1f843bd84909dc318ec77042c38c7e0b0a165c63f05950b1631f82c4859318fc164464b8c72192a329c6390ca5194631c86509c8718e472146718c7619c2246c63d0919124631e8490891318f4244448b8c7a122a247c63d091d143e27c850e8a2313e42884ef78c863bda771c6411dc53ae62d28eb89d0b19147424e838c8e3a0a342c6430d091a0e32186828d0f190c34346818c861a02344c6430d1138be3218e2e893f191424f449d8c8a127216cc64705b1128e32284a28937191424d44a18c8a12823c7c6450f1d1976320865c8337141c0cd452d8a0614b228cc5010a31146e280851a8a57140c29545298a0614a2293c5030a4d0b4632382d085a7191c16942d58c8e0b5216bc64705ad396e31c8e5a8a3b140428e46618c82198232fc6410cbd196e320865a8cb3190432c49358c7224d24dfc639137d3bfe3228efe9e1719147854d85812e026c695405b80b615d205ac041016a1b2c3534d819b0a16dc6c048ed980604c468848b79b8a36fc30d8d94910722dc11e8245110522de4768239116d10b62f480b31ef110ae2b881f703ea17a4215842d00453de62b8856f00c2) (ReplayFast.packedGroup 6 0x42cc067519d851e0a542f45143816e1b2436a9142a3370f542075199813e455a8cbc3ad069546560b48f1ca327113c1b1518f9e561d0c8c751918846127283bc44f20ed463e1d9834b231b004c033518b80661aa28c4c3db081d46060b69180a30f0ecc0335185a166459a839c7650ec61b3479590730171460e2d6852880ab036483c405380a601542ba518188b63c728bfc3df027e01d28bec21b00e545ee1ee8074a2f3050c82646ab804e1aaa8bbc02701ba1aaa1fac16f1f290fb61f683f50ae91d3e3a1874ea2eb16c4344517385ba0bf43de51718bd619328b7c30103ca19aa8b6c0a1213545ae0b68f1ca2d3028413480b8841f00841b681c8840b08142a8820e9e5f06247978476a2cf116c06751658052035c0178ecca2c702848b0c0dd016e3d0423b515f88c2457605680ce8397072c0c781aaa2b70fec7bf507781a2027c0a39076a2b31d44719800506c5455e0c48e89016d45560158e32a2a701340394a319462148451f5151889a298a3c9c7930f35453e8a78acf066e2b9a8a7c333066a2b2a8a6c0571d75417e226808b20bd09961328aa715ce09ac51a514b8116288a8a4c5b71525451e06e8a9684cf099c06d80b8a28b03448a1c09f01813d3e298896895472a8c7a78ab6a283038406c8a42a27f013c03f513d812244ee0238064a273026c0468a2284cb44e451c8265145d44e6133826915552a8e0eb81d1154544d689a86a4a26f024404c8a06a1031aa435286b50d96420289ac6cb017944c62b4856f07fa44c45234ac9809e020a55dcabb15b607345644abb83b6074455d51338db6030a898c503149229045198a310b6e28fc4c3c3db0a42261a514ca3f089a28a2897c0c3225b3d0c23b512b811238ca894c6b30311449e36a80c0a24b140428381b2a24744844e0853d1395448629985371385447e734871aa23b2bb457483af1401446e2858a8ea23300cc0178a5aa22f0fcc836478d8f1a1a9a88ac531168d423e3f7872905893e4e57a833715b53a3e267885a9d0f13544b54af98cc63ce474343bb95422be419b8ade871b2cc45a0844d14c10d262c18349071a0eea5ffc5b109da38ba5fcc5990bf23aa25f5c4c5125920c6017883117712f56747847697a7157c2b382329063423c0188bd5052e0a240198bfb06ea2fac0188bd506f20dec7c98bff2222300c5fc8bd30a3620c2847c03317f60dec601837917fe098c0188bd5001200d401b8ba901721b443918289211e2faa418c61b0a1620c2889c6eb0d9602e283fce8120fd44460c981aea21f17cc2f888c085a3097c0fa82d0a19b17b4866510d8c4e17a2082c1051d86442e08281f705b13b0e2f38ec283ef15cc0fa81f7086142fe18a8e2e8f9b42fc3e6510985e6196a883c4210bd144167d586688fa313ec3e844938bce124c24b87a905b13a5674a848e8c97192c74a8e52a2073ecc75a8ec0a203347c69e832b1a553b0e25183a71d853d8e3008f62a1ff182c80450fd8a7a187273cc5031cf140263239008a1f714c42cb8ec088d313a406684688ecf18743b38522a1f33aa42ab82c2a1ef187c87ac7950f7143ce12282069ebf0aac7af4ec18afe3b02878c7810e0943be8208ea8a1db0aac12787c50f9e187a875c599060241aa874c3611d72133c3f9875f07c9439e2708416a1cb039c81350e388121702870cf4d0675437e321861121bb09442f450db848a0cea86cc1e50585431686287f2a1af1e4c3db505ba0b61fc286ac53d0a1e432c30f50d3897643461ae8e51219f0e1c22150cd8a7a1432865c7930f9d432671c8ea8a18f108c258843ca18b1e942dd50c38bb618da860c60b056239fa85fce390cd142f62f982e50c9942ee7598668a17303fc77f50b78642033a85ac21b037542ce05680ab0bd11b1e3ab86c6a163117406743d3813e02e21e5c3d30aca0f2a84dc341016e426c1a550af803a01b2856c0990dda1d940c4840f025a0f5483650ab842201fa854c091004a00bc04f86aa880b159c2b983ce87ff0ffc20247198b561a22125c6a70e32092a853c61106421a12852c0c1002a06ea851c423096203d424e4e0b8b62382a850c5db0879427e2af856b079d42763088e368d63051c24286b0a1371d2c369509981ba41e284bc6110d09425639a833ca12715ec2f982eb0c9942461289060854318542d781c70a510a6615085dd0531423e30d82aea11b10d42f4508b8d9a1b02057c0af0bd142262d686150a51421e04f80b6a10b010c0325083832e06ca840c0b9001e0192141c28b050617a283fc2910bd141f635a8064a0f740a405b5079814202da3c5c6c30f1541de3dd86d720eb1b2c05b5073801e019a837c04520dd41c679586bea07302e481c80c2a0934124360506f80ea1afc79580668d63011c03280ed0dbe1ac2836c04f010119ae71c8e690cd51cde39b87350e5238e4335506b8c7e41a43d6872d0fe619aa834c5cb0ba6419e75490659caa0b0a831c1b104fd4186305829aa0bf04dc069904d014e1b0436c80c2a0bb013c036505b8f2a187a82cc4c51f81415e237843ea0ab13144d44f459e8a1432829c5cf0585414605380c0a09f02340458d1ea09b013403a504b8132023c5e150498db20302618c027005600a461850478c2a14b2562cb2f158a14845a150458166008a821c1e9044141063ca87f0a07f12ec21e4e658c8e))) (q (q (ReplayFast.packedGroup 6 0x1ae40335277817e06e415152759cf609f2939c60b056218da796c0951e5a019a7c7c2531f1d1ae639186b8a4e3037c8e0526f806200b411145dd8bba18da28cc58f0a3149b62d487ac9fbb413406f8fdca4d714bc15046ff83761bfc36d5269847a167492f904302620cfa672c59719c90ee61c783b8a4cf0c0c0384f2d9e5a103a86dcfb31dba436a932c137031144a60238091225140ee81d80c0a227028406c9112a4c73a240c450bf8a6e17ec30f500b84b20c5480590bea1b70bb486d456d862a15b2930c59b0b75493627d924c8337096c0cd43b588160ed26c6c31d1b19497e17e81e9058d497627d85a10f59496e21485e886ab16843c0402180420d5491a525984ba008a7afc1e505ba081c7498f5ea1ef48ac2dd85cb21ed49462cd9250a4af0b747af4fbd8b223ef292ac331066e34e2929c70b041543562bf81a50a7a435428785cf1eb5494620585b8a1c30b7c87090d89d3b3a741e7524fa0ba048a7f0c59d0e2a1e943d58fe11d81493630187c6a4971c543d2821f0b763f860dc8fe0a4931cb473487150e6a087c19d81b9054a0a6a923c5ab0c1a14a2922c0e70e613bce2d9831f1c5d100e20183890f5934be1d585bc996304fc5eb4855815e042a41fc85505be20fa5f3cd2519aa051c6404bc58b161eb25d8cbb11a5e320c0a78bc497632f9c658813f17613b0e2cd8ef29b1f04fc5d74ce58a6e16ea1e3cce51b2212146c741f783ee3b0c16b43bd877a0f1c2ba50d58af243523ccc7990f21490e2af856b079147568ea82d6a48316742dd523f8c0e14a28e8c31123a148f60208769081d48ee1b780229ab30ba46ac50d78ad6128a80dc5790a6243ec86b90049b1b185480d4d2d9a5a0cac1968d2093cb14dc4f24d2d9b1a0cbc69647df8fbe15cc24f5239a46a0e040d7851885ab03cc16a456d9cb215b471752378afe082a8c4c3b1231148d60d7851ca4671e7c2924ef5860e134c77a4eed8b6a3bb2918c1f1062e0b62917c307099a19b2916c307099a19ba7cecf63083613147ce87eea4573b043c087b4a19b14f42bc8f490e161e94866820b075e1702914c1c70c2a0a8414d852f054a187a913c23d2189066e0f781c30335095e2f382571d8a128a8bcc59d22f110be21783a50935489686285f90662488e29e9221a0b62fe2862c5990af22fe429e90c4a23f0b740d290d9223e3d7a90fc2dd0af2485c35190d8a43b0ba411c921b83c23db290cd00d0ada47f290bc1a503ca43ca8fcc7dd0aae47e290ac4cd01ce19bc33685570aaa173439852139c620dec1504f07847a3c1a908ce5b0e2e0c3a7c3c38f094e3e1a878c23b03c243c4105520fa1ee16ea820d04117f11c3e38787e8a41b3eac754520ba17a3c447ff50d9849e0b8c86c4fed8c8e3fb2723c63b1c8d3cbe0708f2ea413034c8cc5189812a462223cc0dd08f145660199158a2af03648ab442b8c8e10aa3adc57d0eb547ee16e91faa3d302248f451798af645e211ac143046945be16f916ea37f07448df51c7811e471a26cc04d09b1463e048918ea37b034c8de50e997d624ca854c0d3215141a62d290e88aa7154c83447db8b3a1f6a8fac60f23e947ae06d91eaa2d3036c8b451c9811e47228bdc08f22f545fe047917ea40f140486e520581b202da837c08920dd3e462fd8f909f7b0bdc7de50cd8af243328adc17122b5424615890908fa316843e8503d8c2a40f2827c08f209d412e04d904a9fd315ec7f447bb81a21eea418c02d10612ffe1908bfe8e33183438c52038b223ef2900c5b500fa08da723c4fb1c8e3b3a8ffc2dd047a47ea5f3c13702762f9a7b0c2eb047a3d8484951fd862a39628f2c25723c93d7e2f78f5ea3f70bf48709172a3f339a416151f78a96154483351f58b561c64232852c8d37026c34d51f3809e41b42da807ea3e342bc0d851ef805e035c35445178a2e06c2115c1f30456016a8f6c3f302e23dfa3a2c5b508010d2e01587450d5200341a551e38112478a8f5c269017947a61d9906ea3cf04c48a9405f80be01742ba51e584aa008a8f1c3df027e41ba218c05300d9041e218810700453f163238fc4a3c316cc1918682a3bf03ec07b8eba876b0e2c1da4eb59d6a16f28bcc23d0b7508d68bc80a7209108b611a856d045908862ce8220a3bb0c4c7f151db8a8a0a828ecc85b09d625aa8ebc58d0cc147562b38660a3a71f947a48510a3a309647c6510b8bce124c88551cf8abe1a226acc1a51ab1464e2728684a287027c8a1518d86820f6c8c9508781a2421a740ce8122be17a28c4d18907b646323c6cf2b235d02c63c68542815f02c405751cd8762472e02291ca9cbb163c72e51bf843646fa8e5c08900cd44a68948066a39301348bd5127a24e1a6a890d1211395471e0a4917aa38b05840c5511782ee445a8e1c3fb02ca41b28e0ce330dde06228dfc5210381189631290b2a37b04bc0c451bb8d8201d28dcc01b00d946d601986aaa0eb1bac0c450578036007c82b41b3a36a06ca23cc47920ea1dc2889d113031146de3a1834ca36b098c05c428b851609ea8d9c16503151e2e36680b689b3023c1ef848500ea1e2c26c51b1812a0ebc03351af808e019a8d6c0d9027646628d5c60f09ce45d28c6c7650ec61cfc795918d06c546a62428860a34f108c250514381a2450a8d2c1551e39468e0ad818aa34301140448074a33f) (ReplayFast.packedGroup 6 0x4e4e3e188e2906b091441a5391871e391200cc6cd003200d405c538f8836039c24847b185ce1ec47888f668dcf1754248415381ce0e440a986e71d8e1ca424885d51c991d9e2fe83610b421d9a76ecfb31dba3c1271ac4f91c694e361e4811f079943f617082c6a08317e482090fc8ecf14cc3b35327813602541054e358b0a38d281ec30120a53ee638b866e81974c9c1b88fb9207a032c1cf50538cde19b42ab905287ef15cc1fb8236a4ef49dc229538b89ca4a229c4c1e924d94e1e2638996a70b02648e053839e2e1fdc77050018c7616941c587ad0e5a1fcc80082c2a70316143d6476d8eda114a9bfc53110ed4df638b8f66a6f71664337537984760882957d2af135d4dde29887d0a6eb131c75852a189da38da86bd2a109ca03d486b531785c2497c78891708a4b00cc0188524a0b717e482d9316a2f31f943d2917887fb0de41fe449b8742138424d53738c1218da9b8c35724b1215602f8854a6df40a4843536d81524dae02b810aa6d3300409b8cd0a6cf0aac2f7861e89c70e84271878ea6cb091476153638c1618da9b0c0f51dfd4bc619092f08cd317e4334446989763eb20ccc199053d0dae274807d26be0dac234535f86f20e0c1ff535d833a3a92235c42108fe11aa9adc3af0409429636c86fd21494aae02280729ba30cbc6e840b581ba028405a47cb8f9612dc9555359898e3c829abc2f11fa14d5620d84c31ca54d4e1ae8442a6a306742978ea49e7b3cf489e534f8f4a1cb29a6c09f0d554d2e1c787aca6933a948888528a68f12f48eb534585ee3b8a7bdc30d1ef54c4e2809312a56318f4958531986364c6299cc64121b900862c78020a44f0c1491351c7809a471a26cc14b09b1133e30084ce9f5f19147d745258bfe1492081c571020540162c290048f9712dc17a80ff26721f2a7adc585200a06947ad50cb8b0a14cc80290cb1f214d0e06c86aa9def157c77b52958c1a4a527edc4f91fb54d0620483cea67f1a8c161440780fa101a7edc1a51fb540e604f9038a67b07a41614ec38afa3b0a993c613264d4cee30c9336a673159433052e1896e4b8299bc4bd2599400e3948ec720054cd62d28bc49f5b39441ae852f1f5a10ea897c0d7225d400e8018490a66718fc0f2857f0f5943f62f690fca6631e542ac5215868e11027bdcf7b1caa4852997cf170fee1cbc34f841b098a19c4996c55509214cae29b87d0a65312bc8c8532786e211c2264c5a5099219c2267c5a5099e19c2093c06b01e2049a992d1f7241908260f0823b04113ebe2818faea6474c8c161531ba6361fca991cf110ca5427e2af909f06fa0f42919c57d047634bc1044fdf89f23f7c7df50378b3216944bd4feba06e1f8a7d7c4291fd516e61c585b91f5e0f923b6d2330ed94c8607a92e2a63f0bbc906531d83e20b5617a82d4a63718fc0f28bc587162f1298cc4e502094c5e2fc8ef89ccf399c7b153158b323d8a989c5030a922d1a988ce7b053d3d5e7ab8f6ca4fb185493e530f8f2e09c2228c4d308a106062608180a0cf0c2c2d381e920cd4c362148e64a6170bdc33053098ae608ca983c06f046d1e467348790a60b16a41c58780a4db0e4493653038c224c06341868525ff16c427852fd83860a6a97dce391cd243e21aac4fb06a914962cf8524a5f3131442e52f7a3a20b440e452f5879e252a979c53d13814bc630892d8a5df15e43d652ed824a04ac028810aa5d7256c4bf840b13a94b9e97388f6a5d31374779525984b64962970c0f525c14b9e48a840b12014b968b78704a5c70e84271849ea5c3137c74252bf855617e495f52df84ea17a296ec72924f2391296dc49b022e128a96cc6970d094b5e38a9266a5ab16941c5906aa5a7139477952d189c245d2967c30525852f5e68d8c9f026e2f5a966c6950cb93ff607384cd1ffa122a965c4d3131d4b268ff88c6a58f4a74456823911c14af695e88f505d625022a9c63b0aa54b1617a8ee89d4f15fc75352c38b4e3aa2747c4d310c13a1e74384d31d1d3a1e743885ca58316642bd920ca57f0ba43e945598e5615622a9c5530bae1f1c78b85598fe243e22a9c5590aa54ace9598943060a230a95bd2b7257e13542668972a57f26cc2658980a57b0b8416e8918a5772fbc09f8d3aa5734ae448c82e911614ae617582ed11154ade43688610992216a95ac4c91251477607991dca5670c0417e88e6a56313ec1c88354a543139495052af89c238da8c9c6110642464a956c0f309e13d861558f60a55703fc3d452a986424a9e3088682a1cb0bfc87252a585fe0b0a8ecd1d910b6139c42e51d9825a13b48ec52a38722039c17f84cb0e614a861908e2ea53f0c842758e2ea53b091411e888082ff05f433d817ea077027c068903aa53713b48ba5299847247ea94bc2f523a1435615590d4a52b16ac2935241847a4902943c60f0b664a1a949c2ab12291f0617e87b70f6a1f0439487110e7a49a2948c32309da1c62947c23d251d47fe15591fea50f13ac943528f8b3a16f286ac2e921a94a1618d9284a51b183c233528b89823bca944c5b3250f0c8c34452538b123ecc11c81e124a61f927fcc4fb1ff13ca630b8f2882073af408181011d7510ae30b842aa50b03cc7f152839cd249e2940c56f0bd149fe304825308563e3a12bc25504ad49f62d68526a4f747942f452798ab2174c16146b9855e)) (q (ReplayFast.packedGroup 6 0x1e0a741c59b0b3a165c4be88e3252227323c1c78124561c14297935d21e512360f283d18afe48aa1ccc73b091a256474184a50f0617cc2f88917138a163c1ae8e5d088206b4213846f073201ac1e847838e7619243c188e30d2e1f0a160c41b0c7e493416092b08f071cec7c7886917fe25f4010893f05c20bf43c18f058c7e19343f287dd25064e22741cf8f10d21cec3248e83132e13ac7824f8f915e008449f82ff01ce1cec246895905c207942c48fcb0f621cb44e2870b1cba067487989d28fd71fac16447af8ba217142e585d30a991236010893f05c2129c2c3838f056e1a7c010893f1f1e21a4073848d091e1ebc2e385d505f63e8a7c7cf8f094e161c010893f056e1a7c2e485f30be2245c4e288af03ca3eac4cb935512fa097c1618f170fd219427d5c6430c1e10849034f8f894e161c010893f05c2192432987dd1cd23e3c2ea841b132e13ac307928725b2238c17d933c9f1f129c1c78649056e1a7c24484c11d06265c782c60f06424b62741c2b70d3e4d547414ee190d24c844be4d05a2e64d3c92043b98b0e129c1dc47bf804224fc0f287bf0e5a3c5c734870b0f4a1fdc39a84b709aa276c4e982ff05be09142bf8207067606741528fbd05ee256413c93650bce126c4be44d5804224fc1868ee109aa134c4be84db132d1efe25b8021127e1efc17f8fcb01ca3c2c58fc42321bd1efe17b92cc8f071624457473b93a6276c010893f0af61664457872783ca0b9c180870d8e4e1c342e490648e1b3aa42e1872685773c6c0e442b78576276415b872f004224fc34b82e1115e079416182fd06022c7c47142bb804224fc78282bb13b60adc3978021127e0c0416182df115d0aee15d89170e5e008449f870d057b0af4434470d804224fc15d89170e7625642c882dd13a61efc3868bff12fa166c45781e50afe43cc90b8ec1033a3f5c4e2473b93a61efc39d886917fe25f49b288ae8e771cbc010893f0576245c15ec2ff21b222ba15dc2b713a61efc3978021127e22bc0f282df0586097c4be93651a090ade3978021127e0af415b82bb1f9622ba15ec021127e1cec15e8f870ba6274c31f8f8f13b6184417f82fd04be21a4471897d2716166c3c189ae9f1f1cec0108301127d3e1e7c789d28e77274c7c3873b1f1f15fc4574f87804224fc782c1e5115d1cee39d88ae9d072ffc4be473b8fce274c2e48d6713b2008449f824f122e093439d870d048a43cc19d819d054a0bdc13c4d678af61932682cfbd12b12c7e3e189da8feb093c87c478387221aba25cc69f0fea1e0c78b903c890f14b41bd852885a3140430886430ace07cc23790df0bd24dc491a425f804224fc17f81f597fe21a2082c25f03ea0b62010c021204a0b441898d67020a0bd44ec410591c612e44ed85a70c76359c45781e105a2008480486490b121a446828b1f05e23e1c48b84c11cb604143f289af090e1eb225cc2d1250a0b4498c89af0c7a0c6c47184b9115e08e40f09009122e3a0c1528bff12fa2b4419d873924da15fc4e94e8385a20c6c47188af04720784804825917fe18444be829b0b5206e410f87130d3a396c96289d89acf0b440108ed4897322bc16882db05d20bb448b89d9250a4cda168c021201222bc81288e305a2060c25c831520563f8c17a8e82897322bc4718239004240244ed8d670d2a276417a90351b360ba448b42d18972008412c82d105ea0b5c60bc5671e3d0b464578021204a238c0f0825910d240244ec82ed05a2245c1788f8f085640ac4cb89db0d22169c77a8cff0fe604c438a8f1285a322bc176858900424094471823903c221a480485f31cb61f943f4870b0e2a1cf4103833b054a09a460b89db0b4e0b4409f8f12982f096418a8611053606e410e8131182d3a0e4ec89170be63b726b3c5a71e0a3b7439a85c3219112e64578021204a238c11c90091a360c5434a8d288043008407f89ae80434024457802109720bd44e98697048a36a23d7d39d0c1e4e1a25cc021201222bc4e982450972245c1748d96897322bc4e9824520123a0c2b38d9705da3c7c4ec402180420c544ed42cf997604dc5f740218042133407988688043039480488af0972276401084a527261eba010c4b91f0e22bc4ec80f701f600841678d67122e48441768faaa42317c44e2827f035a4e840114fab915e27642c4900905a1359e45789d90b1240241778d669f0f22bc4ec858920120b6c17889171acf17cc168cfab1dc1008645784b913b2162407d80f701ca0b44011921104a6245c6b382ef0be600847c38958a42303dc07d82d1004648449d0c46f06ae1102908c4b913b203cc90888689acf27141689009115e245c0da82ef034a359a908cf8d11c60b44457921120c6245a25cc0e509720bd433192cc8973402425c869f0fea3b86770866f0cda3c344be85a70c0227344718ee5132d4e4e3bc8e39091a122c2aa85cd0ce14cb671c8779083613149968f628f5f1f743d75009a012238c81293a105ea03cc434830713b61a5c9c94e9f8b423a7a9d0d00923a2238a804c30310d20c144ed86110206096417d80f305b23eec804539f8caa3f5c2dd4e4b898a1804725539386064e4a9cec4c1099645d44be539b80a2008a25cc4a5091a0e3c25c8958a4b7191492d539983ca4e5e16f82c2a64b17542e685c705c247e618091f7264a47e432653958612) (ReplayFast.packedGroup 6 0xbdc34949978a02279c28189ed0bb2265a676c92111de179413e8b1f8a02141c0d84ab7849e17d40f281a51eda3a4c13649db8bc60dfc21e49d9951e281453b809101b23cf24e2c00f240923be28089e70a0627b44e288ef0a92008429989d891df0a944e6850113ce15a42f185710bca141c28282b1124217d412788b9044607940d288ef04da1c6c73490d905920bec17f80e5045e08cc43d828900ee41124ecc50113ce27648928921156e069445c49d985620bdc4e9c68f262527164e6850113ce140c4f689c5056200842998549161d273616f88b8938b14044f3912512420b747a888b8935f02a48a649978c6600842998b4692fb1764280850312b3152449fc3870c69245e28087be91c716248b848af82061efa434cdbb1ada07fc5cd47bf88423992329cfeb0ca51ec623f86308f1f106c82c474f97fa0f8c70c473b9c46386c1ee8c008cd3169433444079dda0ddc20341ab817200540d546a383c23c4a338c61704b617a21c9c3930921157630587c88a4f0ec41ef906e89ef0cd41978dee89ab06e498344cf86024362251c2f51e3e127e2b391fc844745cc351921c843b088c2ab821c82a70bfc2658153072207a407392a309220cd496b877e893b169c386449b8b3e07942c58e46880b0c5c98e43cf8b124c7a186c4a71e8d0b2e3a78366857b0e449aa8f0907d50ade2f98f2084bf108c258849a84af131420d932f20060b2c3f785570ce107d630084d30ce103e63018e9e804307d44d780f9096a0adc4ec8021127e095c73180e5115e12b44e2830d0f61095e0fa8423135d03e60fa89af08460adc4ec8021127e25642c380f9122e42f43ee8e690e7607d44d790d7057903e612b81f5135e03e407e8ebb056e276458f873a84af07d44d7842303ea26bc12b83a5079d095e0fa89af04be0adc4ec873b04ae19cc1cc83cf896212821ccc6450ade0e9c93d4257856e276439d861103ea26bc12b84230c8a4a0425142b783ea26bc010893f0c7e12dc15b89171f7a0bdc98588af12b2475c2b281e50f7e27144e9886909f203d497092e3093e265c4be84e50b362f144ed87f31d710ade18688af1f0e0adc4ac8021127e4364171872d0e161e944e98399242e27121ccc021127e07940fa89af0736164425b824521e6082c0ce80631d4a0f3c29790e2856f0c3415b858b115d0c360fa89af004224fc17f830105fa21a44ed92d311c50ade45781f5135e12dc010893f03ca4364171872d1e2e1e943fb82b713b6274c9b2897d074213843c742b783ea26bc010893f25aa1354770425f83ea26bc010893f04be21a418682b713b212dc7cc88af138a16141cc85f521b206943968f490a220d1c7ae439983ea26bc15b89d9096e0e6448b42b783ea26bc258873b03ea26bc24e897d080a238c12f8869056e039418684f70e5a1c5426744f7804224fc0f490fc899f097c4348021127e07a41868f15115d127624d85db255d10163e1873a856f101415b8916880b008449f81f5135e10141cd89590b0e097c434830d0e761f0c90588e2880b07d48d389ae861b008449f830d272a276a15bc8af0b12008449f82e703ca097c43481f5135e101421182b6880b07d44d78021127e10a426d8e851f8e12844be84c109ba25641d283a713b647941868faf200213ec4e642b783ea26bc785849d09420e8486f84f684bf07d44d7825f122e0adc4ec84b707330bdc32e42b78e7607d48c989ae84bf07d44d7825f2326276a12fc1f5135e03d4010893f0cc60c0439d89d9096e4b849718997115e25f486c8e55099d07d645789d3004224fc0f281f513b60e644ec857f0d2a0b7c2ae90ea83eb0e644ec825f0b2225641c782b712fa149c20281f48a4f0adc4be91ab05f6008449f839913b2097c2c689c513a622bc90f89170ac2108486f42b78732276412f859112b20e3c2c689c509f2008449f88af03ca274c2bb863f0b3639143db82b7132e149c74188688a4f4a1c471823b1d850ade12f839913b216344e284f90b222564010893f0c7e22bc0f289d30abe0adc34f9355098612943ad835f06c2273430685270f070e0486746a189f24bba038c1e900e23d5471f425f84be22ba2aec38f1d962562202c99708360adc34f8021127e039c9c3849084bf10142a78555072225f412f8021127e0b7c0f2839913b2274c5ff855d10d2273471f872d0e161e948798ec121f633b22aec60d13a616c412f8021127e0b7c0f28bff10d238fc39687a51fc23b0493588e2880b008449f82df073227642028e7913a61cb42ae84fb24f2273417e921311c5157630882450afe008449f81e50c7e15743c1922b0d4227142978531139a16ac150852911c606e417e821e9f1f0bf46d44e83804224fc16f81e50732276417f8e3f0e5a39e63d2870b004224fc16f81e513a615fc99990f31d8213e4676c19d0a5e3a944e24405804224fc16f839913b219042418595080a27144e9859b0b3a165c741897d11c62734434825f0a061834073921f122e215417b831f19f510164e9839913b214042ca854b004224fc16f81e50c82120c2cd85971d0625f44e6886904be183471f88550e5a1c2c879819d1d4a14bc010893f03ca091416f825f1c7e1cb4385820b00c61e941cc89d90c8217042048ced12b239e425f840499db008449f80e7073227641d884bd19d91e0e31f81e505be)))) (q (q (ReplayFast.packedGroup 6 0x1d5c1b2924d06c5222648180150ade0d7c2b4806f08121004047802d0ae217942838505148a276c21c8111023a018416b84bd070210b4011809d04d7179428085070362418c446826b15562ac4444917704ca0a24551426b84d62c2458781d722ed22364fa8a39145e080c444889b05ca2232522c5710bca1404283810d02362ad408c82d71616291483185010a0e06d41358ab29207296400a426b84d62226478890305ce222252dc67b09e929661bf84a5147b178c21e4a1f8b0217c47684997968e265c59e4a0595f2282a238c87b0bb2178c1ba847115f1274e59b83dd16610e361c689d30892112c52d49d3965e113c52f452181522c5a1fac3df07c62cb20d9d07100c9005600a8a3c817302e4010418f8a4224ea05cc5010a06448a00ac015031e2ba40ec8ad2802b0fd4591818f15d2036c00a8a59013e274c05c8f870365274e0c78ae90a02141c1318ac4836700bc0c78ae901b6009c7e6401587ea2c8c0c78ae901b6009c4e986cf1f0e06cc50f802d0d4a3cac3788abf155a09a48b480b914ee027400a81a7162e28148e582031cca3cfc57f4b178a0e14149cd4abf87ea2c8c7c38027031e2ba406d81b3143e00b43528f2b13a61b3c2f285070a0a4494131827b01720274050802314ee01445028f51239506ce4e986cf031e2ba406d85010a0e2afc55689af14ee02840d94abf93a61b3c0c78ae922d226bc53b49d387ea274c0c78ae901b6009c2ec8e3300662c841bc837b164a2ca431b8a8f8c3600821fac18f15d2036c0138abf07ea29dc0508b2b04c602e43678ad3151e287c016808d1c652a3e0c78ad315d20cdc1958a8f155e2c5a595c18f15d22cac7848a8e9657449455683f514ee02840c78ae901b62cac05c86cf0d6e2b4c78a8a0503fe3a2a78acad3031e2ba408c833115fd3a2e023809300c92cae0c78ae90a02141c562c269036a2ab21facac507ea2a3a562c18f1e122ba255fc1dd070a2ca20c7c5e3087e0e0c0c749d9808a01921fac5e31e79092e3658054831f009c2f185e50a0e14147458abf0062274c56981cd031e2a3c06c832f162e092c1088215143e0fd44ec804f00462b1403f49d987ea063c7458abf15a607340188027140a3eac4ec43f595a63a2c55f80270062274c0e6818f151e03641978b170496085450f821107e9092e5918b2b0d521b0412583351f562bfc502856f0ac24e34089905d14ee479c50f4b2b9e2a2caa593c3b100d1063e569818f13a63cac2f18b27140a046c2204b2780c63eac89d806914ee39940888b269f57140428381ff1fa13c4e0508f129ea3399479fc117164d274e591808f012a026450f8a0513a62a3a745cb231f0e3a2c1448a5901a20a1458b8f3f004e38cc36d9145025a04e40c58a8e9d172b4c1428b170a02074c5568e8b04ee0c9c57f418f8bc61b5c0c78289050a296458b9145027205145478a771e7b04442204f158a02140c2db8f15165107060ae818a831f2afc37d85010a0e3d4414381c11e7a2ca40e88fab031e06ea7d5cb170bb215a4344830510f53d7604c818883830a1c58b86fb1eba00fc06c80dd151e2c941bc816122ce2c8400d81c1070e2ca20e0d1bf0a42287c85581c09ebb0a1c58b86fb004e14042838f5d1f562ca47d7818f831e3f460d88aac9f5f42d40df81bb143e14841088177010a0fec5904fab80620e1459186a51f0f026c5694f5d83a23cf45944f51957e00c436b802714b203448a28ad3039a04b40c58a8f012e1a9279fc031005e2afc1448a589e7b14042818b2b1e2b18ac2a449d38ade15844e9905c9e27036405c4f09866e2b4a776c0f11d75285e0458097142d3b8605e80331f993a7e0f29322958b05d40594a31958a11ec3b886cb017228c45244e939d262cb2542ca8515213a4e59c852115852a16542852115393a0e2c085f123a63efa73ccf4108f5294e5298a9c951b15c42f28a8c955f058c0c54791a00a1e4486c49fb955e27ec1d78aac9ccb28141d88b22960b280c57f83af160929b6096914294d327e454381ff150527de5348a6d03fe27da286c7910a19398e2f184409c8f0bb49294e1b8a660082676c5e3087d2a368ef82d694a7446c541493f9e7e26ca136c24f05ca09b243dc93f14a61a54158887b0a02140c5464ab58ac2046408d8660885b17642f185e50bbe04442164a53927e140c2808a530a920ac443d8a8d9392274448d901b1165294e43d85010a06272488a89d093a7046c1e4493f8bb2140428189d30a9224fc34984bd0d261584330887b0a02140c45989c913a2406c17b891a93df165c88149d390f617644e986950bb227b6240863693d73e4c54e49e585ea24ea4e9c5030c662d1c4e9853d0a6227ba4e9c5010a0627944f549978b6e2b7a4bec6930c6525668a78a8d15120cc454348ef953a4524543487b90f625244ac892112fa23bc34982f31fa125f64ac892110f6252428089e70a0627b42b082b1004214cc4e9869522112566131912512b214044f388b9034a2ae24acc263224a14044f3887b129222e417481a515560bd434948ef92fa265a43dc5010a061764477887b12b2265a4e6c15f031521ee67688ef0d26098c4e6850113ce15bc2f18507117206d40d28aa71556195c5598e1b1506043c51784a114d226f424280e7156a21ec8a1816114a5386e0f2824f066e0cb499f8f6c9adb) (q (ReplayFast.packedGroup 6 0x5248a940ef80060d1c67640c986820d8a059c6ff018101e604b8099142e0fd403c8ad68147000c1a38e6280f3000c1a385e308820f0482e40159e561b2c43d4003802a0dfc00140418122015401ed029235d005e050813122ad000e00a83810006005c0eb81db0a02141c0d88aa4802f000c03c85010a0e29240d8803f007a005c551828505122c7453181392331000e0018a43002e450403c80ef0a0a005451e837d166a02644058a7d0082045450440418006005c00a837d2282290c59a809900f203bc282880b14fa009c597918b0dda42a40c48a5f135e0a1c512813d163500163c686a4800701e40778505002e038400283a90082000c39f86a917aa1bb422280a3147e28a42248a4722d628ac0c481330191028e28280e10e7e3c9c30c86a50d9602f413182b2800728f407780050752010428080790a0a02cc00b80e10a06045408f84bd151a028c5158a39078a000c415881b104e20a417282b90a6628c41428a3a878b14140708bd514520ca4064c2871475028e070880b0d8a29cc5278329050e29d2020c01506fa005c064905d226d001600a837d002e148451e801500f202cc07780050a0a005c07080a3078a1cfc020876906fa290420985b714650f1600b80e1002a140c1e2889b147e1bb43b986a908ee0d84410489b87aa00541be8017148228fc1ee8a1120da22360968188814728f400a8079016603bc282801701c2009c35280411e561b2c3b4889b11a20f145ea8f27111a186420985370145234600a837d140e104c2db89fc9137005c43dc9c500cd1cfe013802513e914161c682892231001600b80e1002a0df4280850510f6223420787650ed21b343b9847b000a28fc0138055008229e40169119135e2882002c73f231600141b28533104d2236222801701c200541be8b2d006611242268b3714ba45ac53d880b148121ee00a837d0a42005a282c0e10a0a148604c809715ad141623b8775085a456459640ef86ea0052059c01506ea005c070801506fa03bc5068b3901322ccc01980250d521bb40c4812d0d4a1b2c5ea8a49088a02cc902809d019d03be5998033002e00541be8b390132038452480270a4101e600a837d002e03bc282807910f62d0c59c8a0d013229240138375166600cc290cbd50d4a02cc365852100aa2a0243dc0150a0a01e400b80ef06fa21ec5788aed140228d404c802706ea2bac0198bd50d4a11343658a5500aa1484537487b947a005428280790bb218dc00b80ef06fa21ec5478b351486282404c81150d56028453e487b802a0dd42ec863700662a3c597480b81421aaa282c5010a0e14140ee81d703622a9a282caf503b22b6a03cc0171f26005451e837d10f62bc400b8091004a176431b80ef0ad215bc1ba8aeb0066462c3768189025a00845ea8a35088a1124226850515e6295403c89af092a202a43dc5d90c6e21ec5478a4290f7005c2ec863701de00541ba8a8f165e077400b8091004a140428380330d4a1b2c05e91eb04c606d4558480b880213c2282c0a1236911c62268476885b103c792847687eb025c04889fc871b00cc0188ac081df038406f8af0819302648a540b39686454459940a38a02140c4b389690a7a257a00bc015002e276a03cca7d1502186c537401781de00541be8439002e0fd4088811b01460dd42ec85690bc615c428385050166062c011816302ba059403b8079223211b4344838d1d9221ec2388ac7140a2cdc5a08a61168a291c0e88025012a03747c0401781de005c00a85d90ad215bc2b885e513b60df451181110236047405183751426018450d82d7085a28842008ebb0316057c0b080c9143a289c34482b91e720f6c49343f587020052077c017002a28541c0837d152603bc4fc8095145a2a7458f8a8303ae00a44778a6910160fd44d786c514a10fd640589f9145a299c89d86b502461aa421c914681df28b41fa80dd01dd0fd654983f51113026c54343f5953a2c7c54181d707ea1414283804f004602743558a2c87eb00cc44440ef86fe2a5a059c5e30bca062c077815d0165028e2588f0a802f005400b80a3002a22341ba83f513a601bc2f1837f087a046c8e2842c911b0df400a426b81a240e2077c0ef0315028e1ba8a9107ba028a00bc015002e09ac444c375152109ae00a837d04d503be0778eec84d700541c0826b0236276a135c06f06ea15bc2b484011112023c01689db06fe10b4088811d1ef22a3404e84bd04d522261ba8b2c802f005400b838106fa15bc1af856900de10042b885031482222458c888d11363a4c56182370436234244dc28914ba05348a1488d96322bb41958ad6911329042b7856900de100459c802d00de2b5c89c81db11121b141438a5c91130dfc5768b390bb214042818b350c6e186c4c48e1b13091b16068934c8a6b1c0436240a386fa2a4a00bc35f005a01bc00a85d90ad215bc2f185010a06102404784011206222454c8439152e0e0454e8017145a294423680dd089a4d344b6853512dd005e444801512062a64204856f06be15a4037840107022a7421c8a970bb21404281801713062a141448a890c6e186c4c24017802a10242b7835f0ad201bc200890311122a6451684bd08720e0454e8a9713e2023c01685d90a06005c4c58a850a6626341448636802f037401385f11f7e3a0c3f181d722ee010400b80a50146) (ReplayFast.packedGroup 6 0x17e420c894d1e8e1f8c3ca838f0b0e3f04266885d0bce1d6c9ab827b17d60b6c185889d11a60c0424d831d107b48a44c9475b8bd6129425d878f084217e420c894d1e8e1f7471c87e30f2a161c7e082a50c3e14bc266885d0bd617e48ee92cf17d6234c18082e11da20a844c940199f9210f2006c47f0041002e0ff913c800f00340058009000e006483e46fd804a024c71945cb81ae11c2163c57d0f4a34bc3d6421d89f60d843ad41a185ca29ca0cfd1ab2536033a0c0c0a7028603b2059c1e526661cb416340738c0217fc03988af01664b144d240b38bfe180403988af0626067c05982590bee170c44f8fb30fca1f743f487151c721cf40d0902511aa169c76e82390cde060c10e8180834303cc039419f85da227a039c2590c0217fc2fb885f109e01cc16d8fec80e717fc4858879109e409442385a70c02217c05985f910ee172c2e1863b24fe20f403985891f66078476e82391c8e1f943ee87810122012c38587151c72081c3ce86a30cde06840cf81bf07c21bf48dd490b8bfe213c300885f04b217dc17a8fec909f18042ff885f23be1efa059c6010bfe02cc45783051d2e2352059c5f90c0217fc43b8305108e40948e886010bfe217c08b8a5c80e7213c457890a8023073485286c100e6003c00880b280fb16b4823836d00fa0c7411b81f303de496401180c71b192b5e20d896c95a7175416248c5918a24ac772892e934707942cc824525ca48da43bc877115e268a4f8c4a514b920262bd82fd10111ebe17e87ae90130b8498b8485043d200e0489156861b0e3c18684a71d29032e21080ca8f7b17246b347af85c23c12235c0cd08cf185c2354371867e3d343de40cb86e21854065838308cd087e3d781e90c7215ec2ce823d0ca21f943ee87e90e2a1e943d68e690e7a088410f928f2482497c559833f0676023c1ec81d11fb90876037833b043a0a940dc829f02ea0a6a3ffc63d269508262bf82088fc3167c7b14205804a00a41228204885f0b841808ea90fde1ca434e864f0b921f821ccc42f07311f463e88ebf1d71144601480270ffe202440185f5049e4c3c288472b83ca093c0128029004e133c180872d0e561c2c38e820d04e2170c8fb4511805200ac2fa8510841300940148208875b0eb44f88db5075e36b24f8c3b313e10eb65c08b7d075a2de2563cfb91acd2b162d985ab03910aee3e182ba9563397c0a6813d192510b606b844d07ba10b200cc02700312a0e2ce8ab0861300cc54140158122005215ec4c30579095e300825680e30c2403847678bda1d9a561c63d27112ab62f88aac944f102c51346ff83ca1bfa55bc2e3156d09b62f9826c950b15ac24346718a0e19c21fbc5b507ed290e2f68a8487a703441e94a1b8b66290a133c0a104cd0e8e1d18a1a91c70bb4471441d8116479a1c9c41d07252b0604492aa957f055c7ca4ab58ab648ca559c30924d12ac62bf90f0955b18e47ef4aa78ad6427a228c60108a12a8e31d9334953b17d47ad4a998c7a49b254bc5ef21a92a462bf90f2951f17b49124a878bf24882542c5f924450ed62be83b4941b45fc7998a3286970ebc1a586b500ce001c0098a0c950702647194a2f875e28ba53ec14f01a2027c2278751226520fe41f82e105da20e253bca771a82354c0a88bce94ef29dc708813d180129de0a0813f17ed29d669d832d1b9529ce34e8729049e42f42a882c294df1844066847f09d63b6a521c25b064207bc0e18a43046d299e0818ed901e643fc082846e8ae315c416c4a63a2ba0a8a530c2f523ad297e34a8a5d884211fc21e4a598abe15942004a55813e034484d4a518b1a4c2a527c08b0d961bac5194a45a2be0a0a521cef30c2205dc1514a419d1a3bba51ec251147928fe1008e8a947b185c8834005804a001200bc08b002d1d46361875100ea004c1b14a3b82c23a0251ac341232d28ce09f818894630aac05e475d884218247a544f58c2e119c23680cd09e90f962fe859b06c214dc291875d07c90a7614c8ff70539189e31380ae945f02448d74a2b804e00945a84a298562096493a90908b73166c3d2875f081616e2513c38b0b360f923d8c6090f6128962fa82e303ca1bfc7ad832b0f21288e0f282df254928865108d41065634ca510c3371ba128760148ecc8187035c0614a1b83e601ec0304a17881624a250ac52f0a6218c4303893a891f1cbc78b869f0fd2123c2a7865094271de47348e6c94230374225814f08ee3d0c3dd4a0d80560ebc7cd4a09a2f2424a10cc55f0d05085e2be821704323b0c98287b4940f08ec90d4a05827a05346404a01a1b206947348e0893f317d47f847698b0a1da24fac579060a169c7838eb31d9d27c61d88daa893b093c833430b861612724edc4731c8112760f4849c8e1b0b9c38649d386163ffa4e2c3e320dd26be791866e931b16642dd498b8cae1a4a4c4c52f130b166476049838c160a8471881c70c5e0a7c830831d21611b1601786c492df0e3c2538f9c92db13e479a49698962110a493c57b0ca1240e0a58143191d23be5e581471759234617c812a9137179c220487b8bb61102415c5e7053920a666c8bc7190d209e06f8c4c9043162474f478d808a02240d992aa8ed313e43c087051ed91cfe21084408dff40141718f568a43185c128925a86730ce47a6902682030404130923087eb0094016912a878b))) (q (q (ReplayFast.packedGroup 6 0x24c050804701761b3c35b91af230e0ec46ea837d1bc10c9e0ec832704a209ec17b8119021e047412282490d8a2cb45ac8c1918da31c43588c6f0cf61a4a358c0a70d612cbe08d8018965b0cac62c4327864e098c128827d04f6064c08c810f023a06c459780db017a0cac36782450d6e2cc41498b2c96632e4c7458d02965f028c5258c0f16b231b451e8297233e04b40b0815d18de2e9c1ad852708860e0c6324b2d96be3a2c63e4b2ba3ae39ea347c4bd0d2d0c9e1938b0f0d1e09243624b29808e2baa347c327017e094414f827b0c16184417b868f18e10c9e1938c0f149629241288b2520c22c8c34a8c7095ef422c05d4327961e098c1938af701b602f412282490d9e1b4436586b70e460abc30c8b290c862c8c5958251164a09ec08e80a29657009c64c80310d492ca6128827b05ee0464087868f173e44ec6884af795ea2bdc6e78cb3164b057c51e8295233d0c9e131832b064d2c8e308825105350c9e12283270492372408c810f171233dc89d80a116431ad436680ba963f30b43628c90963b1aa435a485f90be246a58dc6430c821a4a58cc04d01d92c5e321864509e50f362b0856f07991b1e1ee91c90d8e0322587cb0f162e076c0e68d78962f2c3c6b981d11b252c3e0e781dd03b235d2585cd7b039a3652584c15f019d12662ba849910a91aa60ee86a8885709642154aff9b22377c2db8de88f2314f43c84af9871e4912579cc7919b204dc5df49039206052409981451759240e4148131025e2eca008c215002123be4778903025e04d45db4a7d87c629f2477caf3120623ba579cbbb18e6053c66e4af181a6034460f4aeba6de0192574c0db0d55284e1f18a12955b1cec1ef83db17f529ce340868302ce062a2d4c58903c218e41c885a914e61eb43bf87e51ca6171c7f24a738ba217143254a6781ce1de47348fd51c7d1c360f2870c944b0cac7b64a17884211f421f4a13811229f20cac195035d280606e80e101c630824e9c01b018e01fa4dfc3dd238e1b1c1b2405d80ae017411941ab81b609a40d54479804e4202117c44d013e11e20f8c1f1063e16cc11749a5884600621b8c2fd05ba0dc23e8d0690b6e1f42481c1311205263e5de8cd5026e31d23ccc4f9049e18fc3018799088d07d672a81f492df38346b4850b1c0921de43b88a48acb12bc78c8565234d242e4858b57012630f2485c09501362d52427c84f10da266c26389b28a2b00cc79341b78a2a06da46ac24f113f0b8c50048798a5e1ec243bc4c51139217e48784c5120d213e42792cb10c1213e26692f8908f238420588ce907b102c44c479793f21e5c7274203840620be28588a8901324f43faca1712451f866798d0d0b6e3442333c02b005200945b842f39e723cda129c25305e64752332c4e52145187612782dd058515361a380028a4718149c5449b849e2892223c5312009101e2fe8ea30f2a3fe429184470c3909e62f687870f2a143c30f819d054a09e21cfc59903ca091418082df22de268c83587b51a5d0c2e2d781f10622071c11742b7897a0adc4ee84a5097a12ec20c8427084210cc25889bf056e0c2c20386650cce25744a18587071e0b8424d87e30fba1de47348a131d6221b42608f39107a246c45981e50fc200842f5854d0ba61e043fa89d1073e168c47347f5905a20bc03e89d71012239a2a6c2e10a9a493417e87f4907b17cc1279173249a1fd6473807d13a1199e25882b71365199620382b7097612f425884a513ba25744d985871f763b5c43693750d3e1f9c24d82ed1165126e32889dc885f0c4c533430b8616101e21082b713350e7e203831d0ae60e7c0e19200861717f401082b7097a2774301830b0b860adc21984210bb612ec258895d136627442178489897a1a4a217c6310a5e275c7908a09098e3ce4473807d10d90c2e15b8433084212f448d899b0bfa20f215bc84709360c2c25884bd086610842ed8419097600844df8489056e1a4c318852f0a8a10bc332890f12261fd447b4665894a17cc175864f1c961f8c4d689ab249a282412788d9203a24ca217c4a5120e26544c98599141217fc217885e8913129427c85810be23efc3f287dd0ef239a4427894d131e241c1c78e61061a12244b580e5099a217443b85ff0cce19944c987ad00fa077c4698ebd1ffe24b243bc4a51f7e1f7471c8aad259e093c42fc8d3203a24b2427c4a51f7e1f7471c85f10c022ab49678e4b11b2243c80e824f12650ade48889911352254c82a82b6908f0c2c21984bd107b1f8401047f58b3e25ba3f0c6931fe9126e25e84bb0962108424d478f849e25b224dc4a5133226c44ad838f1f3a16644ea430b896212f418584bb0832179c21089990f1e129424d87ef1d8e1d6a3c7c4c513611d6e4d88ea112b5126e2fc84a51d7225fc4d884c51ec61f8433685a7139e0bec4728fef12823ff403e886a861712c4210830b131e17e42f384bb096212943ad92cf11b2126c7f782fb062e3a3c336475b8bd61fbc34e8f47129d126e75c85eb0bf212ec25884a512e624cc4a78587060219b476984d31356218403ec1c700f90c2e2f585f9096212f44df84210bce106425d84a51f821e3c18584cd10ba25344838f47061a1f8c3ee80e51c7239a424d892d24624b3c469449b8f2a17ac2fc89d3049e0b943fa88d31ff20bec41e430b8bd6129425d878f0842) (ReplayFast.packedGroup 6 0xf4c06e8ccc83670e0c0d943ed88362be20d9c327167a2dc403f827704c6285c1bb81b307da2d0c5b680bd0d9e09245a243ed83662dc41be8443087e0adc2d88415064e0bdc03f82770a36164c2f185db0bc2045c59e8667142e098c04b80d9017a1b3c41783f307da1a241138245047a091c3fe8e32905f098c06c80bd0d9e025c1bb882f03b62a7c3628e33005a2ed2417ca9519a623b48a141b380fe0c9c13b837d0a362cf40d98c1d16a230b461181ff105d06ce1bb837d088610fc15b8b710b62105419382f700fe09dc28d85930bc6176c2f08117167a285c1ea81b307e60fb43448227253906ce0d981db152a2c825b6cb6b01262db250bc37d088610fc82b8a17056e2ffc0674b3d823e2cca0d9c097181e2d646198ba7167a07fc09b81b323412dc61c18b70818b027c0624b71882e12ec5994b6d9a2a32440e986c4968b2d0c01381db153e1b146444b3181b2498c05e4083a512020a193cb350976105c1938b2d056e2ffc0c54a2b848a22a2193c383064d1bf63168696864f2cd425d8417168a0c9c5b886258bb638dc15b4327968a189459a84bb082e098c1f98b79064e28ac6178b6d16621bf25b6cc911a722f345b5808d16d92766669813718050c9e04b8327004e036405e86cf0d6e2e045cf8e03180608044ec4b8183b620c47194b79824245ac2108b7186fa10fa37ec1db0dfa1b145d646fd83b600b437e4b6d84022d9e0228aea96c74794011819304fd1bf65a180bd0d9e38cc37e808d16952d165778b34968703740688c8c9683034c0708c0c967b2e9c0228b589637345c58f4625966a12ec20b83d504c604545968377070617842f385db0bc6109c15b85b116364a8471b86831d0213041f984a903b620c45908e710c4a2cc60468bce964320c404b8b2101b21b144058c7e9643306c6088c6b18be417c5d44b1b966a0e0c577c4bd152b49cc34b4625804e1b1463980b5191912a66aa83351c050c9e19a8c5680ff098c03f85b709520c9c31281110236047413d85e7165a312c67a8b871b8e02845908a3e8c4b0c9c25e84a900fe16dc13186251bc62bb45778c4b1a56036405e86cf0d6e2a5408b811f0d261a5c67a8b870c0a18dc005843325be358254acd2b066a371a312c327097a12a403f81db04c62a543128ffb022e2c6c6998c5119f203640138f130d9e2a7c1bb8dda96371a4c34b8605070618da23cd0df0a0e15842f2851704f90d0e35b908502150c9e254807f0b6e098c05183271bba378c5778c4b16720d0c7fd82f70232043c3498697170e33d430280930142011c05d86cf0d6e01948c381ff1ba62cc46b0434380fe16dc25483271896009c6f181db04c634ac6c280d9017a1b3c36586eb153e37641a182f70d2606240968479195e46b409c8dcd0cf62bfa1a1c34304f52a7e0198e32864f12a41318b1b064e31446f38a9f0232043c5c58cf90126028402380bb0d9e1adc8c3837d1bad2c6e254807f04c60c9c6998c51100f036405e86cb004e025c0ed86a5048a201a368c0dd000d189604b809316cd12a603f85b704c6189406d80bd0d9e1adc25486d10222046c08e827b0bce2cb41228331171a3a2c67e49eb8b6e2e6c6fc8a3f0fc11b46254862501b6098c05e86cf0de61adc36486bd00fe16dc59a86d1048a08f4124832b066227ac59e82f7021e2c6c3f0913b17352c6e051826316361a5c3498605168201a474580651a1239dc1d98ce31662341a5a0cb91172a2d8c33d9191172e12144524b3d825237b40ac818a93d704640868ded19fa062c0b1812d22a62fb2368cb350952189406d8263017a1b3c35b807f0b6e10f459c85e704f604640878b9b16821f82254c62501b6098c05e86d10e460cdc03f81db095212f459e89eb1ce52cf625484bd0c4a036c13180bd0d9e1adc19b807f152a3fec08b8b3d16da337c5a0c093048a44ea59ec0db04c602f4368872303b627aa54ac11f165a179c13d44a98c4a036c13180bd0d9e1bcc35b833700fe16dc0518b351ce6352c54a8b39095204ac5b482f701261a5c3498605048a01940348e770766344c6a18b31886a4b7a254c5b71a9639cc06d8263017a1b4c39986c90dbe2cc417b8693065634f433d84a91a992ce621e90a10c6e179c34b82f704f52c6686f86928953044c66d80a1090a12a41d4905d1792052c58c4b31866234da312c33700fe16dc31284bd1672047413d85e7165a2cc259ccc2f145a1a5c34986050c6e10cc86f462580fe16dc54f82f7166a18946334b3587062cce1be844296630cc46294a9f84f627b62f38018864f0c9c17b86258d261a5c30289ec864f09ec2f3832688f3028c34b86930c0a2974321919e864f0df4220407f864e2cc417b86251a62313c04b8245047a091c6f5832f1b9e01fc65986930cf646b46f4407f989e036413180bd0d9e1adc36486bd012e11e467b8e8b083a2e245f4804f02ea01fc1148d790062202a23ccc4f01b2098c0898b89000f001c23c462596620bdc193826303b2189406a83371aaa30b484386d10e4627ae34b8619055d189659882f7064e27ac19583371a7e324454f8d550d2e1a4c302863708fe189485b4b31864e2cc469883351b912cc61939254965b0df41c1843e8d631a5c34a91cf1e3d0d0e09581250bce0454028844106864792193c263064e313c7fd8119021e04745c48cf71bca)) (q (ReplayFast.packedGroup 6 0x6ce6258b8717ca2d9c65741ad9a1a35440978cca80cb3ddc02dc335066234ca022c007008a016c1c08443056e1f0c94e405b800e0e0421f4045800e0e1c00380450c561a3c0324045800e3fec17b8043253a3fec02282750366190c00383430c46090421384250bc60bdc29785b30456091420a8513035a016c011422b8b66190c0c98e7b0046144c0f9822b063e08ca20ac8a90fda22c20ddc0d91685016e0f9805b046106ce6b68ffa831f211c463407f811a2f22032c38108850116128827c808718a434b400784c601fc0d98043008a1f8400380650b6e319c5cd80a1012602ec36786b713d644ec13b886880cb098c5cf8c710126028405d86cf0d6e44ec51f81ff1ae209dc70140078366010c02287e104c601942db81db18ce009c05080bb0d9e001c66580d1031e0de42548e18831f01942db80450366319c0038ccb005e009c0ed80430fc2098c70f82490169001e03285b7008a06cc02187e1000e04646fc811b00fe06ec1438379165e3f8c7078e190bb60a2415c8d810a56063a0ddcb3f0146431c21e84430bce109c2108a3b019e429c711815d06ea0ffc179406580ca098c0d9804518e2010c3f080a101761b3c3a38007023606ec714837906fe387451a8e16837706cc0228e2480cb098c0d9804518e2010c3f080a101761b4c3bb80070236110c1ba80651c4e387466980dd08e1019603f80070232046c21e85e7008a1084213844304c606cc63880430fc2028405d86c90df2033c144835b02ba36048318c03039a08540c681ba808b01fc54a8065000e01fc08d8119008a001c20a807e8953092454f44158236046421e85e704fe285c1a8cfbd23ae47c2120c43f0a9a17a2032c07f008623b409440458c5a1a5c7de91d700da00744f690628087001c0d98111021e04340518043008a16dc0ed8c6717362cfc049800b163501160518263173e31c40498e251c52380c5a483b1040201a435a86cd07a6002c6694043800e0434087811100fe06cc2c980430b6e0114032862d0dfa1a547de8241011a024c0c58157169d09068eb81db0b6e0914454853d0a621b1444a88b516ba33141d9929506ea3302032c045008616dc0038593021a043c0d9824903b6098c03286c519861b445ae406583b61b145ae8201196d011602181db0b6e001c03f8593021a043c08881b318a6318c5ab8201008a18b437e86951f7a475c454853d0a62225445a83b3252a0dd462d4045821a2d5c0128c0b121631848f786b500ca01145d281570315010e003807f0b260434087811103661aec1a8809b00861bf47de8241048e1b12120ccb9199e2d7c1d882011121010e03f81b3000e0d4404d86bb0b260434087811104c610f420a8425084e1b3c35b84a9005e027c1208043173a091c8bb404381362bac034804307622d8c36281cd1b05090604d824122ee2e741008dfa8953026c65c8b5f040212a22c9c111234a164c52e86410d2d0d4635d810d021e044459d8b991bee38842c98093040233248438aeb0d9e010c35b80690766385400c83510d8a109c5b181cd1afd1aee086810f0222242c5ac8a4b18da31546328201076201a435a86bb0ee61ccc2c98c0f105e1bf432484aa905f110c63480d708ee11341ba8c5c8b270444051800b947a4692003c1b30016001c73a809700fe164c2db81db18ce20bc58dc6c5199520be19782871c1d164e3f08e75012e098c6388b471e261b2c37591bd166204b409a8b4919a6291471540078366002c73a809700fe098c2c98b1b0b6e076c6338b9b01b220bc13b8869000d20be63380d91736076c04b8263105e37e258dce7504c62c6a2c9c1b30016044c2c94b1b812e2e7c63880d9048a091c0034593964239d21a1c2f70d2d002e005807f16360d0c005807f0b260492599c643216e19d48594343801601fc1a18b1b897a1bf21a1c343001601fc095859385ee1bf2254cb5f164e333a1a1c051001601fc31686971f7a01b2005c343097a164c0d9807f04c6285c73a8097095204843f08277001616dc0ed8c67173621a406c800680172e7c6388f130d9e1adc0058d70895306cc03f8593068612f450b8e75012e098c08b84a90b6e076c6338b9b1bf20364417c201000d12a603f8343022e12f450b84a8900f415c2a690b28687164c86381b304c610f40958123084e0bc44178b331cea201c04b8b9f18e22c6c20a812d0d9e09141a14b3380fe164c09588ed85ee285a417c59302560bdc21e8421084e110c0d9807f04c6285c4178e748b2706cc4768e750b26047c590c4a90b6e0cd46fc45938366164c47687e11cea098c21e8443084e10844178b21100f16dc4038c6696432c6c0978cd2905f033c0968375163616dc4174b1b812e2cc463848ed8b2601fc4768a95897a285e158869691db04943fec2f71529164e0d98263022a044c028843d088610942138b6306ea164c2db87fd1cea20be6338a171c311ff62c985b7087a1084850844306ea06cc03f88ed0ffa20ba50bc02703b6025c06c8ee08b2712a40d98327087a1084850844306ea01fc131859311db0a1c8b582b10d611ff63fe81db012e0cd43628cb6905f309419a8c528ffb322c6a38d49013e11348b0466782e24daa2c9cb1b0b26009c20a80d90d9e091c19a8df7061237ca2c9c33518a90c9e04b809b1a9d06ce1c18327036604745994415817a) (ReplayFast.packedGroup 6 0x12f458c450995622fdc6a08137197d0ae640481b11a22384c15c8e0288f32d04216402d805a2eb2216cf3108f50d6e04a808917f90d660139134869f2804413434380ae05bc08542679a4e06c62e080208177036c06c80d1190500061c180008087045c80a4001870e002c25e81b10dfa010c088811b0872001c1318c47170a1f8405080bb0d9e1adc3a380011b7500f66cd8dbb1b2a36bc6238b8519e6099c04a83af00790a0661e8db91b160d64652425581aa0d2a0d8c00b008604747fd41598a8214fc29c89e08087002c25e80430dfa10e425d800704c605646dd8c471a52036405e86cf0e8e1adc5c280019b5e0ebc00091b082b3045482e80168087002c25e800702b2010c6238007001610e40ac84bd00860d0c131835b01b202f436786b7085a09ec1408255036236ec28480d9017a1b3c3a38043170a36bc1d7834e885b010c08b8dbb19e62e145178dae86b7010c69443438016001c08f804482b3002c21c84bd000e10b4423835b06a2036423c8159170a37146dd8d95068636ba23cc007001610e4216884706b60d4421984bd022e11e21a8cc3d188a2d5461a8351187111e61ad826301b202f436786b708f22e143f080471b7646c46d7447988f21a4a1adc8471a3e347468c8c1f1cfa0d6c5b2442d8016047c7fd435b81b60d2a1acc1dd0d890d4606f834383ba0d2a0e5c90315e604f409c8baa82b3405434b40459a52366c1998d948017072c005800704c601140ac8c471b7e037405e86d303161ddc0b2815d08ee085e6e1844b1959058e6708cf118ea45946754159808a42840e5800b0f06062c557816524e60562022c1cb0016001c1bc80190902176c0c5815702ca058c0ae804502b30d0c358400b966a072c1a88783000e098c3fe8129001610f421091a506b20564221837508590566003890b087a10848d2878304c628d436486cf0da61af435b877706b6472c0c5812d02b227148d08ac115b22b5410b8d9e86b72f745f08baf01ba1b142a0847a86b32d545c18b7f06b228d406e85411cf1002e0e583510ffa04a4051800706b6164c571800a86b7001c0e5878306a21ff4094882f04c623b4096815b06f2152c35a856306b5242e044809517b51ad64f586b50d922ebc36a91448ac71bf43168f1f0ac64b3235ac9eb138a242c6dc81dd1b150d6e1ad86b50d9a421c65648ed8316072a417c0a3170627fc5c2800b06b207740e881d716ee2dd45b78b2b0df91ff60e5810f05ee0d443c1800704c620bc863843d088610843fe812d06ea27b4476816107fe49cc97882f30686370a476c00704c610b451a86cf0d6e0d6c3c1800704c60d0c59c861904ee23b45ee8baf045e2f62476c089005a28d448586cf138a00fc6dc8a1d1ab51ff60e58351105e10f421085e12142043c3c180a3000e098c8cf88ed0ffa263a51ad087017a037465348ed8f06001c5c18b8506b22ce40eb827716dd20be3c1882f021e001c13187e1188e028457b88ec93db2d845a68b5516fa2dec050804d15ee45ea2a5cc3d18820ec42a5490b8d9e009404489c5121527ae84380bd01b6326a4e2c6c90d9e1af435b91a10816472a4c7c7e1188e028405d86cf0d6e0d6a1acc35916a9242e65280d112150d6e5f18dbb239a37021accb4d16fa2d6c04786c486a32cd40e5811906b20d4413f85e7165d0d660e5810d0f06001c13183590fc2311c05080bb0d921af44768443031636ec5f18375025a0d6a476c379031604b46dd8be306b747246d94359823221a421e84430bce0d6c1ac90af20c521a62408696908f211c048809916f9211e5b280951a3d144e2898847012a023c5a5484796d202245e44513812202640458b4e88bf21a461a43d399be2f3c0a18c92873330945d08c291856136460941cb83961e0c00385130256048c476898f07060e6462382631b7634a46568099108e0f4a1ccc05705e202a48ca918102d2117c1cc498f905e04aa485ca9f1b6123b600388ed1216098c20a490b91da144c09181cb000e098c8c0854d188d23be3628c8091db144c095882f039522de09b813b17bd22d66c9832d1b4d21a61968c36908f1b3c06c8dc5170a32b401790a9143a07746af82771b290e66085842307324b6a3f6cbfd026e332a35dc0df01a630222a6cd2917c6370c09f854c8a27072c3c1800704c61fb4289905d07520e0c6dd8d29188e036435d80bc8a27001c3c181cb0fda211c0e58513000e1e0c3f68263024a0e0c3688d29188e10548c0828714ee2cc2289c0070f06072c3f68513108f044c00b47ed8fda20be24083428fdb144c37e8fbd1ee51cce477898e8de730546208c3d1746136462146d1a09e412c5ed45c18a6e4bca289c28104f609540d88e511ee5072e3c19273039510b66208c3d16aa0ec421641cb8f06001c13185c10a2634a46238dc501b202f401086cf116e14f437982771abe072c6bb8289050a32b46d4813920751aee36690ac8b830d0c289454d81b202f4744854c8b7f2f0c640814f1a4910b661f8c3d1216301c5d1842d187515360c4809101162d322a5cc4316aa2e8c4e28c3a8a63335460a8ce918ea412c904451388860d647b944a98b82152c2df44719b2a34a41968da8882b2f8c6948c47195a022c09b8b30808b36cc6238cf3195a41dc6e1401797c634a4623801719e5001e0038387008909d67b385f11e89))))) (q (q (q (ReplayFast.packedGroup 6 0x9ca312c0d301be326c2db8cb28a27025c423434f908e026c0498b68808f12043478383008d09560138029004a2d4a023c047090200b4434837f000e04ac43d82f50d1216cc1d6416382c609542db8d4316d2322c049834e808f00b44348513070e011a0d9c337048a06ca289c4bd05ea04aa1d6d29d07960eb447b89232592008212ace7d108e095468c4327a48e0a3473741639a4e35145b58c91064e0d3a023c869097a19d433c802d0c8604ac05181230caa02bc02f837f0882108c085816f25120e0c2898047253a010e1ac8281033e010c0b143ff86f20ffa2f0ca5314d222a22e0c00313fa2b3c56d8203154914c600382f889b334fc2db8d3c89131224438853710dd10b642b842d10c1072e89f84ed159105360e5814c891314f49bf4479803e042a216c4a710d50f1e06980df195d0a76308829c805b120400382b300590e66197896e805b00b433d84810d2e12f4339837f072f20ac2204241897a0492016c481000e0acc01641999de618442448082805b1204216802d0226480c34b417f828a335a016c02d085a01ac25d837f0902190c34b859110f6110405180830bce11bc2d88397033215d2016c02d02fe10b4240824107320e0c26c43998976001c7b4839884830e1c1c1824087330084430884b04560f1a016c17f085a198c01684bb08f21024298822b848a20ea016c42d0cc6102425d802d073202ec03f822a885b41742164083809e020c83644d98b8204bc09a8cc686a30d446c4448997fe44fa216c481070e0e0c34b806d048201440bf84bd0c86198c09280a30caa014c2d98679091210b2120c07f008f011c12043c785560f1a216c563085a08f441a422b8456091c66a8bc31a461364692422b8d561b140508c72808f39f411580468b83342c09d8c7a8ac7025c36844898ac6122223cc4790e65053641489031776053463942418482309203fc07f0da1164e63a81351951158e0978139027634022a6c337065e3122298c6d1085912264818af3027a2eaa23cc337176110b63798531055b02848ab407f813601fa0e9c1db03a607641568d6486b3036435d43518b6e37521a7ce7d0d8a0d3c06ac0d518410d3e362834b0706309212acb651a3a320412a8d1e833f10241a886c5033e2d6a139c2ad04e5067e362834b1941058e204819f02c50cce84181b50a0e17a2156d111161d09ce0ea81dd1ab9090660f85b7185908ae58f85b711dd067e04c8c9b013e46b48ab8aff027219ec6c34163986a16dc62741499a3216dc69840478d8a322a021c03f013207540ee8d6f192e35ac5b98bd1231e010a016c02f0059010e375926480170b3417c4007800e002c0008149008e010c120819f056e10fc1a380030382098c1158dbf15c6311c6dd8d2901ba0264010816305063652115c2630c3236fc1398c46833f011c0a481c10002052402380431fea190c0058241000e098c6df8c4715be36ec69480dd01322cc4010812d02c636545228287212d058e156832d06b236a401882931aed010e0238149001612f40e08693001612f434b8643008e000400584bb0c0a201c0218417070a067c143863680871864000800b097a001c1318163108e285c021822b187e307c60a834f085a04cc09a8332845708ac139c0dd1cf202f2115cd2119d62cc469681351b4219ec6de41638016047c80a404782920004005800702c60904115811b008e0adc21f8273188e32b46dd8b85012a11e436242738c3236fc6238cad045e02d61ba8db2808f098c0038001001605240b182410456044408d82731b7e311c6568dbb170a33cc0138a35005e025402380b50d9e1adc8d88daf08f300841c085411b8909ce0c58aaf02ca3f9a120c4bb082e0df41f98625087d08ae0b181490002002c258800704c608ac4238dbf1a52311c656809f22c22cc4222844b089a04b46e18db307f613c2115c1630016001c13181151a52311c6dd8cf30132105488941638002002c2448163070a2bba0b1c00b097a1a5c2a6800b097a1a5c30c8001000e098c0b18043048228d43698777037608aa120cc1f182a04bc603422b845611ec690812f194d08ae23d8cea82c7002c32186050086098c00380010c32002c0a4822b108e11e451a86d30eee1b3c35b81210bc218ac13b827302c6090421b8563235e164c57885c08ac7211c2b184788bc318644238479146a1b4c3bb80bb0b832cc423d8d2088f330fc23c8c1e8ac7211c5988b64845712ec82e4149801612ec11585630b82052459684170bc2179c2ed85e3084e0adc51d8e36829317042b1800b0456044408d8001000e098c6df8ae31b76311c56f8be319e62e1406e80bd138a05245928da88b83158c115800b0976170459684170bb60adc950818a8b83158c005822b0222001c2e08be319e6050c65645c18ac6002c115811b0002001c1318dbb188e2f8c5c289c51469164e65083af1949158e005822b097a1a5c2a6c11d2029152e6948be3026e32b220acd29025e32b2199cc430cf630da115c00b0002105421f85e3000e098c199800b097a285c00584bd0d2e000420a843f056e10942f185db0bce415c31b827d0a96064c1158e7b0a8a07222a5c43f0bce176c2109057053e42dc14d4415800e002c13183470006152c199cd2915c6311c00b8115022e10542a68d9b02da0ccc5228d948a970d1c001800b086e) (q (ReplayFast.packedGroup 6 0x42cc85b41638af63ad46b3407f8b7e22dc6c78ca880cb31fc09d8d0e80b73d548214047866e2f9a016c011003a429a00bc2cf1a75004600e801102f60e1c00b8011022a0e0c02d804702fa394400e8011002e460403282fb00fe13841ce810d000200b203fc0650cfe016c023812509e20de42004065808e007403f405b802e00740b9838300fe011e00b8f710023004425d8017008e47b40328010808f0e1c00884bb0706004400b81630256007476580010016016c0be8011003a005c0b191811e3614240234163822201961bf83ca80b7394400840478362334c8a18c708023072c0be8383002e460400e86430002084c02d84bd1c5a468c15980a31f32157c2b3857700860e1c02382fb0cfa02bc00884e1068600b60d684d8802305f405180170c8619f417d8383003a468c1c383ad23020acc01680e509e23dfc24b85e908820c9c126828d068e06c4118818f17fa33246dc8d7f026e0042023cf99070e0eb478d81b1008d016e0b1867d03960e0c00b801d0c860a04270805b068611e4057405b82fa000415980650426072c00b9181003a0a7408b805a853b019400081cb11a10a060008213039613c417c835082c705f400e8f1b0002005c8c08162842705f40008017230200740b98f1b02c70acc0b14201995a04e46d441cb802e03fc0e5801d201d06b61d689d90a9616dc0d641fb84523e220d7d143188d063e0c787f525ce06bc72685f50a19016e7bb805b107d074e7bb805b80b6152a0e5c0f3002d05f61c3817c835b1fb46a8417d803a1814778412587363f6200bc01d002e3b2c09284bb0002062c816821282f71f0c0e541258642005c1c1801d097601fe1bf924310f61a0a01ec56300fd007e37080ec802f007c240818b00020acc00b801d0089007e0928481002e0e0c21c800109da00f40908321003a3c6c1c3801e807b049424080010566005c00e8ee3070610e408d816102ca0e1c01e817b06b605f42db92b91c0505f66fc8ccb1736343463382011651049600b80650249007e159801d05a606b428d905d003e05f20d6c1b105723892032c4811f42000400e82b3031605840b38162808b0194022419f875a1f8409781ad079216dc669417b970a2e7c2db8b9a82c71f0c14e4017802e12f400e8481002e0e0c23c84390866190c00084b1023a047c0cf817b092a13c42d883fb03f60e1c3f083ad03a6058c097867d0bd23ea428d81b119a507ee78d860d1cde0a3429641d3856600b402184790c8607ec94a867d0bd23ea428d81d3091210545cf834b1c2d05ee00e812d02f60e1c0fdc3ad0fc2010c15982ad069d067e00b811d09020e0c08f8001087207ec24a819e84e70f1c623419f803a0acc1c3802d00860eb417c8319253a0a046ca8273033d07ee00b811d09020e0c08f8043000200740fd8179070e1f841d6801d070e0acc418801f03a60cbc1a741fb802e0474000817d06360be200bc0170bb6006200bc1fb003a19642af868308be15941c1801709e20de49278a5889b30084431883b10961e444284017a3c205ec94e801688bf0dfc43d8a7282c7058c1d643c798e216dc63341fb800200741e341638fc2058c0fd81330b6e383a1e9c3d308be2f0409b8c7e892b00740a48479870e265a22fc131025e2ee220acccb0d8a319a1e4c41519e50f1e81682f8875b39d469441fb83f6340c0978cbc873b03fc9564061873a01821ccce5d1dd644445424397802a41d21acc8570816216a1a8c351092a13940c5812086a304ac8d18128866f164c09d812f19dd074e35a81d31aae075c6c9426795122ba451641fb826604e463e41af92ee102c4a9419790ca218c42e885b0ece00820a4c643019e184485940bb8a7a14dc4af402d86b202ea00ec007029200b400e4159862a40ca059c0e7016500b624081590ce619ec016869706fe12f41cb4159805a3e847798321053900b6016801d83160072016c481003a05840af869702aa12f41bc815d025a060c00386111de638bc8058bff0d620e0c08c837f154e056494e8dab1b6a36c45ed8db7005a2df20acd2e71012063c94e8370803b007400381498c5a0aca016c3e323d10076003802d003a116c00f83870902001c016801d230219cc1bf8c310a3619ec32183790d2e4a541c184bd014605648c2812d02ee05242b1819703f60e64515419786a20d3a0a4d1010292099c19584d8803f44440d7801f216e065c308829a84270be409241fb987a36c419b8ce880db07ec109878c803b00b4240801d06fe1a3c39f80a31665007600e84810d1d00761bf887b0d1216cc2b5855f1136120400386970d620bd41c1829b158a0f2400e806d07590d4606c915700124e121a7c54d08bd0cde019832f81b2202a0d9c5f31acd00b60038481056600b206ac01d08f100b6016800701aa444414c40d589021a3c016837f0cea001c44d9111053d00b6240802d000e0aca021c513069d00b6021802d09021a3c09540bb81760354602416382c604cc0978c9e82c7339c09c8c7480870e1c1c18042808f22d419783371b9d010e24086970caa0bd41bf84bd0a3a00b402381630a2619cc2408643000e028c0918441015e108c333804303a63e8428981b3078e144c0d88350808f011c003848105650d4619b835082b315240ac435186a20d2c5c4415983a6056435a8d92878f18941e346b583a6) (ReplayFast.packedGroup 6 0x2aac5018b0503fe2b9a0a3c0a3023a010203cc0030a022c4c5a38a0f04062ae2020c0ef00f20104316895880f3010419a8aa08083028c07783830a0603bc2ec81a3066618cc23f83790a0201e408b811f0a0a000413b8e7b15760e3413e8147226201041338a7b14d629e44c38a8084cf0284197826684fb179433d906084ef068c28280ef08fe000400183470ade15849c6811f0bca09f413b4505866617640d1898b0c650eee5768acb0b6e2bd2199c1a301de18a41dd427780060d1c2808957204627ea0d1c11701de0e0c077827700060d1c2b7856106f2047c9c6850501de18bc3168003068e140403c89970bc2000c1a38501115a255c4e189f713f6142c0d1832f149109de2ec85e30bbe140413b8332866b2b7c19a8b128a2f000c1a385610a0e145a03cc07911122a4a3c8c61721ba118473f46c790da0c0442846878d0e2c2a0bfc6c70f2205fc6424791827204cc63b46c79a6a32d40978cfa8c4311f4000446d8bf243bc310443b9b7636cc5f18daf0d8e33ca18cc46d06ea10ea0ddc31903751a2615588ca850320241808280837706ec34480d7180908360d2858504191a1627786848f1f17e4155824f06024bec84a473b860a1dec71d92c28bcf179c20c83610c061dac751873a868b0de41a247838c76169c0f087a68acb106c2b24441847222821b9c30525863a443ce436d8c2a49f48c1836d08810d161a2837289ab16841f5c3610ebe1e7c1f584d501f10af6261863d0b420af23bdc3051e051b9e23790fe8dab025491e466f8afe08ec0f0820a884b43ac2de806307124d0215ec36109f6106c72982bd084a1dfc03781df0f3e1b5411b44b989721b9c33747178cd21c5c81747678e5a10023a7c1c721211d1e2f790ec8e8b16e43bf46fd8b1e1bf239dd27701f11cce20c843c843f0bf410f472b8b5a48fa393c69f0fce4062212c3911d364d521a9c42506a51bf61ae923482070c4c081910b21fd1bce6fe8cbb089638022dcc57d0b71095e12782568dab06e407c46d19ece19342c488a88d7717cc2f889108cdf0c04847866e8d6b130c4bd46b194ea37ba342c2f31c0115c634285e50ae106c601081b122411a2618c81bb184d1a1e0e781d91aed1a1687f867d84b219f21e6c003068e0f3233fc46f087919f67dd82d88927124c250406183e6018227bc4f71b360ca46d4467588de0d4c0114667813e44ba329ce87133621b426889808c4b224441e88ac832b44440ca92008c47027c9a145bf8bb610ea2c9c6230bd10a660e382988093012c02487ac87fb16241fe45698bf21f3430f45658b32399c2484563884610f22a6c63f0f1d152626788a88a5b03d4250451d84a20ac47f9860b2621146e30593388a270ba416f88f28a1b15ec2cc872685030a044eb45098be63e8a276c28326c513667e7864c899317c48824497800e22b224ac3910ef61322240c69f092109a695a893283ff09a40ff888688f31fcc7a492151c9d11c62fc8301049e4cc472040838106248a22fc93d0602275a020c00314162a6c5238a7f166e0ebc0204441838a008a219d383099d105618f90c088030bf499e43ff9ef626b21fec58111510f4e2c288d487971a5471643c79dee1962193c82d103620141938816875b12c4046439f8556212a0cbc57b1d6a249a05cc0b92625053e0a7819726d1031684386c90daa03121cec4211f490d6e0458a32869702541a54359813228321a8c599158d0d3e2f38a6285a307bc1684339812a2c9a13ac58104e90cde2be839e864f0ba439541fb82d24db20bdc05902f505be0b781fa818b034406241598c22056218cc0d916810b4e2ce924a859f155455a40058122001215cc2dd06710a762f9865285032604205895c84e72f5c5028baf02722f0a118cda51962346a112ca4d04d62992109c2451121074e5108470839729546d74181809a06020d6c5b526121d120ccc877116505ee11281f881770c745e94011817600420a4ceab1d6626320a3c56f0ad20ff2055c23d048a21fa046cec5234d020e49984a71281019685d85bc807b15e42bf88a8805b00b466f8c93028e354a016c065025e04d466840119e9e258a000c01d0022427400e8001007a02341c38281132e00b40a4403d811a000400e8011007a020c1df887b014605ec3424083807a00740088387011a190c4cb8083216e02ac3088230810700740089096807b0e0c046803d025a033c8dc8000807b0234000801d0022072c1c38273075a0dfc43d86851c6e020c85b803d013a455a0cbc13f02762ee2046c383003a004400081cb011a0e1c0cc81ac811b084c0e9802d011a00740088fb5070e11cc7288196811b0e0c000802d20da00740088379070e0d64046827283a70e0c008801d1c7a0004302808303960a741e981ad022618bc0e9429d803a004471e80010c0a020c1bc802d1c7a063c42d42818782105a118c681211a490a0c7caad0e9e1cea046cbfd1c32332c7118dbb011a29f204dc08f01362f8a005c09100cd00060c784bb003a00440c78aa70d0e072c765812302560004005414f9926354c0a78bce831f063c109c01d002242720c7c417005a004400e818f0f86184471b8084831f00b400e8011031e184434085690291063e1c3801d039600441ff8379005a06b41ac818e839700b40c5418f99962e6c6338e191c46284c5fe417b8c86))) (q (q (ReplayFast.packedGroup 6 0x10ce2c486270e1e081a02dc2fd00b610021cec2fb05fa1a0c2d98842800b0cdc002426b88aa00020eace6901ce0bfc5698a6681470b840f487af0b8a172454c876680db13a413581d509be13ac260806d01460e744bd8421001a10f481f84bd12ae39844ea439d86024dec3f7839d0e52001c2a48910873b0084219839c88d3001c445443380420ede25e8a5c873b0c049bd87ef0d3a40dc349839d076e0b846b343b7873a15e4096897f07220c049bd87f70e7a1fc438e87f30f4a0ad400387b11ed64af448c852f054a12e4127898d067a09bc074824922ad0e762f885f5000e24621b9c5f11acd028e26f826b135a0c0426080a280db01b44d6830101474dec3f78729014611a448740a3800e26b2036c06d01460bdc9a340a3800e40dc15a845f13aa028c456406d825a0ad4036897b08be245421988ac80db40dc036890111160e4418082df03ca15fc835406da06e0c049bd87f30fde1d643af87a50e52068426786910c3a156c2a88899001a12f47cf834706ba22443128ec3076e01b41f4426b83aa13a426f84eb04d6108400684bd1f3e0dd427a42ef8afe091413ac70b0f4a1792135c4eb04d6246c16e84c109be13a40ea802113ba0bbc252893f073a00347cf89c9068e1a4c43c827485df27742f982dd130226cc1c889d70c9e15ec2cd87e50c96174499988b284d713ac26084df09d2075406689811366008486082b104a20c7479488e7037209ac4ee89f10b5222ca135d0c105f6094415886410a360dcc861852f13ae1f6c45941d589d6075413586410a4222cc25e891b05560b742108617066a093430c929911ce0bbc4e486951f310bbe8658a9d24d627420eac26b09d6137c2748671025a17e417781d5120212f4309c3010405075617784210c82130430b8335049a19a43f7872903aa0c049cc888a83ab130433487ef0e520754234c4cf114907561c8844509820c040ea42ef8c321aba0eac6690fe61d7c2d282ab04ee0754344426b8ce213a413582ef0bf211a44bf8901049e0b948fc446985de09ac33884e909be13ac26084212572184c2d285f90cd21fcc3f887ef0f2a1a7439987171162273c0f284fb154611a44ad47178cd21fbc34e87f10f2a17e438b8e430c4e12947d688908d23246426788b08c27108430982b5257216942fc86190c7e1a4417c866916222c543f987ef0f4a1a743998335049a1f143c08e51082e37e499292ea8f0314bc7d48e5d0b4a1e047f491048f03256c4ea857d24a11cce31f86d1136222c44e3839103ca13e49c042ef84d613ac4ee891b05ca186409682b50d220334177914305f232ea177c2ab049e0bbc459426b8c3213ac222812d019a14843488a6504c609aa338c61909d6111409685eb0bde19c448c80cd0a421a44112426b84d62932338c5ed0bde171427484eb0982190421087331202246c48885a50ce2222c37e88f7263619a2399c6410a411c368eb88a88d133cbc23641d5811602641f44011929a1804331870d03aa0bd43998eab0fe61fdc39e80110f961e0447b894f085e4a5c262889109e64b1c3c740118cc61a2417a929700211a2617a86951cd500463d280071e3e1e4447b855f048a26141748011067618547f086888f232254454922710f91e3e1748d988f03075494b88c7258a182c12c894d0c0219041588561053e06e413288908edb0bd49a3473383aa1c344a682f50c02198c3e58951098a19b43f9870b0e6623e425e901725991cce25e8a6112c2224c90e929711910756491873305ee405439982f70cc64cda002c2df03ca07fc1228fcb15220cec19f81d501be0012399c8f70e1a255c4a686011d561fbc39490d91121080e1018473049e0b742f787330aa51c361808305060e248c17a8ee9252e2102373c5eb0bf24b02357c2f7266d1a3e42784f31b31196e394869d0f7a100218dc31b05ab0b5417a8c168c671824317c421066918a620d84c714cd0bbe2f98e5b05de3faa313c5890c99180e2cd87808bd349ac49d45e5952206749cf45e385da3ecc1228ede8bc30de46fa45df8c16158486045d9919a23ec4b2921d112d1706261821c8b4713ec2d186ae8b6f039480f414f9f2a053a001c0030f21164e00186e68aeb000c2c9451b8006146a2b7c00321b91596001910c8933000c24c45618006467a218c003086115760018a448a43000c51e45178006189a1dec0030779142e0018a408507000c141450780061482282c0030ab9140e001925a8a03000c42a44ed80064c3202fc00300bd124e0018fc480a7000c02940af800602ba23dc003216511c6001907e88b3000c86f43cd800643fa1ddc0030f910e360018e8c86e7000c22c434f800615d219ac0030bd10cce00187be8663026491e432f88f63d04843427d800613b213dc003233909de16e878e84cf13142b242658b4e0dca10fc4930fbd080e16e847083ff0b7c4d141b58bb60d3a0d5c585113d068e2fa8798828f0b8410f40ef8c061db205cc0d91461028e2c4870c80f307540d54003814601e4001868e80f3000c05c404185ce2082001c003070603ba001c0a3028e2a34077804102360f3400183470bca1404283807904f606d413281a303fe18a42e083310776447447c41ff8082046c03c85070ac214042f2827b036a068c32d92bc80f318b4317851700f1068e2f2827b079a000c1a38acf1472) (ReplayFast.packedGroup 6 0x1b2c62384730182045405a4029813200a2034c473002a007c42e8069099e060c896809b195a0464679811705a504668b18c4681af0054069c2ad188d030e62380a1002a200a04dc01503a501a66e18015003e370405a8e85235233ca024c12d1e5d007e00f809b1b75007e00f80491b7e01a4656844d02dd007e06186dd0eee01246df801f1a5201a465680d308ed030e0348cad025a074a024c09b0091030602a8cf2813701a46568c47013e007c6948099025a455a034cc4701362f8c0ba8da9003e34a40608099012236ec5c2837d00d20ca46cd811f088501a600f80691a510306060801f1a52036444640c1803e34a404d8be302d233cc12586ea8137007c694809b19e603040b58cad02e6370c045813e8183311c06086e90d7a026c679811d195a007c694812d09ee044c5c280d71581030600f8d2901b2026c679811d195a05b41ad8dc281370304026801f1a5204b462380d90142026c65680c30d92293c36f8dc301d605e47c740d7803e072c6d4409b988e007c694809b04961b5a04dc01f1a5204b404d40c3803e058469440c1803e34a420e86c10d9a058204dc0d320a1007e0968119195a007c36086d9228a311a00fc12d023232b40ab8dc302ca056c67981671b52030c00f8d77018236fc5f1821b22a6026c02440c197c6086c06b844d20a236cc36d86c322a6026c014c3771b75007e01482110186046465681571b86056c67980a702ca2f8c096801f1b7e035c2268db306ee36ec04d904922a5007e0ab8dc302ce059401487c3018611140ad8cf317c6013408c8cad014e04b41c183791b7636cc0d691c909de1afc241801e8053055c6e181671b5205945f1815b19e603046df80290392147c1c1837f06f20602014c0c11b7e046465681571b86056c67980a702ca2f8c017812d031a064c6af802906f236cc026838306fe36ec6d791c906823e0a0c0cdb31b7636bc1a089be8183055c6e1815b19e6046465680a7025a035c0c086db018106060618445023232b42268db306f6371406b81571b86056c67980a702ce05945f1812d0d8606bc1bb8dbb013645946af81930576030436b86e109de120c0c041af97c60f541f7904d013636ea061c1571b8604b408c8cad02b633cc05381af018636fa0d7c1571b86056c0b281ae82af0464656812d02ae36fc1c183791b7636cc1bf844f1b5e46343ab86dd03a71eec62341af825a0e0c1bf83790875055e0d7815719e506be08c8cad089604b405380c3818606bc36b415782ae2f8c08c8cad1422311a0d7c6cb2132311a0b0c055188d047609681ae823327340e08be31b52311c037818b02aa05846e190970232366c1928d95051208b476a92b2823333cc02680a1025a046408e8b851b82149c2428dbb01da1b8c3669099070636fa0e5c21b1aee0a240e94171a0f6473209fd1ad188d02d66df80151b8602d4656844b0cce311a05acc470152060c09f8ee7016a2f8c1668171170a44fc83681131f1a3e149764171802a37046df844301c202441cb83b106fa36ea05ac4431b7e370c070801501160d6c8ab86e9001e1af403a83e3016904fe6df80e1002a311c0b88be3011648248ab813f195a003c6dd816d06b2370a0b8c17102d2370c656844b0ccd04fe079813f188e044c6cd80f1002a2cc413183c30cbe4af209fcdbf01c200545c2809103121ba437586bd1e5604fc0e58be32342472c1ea83a9082d072e376877302d232b42e5816f86ee36ca09fcdbf01c200546e0809103121bac7958dbb239a3cbc5f1817102d2085a098c015228501a604c8049870636ea00ac12d030604c41e4854b195a04ec6e1805707e600bc623809f268604c46568c47013e05bc5c2813f0306152c09d8dc3079247b46dd812d00ae0fcc1008ae115ba00546e081171b3601246e292050d9e01a41d783811b5d01a635b875300d2103c209806703fa166c02583d0809307441428d76802b04c46568c47013e05bc5c2813f054a060c2a5813b1b860f248f68dbb025a015c1f9813915c22b74252812b05b60cec39c83b1002a48143b186cf081e104c35b859b0672019c2bf804882df04c4656813b1b86060c2a58201079204b457191f3227e456c1138c471b663dc41d483bd039504fe0c181310792011409f8113170904fe0988cad0276370c0c1854b025a0f240228201188e027c08b8dc11b2a47b46dd805707e600bc26783b126861a1c153816f20e6466a098c131052a370c09f813502822f8c6798da9059b02a41438183008a0b3408b856306850a560988dbf08f611142328db3188e009c2308033099e0a545ea4461813202440458dbb170a445c5f14295825a11ec230829515c6136c238868689b704b4571855c88f70a5409680ce817338cc36780b91e4d0a560548cf3026636a414a8ae308f504c609684df09d2136c6d48d952302459c679801b013a0a4c0988c471aee1a1c5f1803115d20fce04c808107e636ea26dc4df1b5213a40968dc3027e04d45f18cf301523c74858845709ea41b489f811509b60c449b544f59b6611146e1813f17c604d46798057025a060c5c28045059a042c08b92db1b823dbc8c48dba89d3137c1438da889bf04cc0a08cf32302370a267c0d9188d0b4e022828709ed08ee0f0823b05a50eb607f83ac897311fc9b9445585c2359c3f287dd0fd21c54734873d1565)) (q (ReplayFast.packedGroup 6 0x8de2d781c71c62066c11b836f00ee4962138c6b31eb9099e304897c84c3165c907424b81320f6c8ac42398bde0c041558a86845b037c35c422b8606346a113c63d0722180a110c32b040d086e263938e8433109c13083348407365c33d8d9881d30bd490140b59352020e2668040801b00343e185b312821a2c010893d1de61304339800703fa223c47a8933048a0ba42f782ab152e24e4074892d0bfa106c041852f0a6e4d2449d40838afa187c90787d50f9e155c38587a51d8e082c05a84a8801b3bcc101892d0c92190c1d484c109ce137449489330106108410c800d127a086c2f9821684373d1c3f28759076a0d1c21f4219925a161c2f58f470c961f8c2e687950432390429088f4843317ac2c3864b083e1754496864922c2148447a92bd05560a72101c219004207f449982031e76130c5ff892884330864020893d043607f4499421b8c9204c400392bc843324f430285870c9216cc1d483230a462ffc9448933010624a426082bd26aa1d1449d4217800e23d2101c5eb26b20102100c5eb004107f625889a483db168492e81df07d507ae122801483a71304065884e839700444ae41c9854218ac14c41af84a20a2c2b041ad8c2e15ba0d5c4bf023905be2cc816e83530b9c0f28432833703346c6419780b61c4c2e98e44831b1a2c32e418185c2196a0bcc5ef0bf20f3a0bac23d002901962cc806482e7164408e416fa2de1ed44c2416d8852191423f846704fa0e044b4401d9f6e12dc211801d087905ae0be86050d1618d20b3d2bb1c01058622088d680df08f4170857b0c7e16740f482fd02c219342e285c900b61004037872d0f4a1eb494783891d6d05860f4859d0c7e1f943ee87150f4a39a4110928f24f201bc204840282af01bc2048e0a827f15f49b390f524a104c69ba84a70e4d047e17a869682330e4408c411d8b3215fc12281e522de0b7c0ff87b50849046617080e703aa0bfc3ee87d91ace1cbc2e38480822b12f421083c7003a3e7c1ba928c81df07640ee85ba81d312f4074405380a60e8a074c47d1fa5038e3108fd281af086432c40d388420c62061ca5d259902d61d88ea0813717e4309407b8bf2080a034c42308b10106433804100f601a442880b510da181434584bd000e026c7cc883b10960f4c43140b5816a01a442887fb0602166475487f30fde1fdc38587290e7a20ec002c301000902d605a886d0082219c2cc806910a220ec11581e505be0cdc0ff857f22de43ac42b80630f6a0e2425f85911d3902d62fb809b0b9e010403d806910a21a2c25e93451f3220ec42581ab10c5026e03d804100d22144363868b073901ee020864100d2214431f80211076079403d886d10ce001c115857f10960e7c7af85ef152e47fc870819d10c6210c17d82d11d4a16342d9852f069e0e2487b85970b36219442d81c707ee38c203dc041097a008403488510cc60c042fc933705ee080c4254075863e1d3a030c36101dd0106435806910a2219c003884b21261f74734804121b220ea020c0410976219c435857b00d22144003884b05ca424c3f2875f0f4a1f7471c8e6900ea026c8b988430fc61c7436386110f863bcc34b801d00c20a9419586370a5e16ec2548597081221941cc883b0dfe218a030c4bb04da06740cd8a5d0cfe13c403d804f80d60182020c86710d615ec0348851000e212c17290930fca1d7c3d287dd1c7239a403a809b10c245cc421804f10ae10b402086c7251602d2020c85721261fa439e87dd1cd21f8c38e87e50eb201a442882e5049e013c2bd87fb0ff24c8c02082c50aae07b40f580e901860cec19f8197054e0aa49c240c38492091c061826f04e20aa43528f2b0de21a6474583490351030e8ab8ae9067902d6421886b10ce424c3f287a50ebe1d6479080b523b23bca05ac38f0b36102c9b283e90f1a0ee204dc06910a212c42118eff0942464442b83a10982216c81e8a2724a221b41af852f09ba4a5442e836110c901d64338007109601a4428886b05ca093c027857b01ca1fac0f2883a80d320ec43380b5079a106403a80fb0b26096432386330136212c17480ff10c20394061886b00d217cc72d830d036a1f9442b81c303261c2c4218e5d140e218a061c2590c8e18cc42e83cd1f7601d407f886101ca0bd490191fd10ae21b4060c38f04cd02d604d884b0042219c54b88630eda026c425802110ce2a5c431891710ba01d407f886101ca21ac34b806911c64c0c3ee932d10d9026e003886680eb01d443582f51c923c7a03ac0751076192411c886700d2005433e83cd0d2d01d6812884280d321ac027800710960bec1758069062a21b2034d2c10c020ccc42e404f8be6001c42540299106005200fc0e30d4d005600a8d29003e062a00acc47003e00a467980151b7e04c4656847d1e39003e37486bd00ea003c8ab4029803e133c06b80990122022c6dd8b8517c641b41be83f11b5e311c82e8db3075245b200acc470052013c00a806909ed013e048804f1709005600a809b050e02d204dc06903060112034cc4700d22e140488015013602d69048cac813701a45c28091003e00548ab80a119e63cbc2228f1c80d300a40278015022601a2027c01f01162f8c02783f280d3034c6794029803e01a42228dc3089632b40148b8501863c7467940299b86133c00a8069089236cc01481890dd6) (ReplayFast.packedGroup 6 0xe0c6fc8c57001232ec0178d3b0132188a009c0091976315c00b9142801f08a403c801480170dd46f840098016315c0268d3b002637f40708089006a38040048bef02ce003c1ad4009806a38040268d3b18ae002c01b8cff001205a40158f85010900de09a82ac805707ec0b49219109d002e009804d1a760264048808b1bf22e3c5f7905d077e002a009c03b009a34ec1bf837907060e1c6f88df51bf2380c01580330132004c01b91c0802707740e88012807700240268d3b006a380409681351e3a33fa009c03b1b95002e1e084428013013469d80451bfa0384222800b1bf211dc3b887730d961bb40268d3b0132038401a8e0118ae48147ae80090282029c024400b80160ddc6fa400b809a34ec0228dfd01c200d4222808906be11dc3b787710e9a3cac06483631be2004c0568df9001602843ae8020801734ec1d483bf00162e3a050c445008a37f4044804d1a76038423b876f0e9a03246f883690eea02848ac809101162e3c82e8bee814314ec05040ad888a02240228dfd009a34ec07080351c0211dc3b7874d06d203246f887750ea6026412584110a7202861c08e02808b013469d80a1013a0112050c04d006e34ea022c45d1bea1114022812d0112013469d80a1031237fc37484390e9a03246f840a1825a02240268d3b006a38040c486e90dde1e2426b848519fe05a43a88bee810b013401a8e010082194c95d87c30109022604483d5006a033485390a30d09027604b8d9a81130f5402680350112059c0204089809a34ec01a8e011efe33fc09a8040808b013469d80351c0201040a08def050e0112026c18b019a013203cc1cd1af9013602691a519fe00d47008041029607045f7404da34a33fc04e80351c0205740af8bef1bde315c0508dfd01ba013409680b70d921b7c03c8b8f0112315c050804d015a1b0437183c505fa03aa056cdfd18ae03743c5409d813a03340c540a9822237fa04ec035234a02740678b0902ba37bc62b8bef19fe02840548cff06f237d4026812d1c0201e41c186e51bf21b0c8e340a999fe02845f7804d214e04b47008b8f26be3ce407686e507060de4361818f23410276063818a80f303b4242811b1bfd01560478054806b47140568df506f200d201bc0d918ad00d669d8035006e45ac67f80a9050e37bc0568df500f237f407081890dd21af404e8bef009a45f401d409d87f605dc8368120806f02b46fa8d3b00f2372c06f80b9017a0fec0bb837506ee41b46f88df9171e027401b834a817b02e469d80791062027205cc5e1015b34ec7ba80b9230233fc62b80a11a7601e405640b99a7600cc01a807918ae02748b58cff014202b68ab80a98266029e1438dee813b315c6fe80499a76009c6e580e10172372c0e78d7d05261ac201ac04908b634ec03c8dcb18ae37f469d80e1088a00d2024c45b1bfa34ec222807900922c542ae4081a58e005203cc0990122022c6fc8b8f222e2fba02ac3771bf10146053802f025e0264893403b851235f201cc58f06ba394425d83851e01006e00d8b0700720dfc57e401b946e006c52b809f22c200e457e801b14ae11341ba8b00807300e401d403f83ba02c201cc74b0da6006c52b9087146d00d6013847722c21dc43ba80090d9638cc15380bc803700d455e803f159a13fc27d8035157a06fc37c8a37004e00e457e803100361a6c1be8b02807300d455e84ff09f600ec3a48701007e06fa01ac28915ca0a5c1488035160e00e43d0805115fa01541c08b0c80ab13ec27c861b03ba150a028c2891ff628dc57284fd09f20d343a4874b0dea1b4c03c9111155100e651b8ae513e613f427c86cb0de21d0c03c8aa903260cd42378039069a2bf201cc421146e2c1c21b909914e24694028812a806b27cc0408a8b007210d4141827b006a2b9201ccafd013a2b9457e805501022a2c4f9803880ab0274572805503b22b3202ac457015a033c0408a8b146e009c00d84fd09f20d343a1874b0da601549028a71001205a4352808b1431027627f84fd09f613e41448abd007e06fc8db86fa810328dc00d89f301023fec2908383051206bc8d28b03157a05745388031007e2864050808f0d5502064f98acd01021d2c01d8afd086a0a0c13d8ae506562bea040c081161a28dc4f984f90da61bdc0de8a71234a115c04e8afd036e0a0c554807915c90276054815521622c048d2844509fa13ec165803a8103027451b80db15fa00ec3a0874b0da606f43a68a71010246920dec01b20f1036e4f984ff09f610d41418ae503ba06fc55e8291052e0cd204eca3700361bec38186cb0eae02048d2907914e1020627e84fb088a11741b38b00807f0734566403b89fa13e41a6403984f600d61968afa8037006c54580d9146d006e00d8b0701ba28da00dc01b14ae034451b401b807600fc27f84fb003604b40aa815f02ba29c457d8a19009a020455e81bf0a6a45f200dc039006a00fc27f84fd09f6006c50c81bd013a02a45388a37009a036c34c8ae50df60a240df8abc837b00fc27f84fd09f6033c858844516020d9c3aa8701037e06f200dc03f09fa13ec00d80cf2162111458083670eaa1c0414581bd957a02061448ae501b628da00dc03f09fe13f427d801b13a602041088a3707aa036c5728289157a06f4381875706ca0de4580428b89fe13ec0df40038562000a13ecf991151)))) (q (q (q (ReplayFast.packedGroup 6 0x740078bff04c6199415581e50c7e163494c804511b2233c47088d3118e170446f4045943648e2007c01f04c600743328bff114a22641c888ad23fe2204943889d0986286c00786fd242618941f288aa801f007400f86190cca229445691ff11024a1c44e841b0bfa22a490981b109f2003a013c0451cb9007e00e812d0bde009c2fc82ab003e093c16e827706024bec2a9871b0e6a09bc19d80a5012e455a00fc01f01c2223a00fc01d003e009c96292bf118601ac15585ef00f215a482d859f0b4a24ec03e892a80f3009c00e92c5257e230c29782a1127614dc49e406ba1d20dac1344027804e18642c683ca80af185c31740278c323bec03c86191df6250c459809b139213e430c933705b6015c25e801f04c6036c155801d00f6126c0d2858513f21e5c03581e50a5e1c7c385820d013e253401385d8813f1ffc1d985950a5244441598d628137186400f80db097a015c4e489d109f20aac2fd85331f22432c00787d5112e106c7a4858311463e5c1a3873e80f717dc15589f90f2e1c841a387d713b616fa03cc24f128501ae31e82ab0bde17f420d85d70e4227e44e440578c3216441e5401f803a17bc30c84bd1df64b8427180f526c2108c29681cb26520e242b9856b074e0e9426082ab003e015c959806b0c7e093c18088b31336484c2c581e513a213ec1aa85a121961ab438d840713924d4492b406b85f6250c49686690fe61354909893a80af0aac30c801d266e0b6c77d812d0bde015c40e89431036223c49685f90b4a19a405c846d0fee090c11f84750e7a470419e4057897a190431f807b116649642c581e521b20cd4396861524ba274200fc981013624a200ec01d0033108c2578018803b007c30c801d0d29007e02b82db003a010430c8263097a3bec7cc80db003e27244598a9701b1007e0208f7b060e24e400f893c80af4cec00ec4a3097a007445682e904c64a4c0208641127a093c17f911f1446270c734858d0e6a0cf419d8183258e16cc3088ef3063e0b4424c834f0466048c1fc906c803b01ac00e805705ea18840c584bd0082158c7e9843d088642842788427013e19ec716837507020df452c80790686067a04fc4f10b620bd425e86412602195428084310245015e035818b097a015c120401d80d6062c020801d1de64a7402381150c8218442b0401d8c2212f400e855f0d02195402bcf710255007600e8621097a01043208f1f1c5a0bd402b406b8c4212f402086410b2203ac9018ecb05ea0164035810f00af0354850867f0a02015c2d98679253a027a035c18b00b2045402086410c223bcc94e8561008d01663108ecb01da19cc33b867b031619042c88125069e03ac90182f50a0212f41a9804100d6053402c817b24b20a8a035c3530aba3b9c09180b7053601ac0fc40ed897e038a075c4b70ac503462fd80d081c3186477d40dd8602438206dc9a90042229454b89ac802b084c00a40d98042252417f89211172279c88f8948818b0c041e9401f818a2a3c00f40d18a6e0982067d36525ba1eda064c2450b321fcc3fb87a50e7a3a9c4c2833f067602640ee9270818f0c042cc87370cd643ac19f833b0f6a0e4407780df066216f2028c33702e6004201ec40d0c02030420d805108a21454229401f915200f42f6853d0a22031c1838bf9218a410452187f30fde092412382ab1e921ca444288010a1e007c37a87b3034e064416140c7906e08e441c404f81e201dc02740c5848a2a5c29e90c502de0c1c42440bd8afe0b6c13a40b99e4619b205bc055071a142c0f980228167039c12b40ada6ee1e4c22340ab83ca02cc2e887308153193c32885c70b92154424782c8805700ac00a40a78c2e140a006c00d1185028607382e1098e18a43ee91710aa2153c398409f8462027c0a881411785027e5ef813d1a490276303852a802f16d400b40938c521f72047c605000218c2045c5910355022634b8f1a810b159430585750c6d01e658b915f04f5009e013819b1c6207bc0f9825d2475017e1ef83db17e1015612d92fc80a70384793404d9ca20e1477540498b0a1322022d111090d00ee0f48197208500de17c92bd001100d60e992b6805f132c08c402b81560582013c31d046d005e02f80528027191c10c400f8c7e1d1a005c5db0bcd00260058009013a34ea004c00f1bfa002465d80130de611346fa802717de470c00b4027801e37f40048cbb002611346fa80550015005e0058b8f0126366a005c00b0027002465d80c518ad002e0078dfd001232ec62b809f01a200bc2268df5016e1b3c00991550015004e0048cbb001e37f42268df506f6380c0ed8d9a801f315c0048cbb14da003c70080091976062c69d813b0081003e1c18df9001232ec62b809f01a2003c0158013157e04345f78b8f02e202a2009c02b001e0e0c6fc80091976315c04f80d1004e34ec009812d002e04e47c48def002a0fec05b8df50d9e0c240e681d91afa0a146e5402b801232ec62b8cff006a00ac69d403599fe004c0048cbb028605145f78aaf1bdd00ae09791428027315c00491431975003e01a83831bf2002465d8c5701a2003c1bc8df523662fbc1ee818b02b608d467f400f802600ac69d8c57001232ec8a18009197604e40078dee806b0e0c6fc8099006a34ea015c02b006a002465d86c518ad00d61c18df9011e062c0b28bee8057) (ReplayFast.packedGroup 6 0xd6007802080632fd402f8bf307c6381a012c4b10a0a097412d808c80230014008803100d600940f589f50cae19544aa811d13c900c6012800505b6004401886010b9e00fc0f581e113ea0c1403586570caa011439687f3272e4dec2608034808b00c42fb803f03c20c142bf85990c761c2c3d286a1047619bc75383890b5a018c20492f480630c142cc8ea904ca1fcc018870b041200fc18282450afe166475481490e761f4c3f9853f01be1c2c3d2866f0daa3a9a008c1eb0cc600944fa803f000a0cdc16d863b0b32091427c80110fe60c14755860126f61304349803585ea24ec49480cb125900460f0870b058e19ba002c06b004a01142cc8ea703d6198c34a81e113ea18ec01a804b0fe6001438586a1243a00440ce8ff31225004616792030021012e0f08305048a1664755937b0b9e01cc02b40058b3227d418282450fe61fbc3fb870b0e2a1ca439e926f000a0ccc49d403583d6198c34a860b004a01144c2852f0b323a9c01f83050afe012c803808b0fe61fbc033870b0e2a08ec76383cd04b200d421584ed243a1eac2af841905ae06e433080e5013a129424584630a3a23fa045c66303c20c1412285991d564dec2e78035125201ce0ff833705be1cdc02d91e30ef5012e0f586630d2a182c02289850a5e009401f81e1060a091402580671d56173c300896b0e5616b473d8fe11fe6356439688f30a260b0a033c5991d4e00fc18282450afe1fcc3f787f70e161c5411d87290e7a487493785ad000a1fd47de88f0809707ac33186950c160c142bf804b0fe608ec2af8f1e80970ad402289850a5e08440f586630d2a009401f8305048a3aac9bd86010982012c395927d1cf6083c0e28ff31ab2217c0fb81090742041a022c1eb0cc61a54012803f13ea0c142bf85990f721edc3da87870e0e38e4388916f243a3aac9bd87ab0b86180426081b9008a015c06590890a5e143c0ce8ff310be1f2c47940578c0217dc2cc893b04b201cc91689ab0a06264a022c601009601144bc404b8cc60bcc49281031d0d01163318929006b22bc2768034807f078418284f90afe166431d803f251e1edc3da8e451c721c449bd83e126f100fe0f0830509f215fc2cc863b007e1fcc9bd83d707be391438986a2807f078438a8e3507b24de2012c06b003b0074122857f0b3200fc18081e503fe05bc19b82df0e6e43ac19f833b0096024406f80252406019c40f8b1c807f001c00e89390f963ba401f82e9122100fe05a801d048a198c6cc833309e5007602b803f05b609142bf859900d60074096804503fe45bc19b873721d61ed419d833f00963a9c04c80df04e2019a022c04500d501ee4d787f3054a1e944c484b880f309140b780dd00a214bc15284b880d7198c03c405780d6015c183830500f60be44398e9711d501ee180804480d70bdc04a8057007e0b6c12285990cc601ac045894700f605bc39b8bf90a5e0cec4f482a504cd025602b830105e2251a035c06b115e022e02b859900f63aa430082f7133d01ee3fb873d0fde1ca43f9870b00ae0bdc1788833000a251a035c25100ae00fc16d8599003a21cc41982f1128e3dec8b78737136e1c14053800503ea267a02bc03f05b609142bf85990a1a01ac02b826300f6440c21981d701161b9c86d8ed10bc6150c06f87a30e4a0aba045c2fb060e0c144298845242628a4244407b85b600fc02b826300d614342f5807b05f60c1c4298a29004101ee2f585c50b8609142bf85990c763aa40a487f30fee1c2c3d287ad0e7a48dc5488ea700960eac19d833f012a075c116405785b601ec183864905f20964323857f0b32022c02b80970c021aec906409785b60c1c373803f048a15fc2cc8909104620940d985f305520a9c3f2816322063d9438593270161022e18382450b32436c4d785f309a60ccc484407b80d6010203cc69303d501ae324800705f203cc76c8313020a07ac2c98696807f01ac29881e103be01ec03c8ed7007e211203dc06b03be3b5c01f887280f3077c76b82f105b600fc42681b30fba40941858e3901fe01cc05a8ef8807f01ac298830700d6078c0f381e10ab60b6c2bf859905e201e4475910f1182203c40885e302f2440c86d8f65030a061c01f40798b320c1c03c8ea90fe61e942bf82450fee1cf419d80ef067e061c0c2870b040a1fbc34e8ec70f3e409418580e501fe01ec2928ce50d4a1a9c39182af036626dc26684910726107c34c407b93c6424c48e40798b8617fc812830b01fe278c4da84cd06a101ae0f2804585ea24e200ec2db0cc60bd4454802710a6022c00e402792720cdc7bd895313521644259811c803f079412291730b3a02f4396401d90b20cdc43a400f803e007418d82ab001e007c131801d0bde24f45ff888f125209142bf8a970b36034449c893b0b5618349a4852f241e17f494f892c801f0aac00f801d097a003c3079287258e47ec47080cd0c42034a007c01d0c32007c25e86650556003c171824f0c7e17bc022802721a2036c0d88079093609142bf80d11381009e0228263003e16ac306802700d50116131801f008a16ac306806b0a8e4d22035c01d0c32007c33282ab001e0b8c127863f01b601ac03cc5ef132a270c2fe841b1fb501ae155800f25322a5c90988dc808b007430c801f001e2ffc02281b10936270c4c8897712a617f409f4045803e)) (q (ReplayFast.packedGroup 6 0x1a4c0144005800a00444564005802e003c01083b70009005e0088468800b001444e8011800a004400b801d000e00644d3401d800a004400b899b076e00d448d4019897a297c9a24017800a190400b80190a42001400b801900c60ccc02b40198032018c00c84a30119006625e800705ee4c2c24f892e802f0044002801f004e005c00c8fbd0316007200cc035120d005e00f82df03ca18fc25e8bff006201ac01d82450b3600f4868803f002e0e443b48906802f006400b8904807f2424007899c807b00ec2bf8bff00d6166c12281e50c7e253420b838b26ca102c3db8ad51c8900ee010800f121900c60038994804f19042908005003e008400784bd01c6245200fc4bd0c32007c1db86050d16035c17d8f99004e09140b582a5120e2adc4c8402780be2432008c0110cc6001401384bd05ee030c4ca4027804e24f41998994804f0b7c0138041122a003c010899500da11aa013c01907fd0046002803b000e004401e8027001e00fc01040118eda0ccc008929711a5009e00384bd0082166400c803d00ae24cc49682e9245a00c4210934708f2009a01dc019000e00ec26092c5007a003c010803f08d643a201fc4bd00f100f63318327048a15fc00c88f5121e20640f282df066e031a01dc007025a198c01d803f007a0b6c1749347002222fa01fc2fb05aa4aca01ec2450b324dec3f9870b0e2a0814064926f101900ee0038245097a04b42cc8663000a1014193803b05be0cdc0ff916f06021cd49bd89af067e1fbc06480df0e5220648948f8a8077015c496860b019a11fc069403180820b6c04183071ef624f44968599048a01ec9bd402385be0794787401f897a0bdc0c68020803b12f417b8f72802f006406d80e91d961a2c4de88a7137224dc80d8223093626ec29782a111b5001601d804b097a00ec2228019000a016400b801d1166223c45288ad0c76180417a8eaf01d2106c98a870d0ace072c3f880c10b6e25b200ec0170076016400284bd088a0064174801d135a24f44eb84c505ea3abc0748601003615dc0e5838f0f064744470401d80760014174801700b218642228019048a15fc00f80230c02166475581490fe61fc43fb8f490e161e943b5873d040a3a9c19d833f05520a9c04c801d12662074874841b01921aa47938451007a1d9424a840e803b0914174876d01d200740e581a526b6393a011c2e9097a11144a182f51d5e159c00c8e990d1d007e02c8005097a0bec00f894305ea3abc2b38e58803f111417d857f048a0064300830700820b5449992b321d24c5403287f30f4a261429782a11276406c49c8e511d4a065414040178076016400284bd00320ad400b82fb08be4acc17f8301008226cc459841b003e3e644e4808b0346008a00fc0591166079400282dd0c7e111400f89c92036022c011c9d100fa260200fc8b30afe091400c89b323b6274427d8597003e06740ca8a911302089c382401fa68e4e7c72e87b72722072a00bc03b00b2001400c8017115a26b44eb90d9098a011200bc03b0c1612f40028059007e093c16e84450032007c0cc88b3114a4dec300849d25f6156420d80b30fde220439a854d00821ca4033831d0c3a476c2ad88ab002e0a94315833b1d4a1f440ca8898802f163418e80190c8201541c692350dfa0dd41ab802300ee005c2778899082e00c200fc2dd097a43640f2921f00a21cb40339347003e0bbc473859723b62742033c9c900a222a201fc60b1f32093c16e863f088a006401f80670c0201442ac827d15ae2292033c8b307a6272202cc005097a18143458ecb1c5a035c2af8f7d0982018c02c832100810166302868b01ae0bec0c682db1f321f0c02c4063897a063417a868b1f323b2c49e80671272188450a4059803201644488881114a07a41f64059803207941e989a907da254a002c4bd0032222c487841b000a1814345818d1d9638b406b82db05ea23dc2af82fb11ea3df495481e509822be40204005897a245444584451236014447a82f50eda001494b88be8077008400784bd088a018c003888b048a15fc04882db05ea015c028891b0076016475187b919ca025201dc063000e0084007888b088a12f404882f500ae014448d862103ca0b6c00c890f0c7a15fc1228649117e0bf42ce809700822ffc19089011b42368c568839100e611d425583d1150600ec3c2854107e9025e2ce82fd0c22079416d841b02a6131c78787c115f224043968ec111ee4d4c2d88fe103610166010800f1116079400c890f08363bcc26080970082016417f8af911ed025e010800f17fe24049958095a426244a048c021001e00640318007121e18f4445824524063c7c9a3933711ee159c488838f09f214f48fe805705be079486683d10e5a166c78780951201018e01085fd001e12f400c8915135a0bdc7de930b14a218f420d933712ae15dc4e1838f01221c243be806301ca124426184c712f602565ff804080c700644d68fbd12ae0e3c985857705ee22b41298129127a018c82e82df03ca086c105804101764b1a048c0210bda13e43e3824d04fe09e473d852f248e06c2046c8f3001e24c2045c49b044602b429788e705422742039c63f0b360794067406b91fa003c4b8406791ea248c49c888f1eb2003202fc6050d160f4c4e14057806a23d2025c2f7202901163008fb0807f275c45680c51385) (ReplayFast.packedGroup 6 0xa1c147802c803f007c2ee829e80fb18148ba828d0c860cd43029175050a05f4861407580ae00f46828050808f039c055402da186021200fc02d003e062a016c02d0082007e009801f00e900b6009801f025a011c01640758626005a023c311002d007e009801f00c20c7c94e401f80c22ffc0c580410066190c032807f003e011a031c60502fa18d202fc06503d50126019801300c207ac4404043802601ac122801c80570c7c021402780da0dca011c06d124d006603691708027004c4eb8019006624f200cc0130046245400c89d6804702b4127805f0be602cc03180e701063f0a00cc64300c604b429080ad00323d4c0ce8023063e177a011c063025a029c0f280b30046018c09680a701061cb438592c7040d006604186430a421844031812d0166120c02f806504024c043e180a905f6024c015401380c602cc266805f060e004c756866d0b9a01d2009c06300260c1c05984cd00be020c7bd892321a6251400c8f67143e1f7449d8e39061e3bd4462401380261fbc34e805f0166018c2668ead00da009c02f806d1ece01f404085a700c602cc266812d003a02a40249017040101f602f806d00c602cc266812d06160c4403e90310b3e012400e40819192434c474407d92ce434c4ef40278b8602a2009c25900c602cc2668663025a017c1878f0d060e48bc77a809d0bee0ccc1e6801311ae268415b8983004d01d625390130d3e3a82024c05f0b12441402485f30161018e03a804100c601ce2758a6f00e5018e03a804100fa020445780630021020603a842104c601f40318041088a033411281ac80fb01d403e82b100c23daa03ec04100ea22bc0454075808202cc02f8995015a106c03a8957094e01f44eb84c51d421a7c3f380a480fb017c059807512ae129c4ca841b09062ffc03e8ea10d3e1f9c02f80b3094e02b405240758166265420d80ad0906017c86989c309f217c40408bff00fa25ec1c88033127a01d43f287e30fba2b0c3bc88e109220b0490989ca80eb02b403a805e8103265405a80f300c2409404040b580be434c4e185f10166275c26280ad00be117c03684d8816707f44d640b191f2434c48f40ad80be16047f490d3138502a602f864d0da2434c7f440a7803a017a052c06d0ca1027e18b810502020eb204ed0210041026e2f881a50351020e036805e803f007c28b936a801301b4004407580da1932026c06d1acd010e3e181c723ea0722014c029099624cc46c845500b1009e812831101f606d40e1867e803b00740208027116601b4021807501060bc44478507009901d6210860908fe124c863888f009b3dec452404391660c1c036888b0666223c0088f7b0086018c45284c102d9009e020801d116601b444e8ef50fde1a7402688ac803b010400e889d004e00cc447404d836611a2013c00b00da04c444882ff01ce18a43ee90111ece02a439788a9094a1a7c0268389043500763218041003a18cc1268333001601b4456888f0af6001c17f80e70a12222a00ec03300ca190c29080108017229404d800b01fe12c418a8026801700740058881111e0bec211845911160044905867b0b0e3da4448401d8c22002c9688041111e226444081e9258e22b493381810e25002e9748041013a01d444884b5073622740368ef30f860c7c26084e1003e00cc4568899111e15ec17f801d111617cc85e824f1f461f8c07284a12426002c455401d915a166c18f801c80eb027444e804100da0ea477987c3063e1384873801f006622b43128899111e166c17f8ded006a007622c8075082a2c8c20c88ab017e06e400e409d8082027c448831f0139027e01085eb084601b485c84ad1f8e223c1fe80e505fe3e8c12784591115027644e804104be226426880210b6601b431c85871c860e2c3f281ed000a22aa04dc665114901b603682ed092d026647b84a7121d025e0938674811b001c03c40878606230a029ce5b0fca1f8c3ee870b0e3a39a404690d8808706843f782e520a63c4472b403380661f0c8e8902503e2047c07d81c30b2500ce0198065010100ce019804301e60ccc78e4043862a15c2019c3150c2200cc2b691752016043c07d80f3010e4b1c139804080670ccc0ac80970c5a10bc0ac80970c56007c18a90c10c2218642b884f104b20a8c88880fb01ee0db497b810f0226045c22183750082014c963825504e647b402188e1006608aa029c1bb04aa02648f68043253a00cc60f8d21065e3202019c033027236746d0822f186d00ce6558ca7192a328c0eb803300a5026694e8272812f0c5481692a701e603fc97f402d829e00b2015c065005502563d2870b048a156c2aa8391072a48dc7968ea681233d843e188c2811b07942c482eb044209b2045c061002102260d282eb03ca4364512826c8107018c004407d935a1ad44ca4005800a022203dc00525d501e600292bc80ef00143ad4073800a4bc2036c005257101ae002888280cf001449a4065800a1a5a031c0050d190186002869280bf00144ea4059800a26c202bc0051231015600289ce80a300144a0404b800a2662022c00512b500fe002897e807b0014472403b800a22ea01bc00512e900d600282f8806300144584029800a233c494897f08aa25ea013c7a9020a087c77e82d8803f18b4863401d89a2018200cc5a526fa48b200bc0070023001401b400f800a))) (q (q (ReplayFast.packedGroup 5 0x865ff803e803f0c845ff8e2f1de6165401f8719071615f4028804b007a015431f81e909f60d842d183551c8a1d843da879b07ce3b0c10a80f8801301cc004401987160e3c01b4015808a006400a895c8033004c0018bff1296199400c8021009a1f7473480331246001c00f9173118d008601989230be6001c00fc8bd013220544098146803300642f9800711ed0066943894d064616cc969857b0c7201343f2894f0722130c0f6921312a90056009866300c20052006c6650007000c004801d00be004a004c00300ca00242d8900d00a2000c3e18013004200f48ff800700ad002600680190012000c3218021003e17ac012852109e23bcc02088d908aa004a012c01f00060084006804100120bfc321802508b2148420c80a112d500960018021003e01b40208009099607543ee88e30039007e00680190012190c0208059007e1164290841909e2054c779803c801b002400182b50019006600482b5000601940348010801b019400840098006004c01980510042019401982170af600643f187950bd600cc15590bf12763c6c17d80908007007c012800300da004c0048041003a003401481b31e2200e2014c90f005e2402006c01d0066010401488c3001a3bcc49184f1005623d449d802d203614bc7288938805309140198035002201b4108830311ea17cc014820280730bfc86c402d80da06cc3f287a50be615ec12289ef24c225e2012c0070025000e001801f802618140be83bb04b612c401280fd0cfd000e00980330012014400f8ef300061304019804105fe00fc2cd805900f20e440238030803f010401f805900d600cc028803d00660234038400389e2190c22c800304d6296c7fa40098026007c00491ab0a5e001c12f803300f200b447a80510be606cc3f28f49111e27bc802893b0a8a24e2016c079008200b402082ff0086241c48781310c5223dc3ee804d00721aea021c57b00820bfc12790bd0fba39a49cc801c805b01e402b805900964394396872f0d3e086c1c7809500610026297800704be00cc2d8804105f60c7c00480630cf601e4021802d007a015c03a859d047a1f04127857d0952016c0ab8044805b15ec037802c8087230c47a8a0900a1002618f82fb000e097c0198041054a0a1c3158035001100b645f88d901ce17cc7d34009801200f402b805100b2167411e824f01ce0ae403c8c9d026e016a00fc033000e00d4016801f000e097c01985b10c0a190c03e867b00f2010c03f80af00ba042a03fc041031605fa021c0410086365c17f808680fb007c273808e805b007c321855d003e139c00086050c6d007e310807d0c0a38dc8ba8643003e) (ReplayFast.packedGroup 4 0xc84003800500ae0bf40f484bb047a167400382dd22e60dc4924818304b6097401a8096801708440078005800e002c002800d00223a5c002808a80230124461400d80c205d2005c007000a018415a8010800b0034036863900662ffc003800b002a240449485f30366093c3f287e30fba1c2c38e8e690802233c191928712d6106c9268979000a476c4bb8089113100565ff89728017001c006801f0b3600cc0368639006a002c00d8245121e24cc2f98e5b00a6026c0f291030fca06744d48bc50a5e146400a401f8b36001c01986390722007c8498023004e013425385c5002a23d44888e51111614bc246401f8722166c003803300da15ec31c87e5002200d4032801b0f5a007c01080a303ca2202010c8c303c2223a00fc57b0722166c31c87ad03be18143d280330b660c8c94392890982007c447892d1d8213542f4401f83be0e440f2889d09aa484c455400d800e007c008800d00c1007e07a803300c205d404f804880334a1c00085b30c86286c954925908de0214032400980061844004801517fe0c8403d801f09821394033802100a2012c00c803d03d2087402a85ab0b721cb4003917300ad006602c804b0836005400c841700f618442d980250efe01dc24884a52426012c02a8345043a0d8415f8e06804b15f40f685b900a9)) (q (ReplayFast.packedGroup 2 0xc2001c005000500060008003003a0016331806103d5000e00380010006022c0008033000a01840f5801c800b00cc03081eb00750006002800100c23a5c00b4005800a002c01e4001801601cc00080050066002425d8353007a013c00c400b801a01cc005400d80160014019800100a2001401980090c22) (ReplayFast.packedGroup 0 0x980030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26151 : (runProg 6 (evenMask 217) (s26151,get4 s26151 0) p26151).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [21, 22] [2] 0 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4231 := (m.poolC true [22, 49] [2] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5984 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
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
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h48 h64 h74 h78 h86 h91 h96 h100 h106 h112 h120 h122
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u67 := (R u100 (R u68 Z163 68) 100)
  have u66 := (R u100 (R u68 Z167 68) 100)
  have u72 := (R u100 (R u68 Z170 68) 100)
  have u76 := (R u100 (R u68 Z172 68) 100)
  have u84 := (R u100 (R u68 Z173 68) 100)
  have u14 := (R u78 Z652 78)
  have u88 := (R (R (R (R (R Z1234 u72 72) u84 84) u86 86) u96 96) u120 120)
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s26151 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4127 u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1090,Z5986,Z1090,Z1090⟩,⟨Z2026,(R Z7035 u64 64),Z2026,Z2026⟩,⟨(R u57 Z3011 57),(R Z7767 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z329 u67 67) u72 72),(R (R (R Z5066 u48 48) u86 86) u112 112),(R (R Z329 u67 67) u72 72),(R (R Z329 u67 67) u72 72)⟩,⟨(R (R Z1340 u74 74) u122 122),Z6286,(R (R Z1340 u74 74) u122 122),(R (R Z1340 u74 74) u122 122)⟩,⟨(R u106 (R u100 Z2282 100) 106),(R Z7190 u88 88),(R u106 (R u100 Z2282 100) 106),(R u106 (R u100 Z2282 100) 106)⟩,Z3258⟩,⟨⟨Z637,(R (R Z5366 u48 48) u112 112),Z637,Z637⟩,⟨(R u32 Z1557 32),Z6541,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7367,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3505⟩,⟨⟨Z755,(R (R Z5737 u48 48) u112 112),Z755,Z755⟩,⟨(R u100 (R u68 Z1860 68) 100),(R Z6825 u88 88),(R u100 (R u68 Z1860 68) 100),(R u100 (R u68 Z1860 68) 100)⟩,⟨(R u53 Z2758 53),(R Z7622 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4493,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1153,Z6074,Z1153,Z1153⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z7071 u74 74),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R Z3075 u64 64),Z7838,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5161 u86 86) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1392 91),(R Z6346 u64 64),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2346,(R Z7230 u88 88),Z2346,Z2346⟩,Z3339⟩,⟨⟨(R u78 (R Z699 u74 74) 78),(R Z5414 u120 120),(R u78 (R Z699 u74 74) 78),(R u78 (R Z699 u74 74) 78)⟩,⟨(R u91 Z1598 91),Z6602,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2623,(R Z7429 u88 88),Z2623,Z2623⟩,Z3570⟩,⟨⟨Z875,(R Z5807 u120 120),Z875,Z875⟩,⟨(R u117 Z1911 117),(R Z6886 u74 74),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2818 53),(R Z7655 u88 88),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3794⟩⟩,⟨⟨⟨(R (R u4 Z158 4) u36 36),Z4925,(R (R u4 Z158 4) u36 36),(R (R u4 Z158 4) u36 36)⟩,⟨Z1195,(R Z6146 u74 74),Z1195,Z1195⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u122 122),(R (R Z7114 u74 74) u88 88),(R (R u106 (R Z2187 u74 74) 106) u122 122),(R (R u106 (R Z2187 u74 74) 106) u122 122)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R Z514 u27 27),Z5202,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1464,Z6422,Z1464,Z1464⟩,⟨Z2401,Z7266,Z2401,Z2401⟩,Z3385⟩,⟨⟨Z715,(R (R Z5570 u48 48) u112 112),Z715,Z715⟩,⟨(R u1 Z1663 1),Z6678,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2684,(R Z7460 u64 64),Z2684,Z2684⟩,Z3632⟩,⟨⟨(R Z942 u27 27),(R (R Z5838 u48 48) u112 112),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1965,(R Z6931 u64 64),Z1965,Z1965⟩,⟨(R Z2885 u64 64),(R (R Z7684 u64 64) u88 88),(R Z2885 u64 64),(R Z2885 u64 64)⟩,Z3832⟩⟩,⟨⟨⟨Z225,(R (R Z5029 u48 48) u112 112),Z225,Z225⟩,⟨(R u121 Z1280 121),Z6222,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2228,(R Z7158 u74 74),Z2228,Z2228⟩,(R Z3209 u122 122)⟩,⟨⟨(R u4 Z564 4),(R (R (R Z5294 u48 48) u112 112) u120 120),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1504 32),(R (R Z6491 u64 64) u88 88),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2441,(R Z7308 u88 88),Z2441,Z2441⟩,Z3443⟩,⟨⟨Z738,(R Z5694 u120 120),Z738,Z738⟩,⟨Z1782,(R Z6767 u88 88),Z1782,Z1782⟩,⟨(R u117 Z2738 117),Z7516,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3686⟩,⟨⟨(R u53 Z1027 53),Z5854,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1992,(R Z6980 u88 88),Z1992,Z1992⟩,⟨(R u121 Z2940 121),Z7721,(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4165 u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1099,Z6010,Z1099,Z1099⟩,⟨Z2030,(R Z7042 u74 74),Z2030,Z2030⟩,⟨(R u121 Z3028 121),Z7779,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z335 4),(R Z5077 u86 86),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u91 Z1375 91),Z6306,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2316,Z7195,Z2316,Z2316⟩,Z3263⟩,⟨⟨Z645,Z5384,Z645,Z645⟩,⟨Z1567,Z6550,Z1567,Z1567⟩,⟨Z2560,Z7384,Z2560,Z2560⟩,Z3530⟩,⟨⟨(R (R Z780 u14 14) u48 48),Z5744,(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1871,Z6837,Z1871,Z1871⟩,⟨(R u53 Z2762 53),(R Z7635 u88 88),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3750⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4653 u48 48) u112 112),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1172,(R Z6102 u74 74),Z1172,Z1172⟩,⟨(R u121 Z2121 121),(R Z7078 u74 74),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3095,(R Z7851 u64 64),Z3095,Z3095⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5172 u48 48) u86 86) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 Z1406 32),Z6361,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),(R Z7235 u88 88),(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,Z3353⟩,⟨⟨(R u78 (R Z703 u74 74) 78),(R (R Z5535 u48 48) u112 112),(R u78 (R Z703 u74 74) 78),(R u78 (R Z703 u74 74) 78)⟩,⟨(R u32 Z1609 32),Z6622,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2661,(R (R Z7433 u64 64) u88 88),Z2661,Z2661⟩,Z3591⟩,⟨⟨Z887,(R (R Z5817 u48 48) u112 112),Z887,Z887⟩,⟨Z1924,(R (R Z6900 u64 64) u74 74),Z1924,Z1924⟩,⟨(R u53 Z2822 53),(R (R Z7659 u64 64) u88 88),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z181 1),Z4938,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u32 Z1202 32),(R Z6162 u74 74),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2194,(R Z7119 u74 74),Z2194,Z2194⟩,Z3158⟩,⟨⟨Z532,(R Z5254 u120 120),Z532,Z532⟩,⟨Z1472,Z6442,Z1472,Z1472⟩,⟨Z2415,Z7281,Z2415,Z2415⟩,Z3412⟩,⟨⟨Z719,(R Z5583 u120 120),Z719,Z719⟩,⟨Z1718,(R Z6712 u64 64),Z1718,Z1718⟩,⟨(R (R Z2714 u84 84) u120 120),Z7474,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3639⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R Z5842 u48 48) u112 112),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1971,Z6940,Z1971,Z1971⟩,⟨(R u57 Z2918 57),Z7695,(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z3841⟩⟩,⟨⟨⟨(R Z254 u14 14),(R (R Z5039 u48 48) u112 112),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1302,Z6238,Z1302,Z1302⟩,⟨Z2237,(R Z7165 u74 74),Z2237,Z2237⟩,(R Z3232 u64 64)⟩,⟨⟨Z618,(R Z5299 u120 120),Z618,Z618⟩,⟨(R u32 Z1511 32),Z6502,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2445,(R Z7337 u88 88),Z2445,Z2445⟩,Z3469⟩,⟨⟨Z742,Z5699,Z742,Z742⟩,⟨(R Z1790 u36 36),Z6787,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u117 Z2742 117),Z7533,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3696⟩,⟨⟨(R u53 Z1038 53),Z5860,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2001,Z6990,Z2001,Z2001⟩,⟨(R (R u121 Z2945 121) u122 122),Z7730,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4231,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1129,(R Z6030 u74 74),Z1129,Z1129⟩,⟨(R (R Z2055 u36 36) u48 48),(R (R Z7052 u64 64) u74 74),(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7795 u64 64),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z5131 u48 48) u86 86) u112 112),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u91 Z1381 91),Z6322,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2321,Z7200,Z2321,Z2321⟩,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R u78 Z682 78),(R (R Z5397 u48 48) u112 112),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u91 Z1590 91),(R Z6565 u64 64),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2585,(R Z7397 u64 64),Z2585,Z2585⟩,Z3536⟩,⟨⟨(R u1 Z819 1),(R (R Z5796 u48 48) u112 112),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u53 Z1885 53),Z6850,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2787 117),(R Z7640 u88 88),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3775⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4683,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1178 u88 88),(R Z6118 u74 74),(R Z1178 u88 88),(R Z1178 u88 88)⟩,⟨(R u121 Z2128 121),(R Z7087 u74 74),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z3099 u122 122)⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5176 u48 48) u86 86) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1424 91),Z6382,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u106 (R u78 Z2381 78) 106),Z7245,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,Z3372⟩,⟨⟨Z707,Z5556,Z707,Z707⟩,⟨(R u32 Z1617 32),Z6642,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2667,Z7442,Z2667,Z2667⟩,Z3596⟩,⟨⟨(R (R (R Z913 u66 66) u84 84) u86 86),(R (R Z5821 u48 48) u112 112),(R (R (R Z913 u66 66) u84 84) u86 86),(R (R (R Z913 u66 66) u84 84) u86 86)⟩,⟨Z1939,Z6906,Z1939,Z1939⟩,⟨(R u117 Z2846 117),(R Z7667 u88 88),(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3809⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z4972 u48 48) u112 112),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z6174,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2212,(R (R Z7127 u64 64) u74 74),Z2212,Z2212⟩,(R Z3182 u64 64)⟩,⟨⟨(R u4 Z548 4),Z5263,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1495,(R Z6457 u88 88),Z1495,Z1495⟩,⟨Z2419,(R Z7291 u64 64),Z2419,Z2419⟩,Z3418⟩,⟨⟨Z725,(R Z5683 u120 120),Z725,Z725⟩,⟨(R u106 (R u100 Z1740 100) 106),(R Z6733 u74 74),(R u106 (R u100 Z1740 100) 106),(R u106 (R u100 Z1740 100) 106)⟩,⟨(R u53 Z2725 53),(R Z7478 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3645⟩,⟨⟨(R u4 Z980 4),(R (R Z5846 u48 48) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1975,Z6957,Z1975,Z1975⟩,⟨(R u57 Z2926 57),(R Z7704 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z3860⟩⟩,⟨⟨⟨Z301,Z5044,Z301,Z301⟩,⟨Z1313,Z6253,Z1313,Z1313⟩,⟨Z2241,(R (R Z7172 u64 64) u74 74),Z2241,Z2241⟩,Z3237⟩,⟨⟨(R u78 Z627 78),Z5329,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u78 Z1532 78),Z6514,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R Z2449 u112 112),(R Z7341 u88 88),(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3489⟩,⟨⟨Z746,Z5722,Z746,Z746⟩,⟨Z1808,Z6798,Z1808,Z1808⟩,⟨(R u117 Z2748 117),(R Z7566 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3726⟩,⟨⟨(R u117 Z1064 117),Z5895,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2010,Z7002,Z2010,Z2010⟩,⟨(R u57 Z2951 57),(R Z7747 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4287 u48 48) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1143,Z6061,Z1143,Z1143⟩,⟨Z2083,(R Z7066 u74 74),Z2083,Z2083⟩,⟨Z3052,(R Z7822 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R u4 Z352 4),(R (R (R Z5141 u48 48) u86 86) u112 112),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u91 Z1388 91),Z6334,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2336,Z7225,Z2336,Z2336⟩,Z3319⟩,⟨⟨(R u78 Z692 78),(R (R Z5401 u48 48) u112 112),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1594,Z6578,Z1594,Z1594⟩,⟨(R Z2608 u122 122),(R Z7423 u88 88),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3550⟩,⟨⟨(R u65 Z849 65),(R (R Z5800 u48 48) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1903 117),Z6872,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2808 53),(R Z7649 u88 88),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3784⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4907 u86 86),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u32 Z1184 32),(R Z6130 u74 74),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u106 Z2173 106),(R (R Z7110 u74 74) u88 88),(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R Z464 u42 42),(R (R Z5189 u86 86) u120 120),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1450,(R Z6398 u64 64),Z1450,Z1450⟩,⟨(R u106 Z2391 106),Z7255,(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3378⟩,⟨⟨Z711,(R (R Z5566 u48 48) u112 112),Z711,Z711⟩,⟨(R u32 Z1627 32),Z6666,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2673,Z7451,Z2673,Z2673⟩,Z3617⟩,⟨⟨Z917,Z5827,Z917,Z917⟩,⟨Z1948,(R Z6916 u64 64),Z1948,Z1948⟩,⟨(R Z2880 u64 64),(R Z7676 u88 88),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z213 65),Z4996,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6202,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2221,(R Z7143 u74 74),Z2221,Z2221⟩,(R Z3205 u122 122)⟩,⟨⟨(R u4 Z557 4),(R (R Z5285 u48 48) u112 112),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1499,(R Z6471 u88 88),Z1499,Z1499⟩,⟨(R Z2425 u48 48),Z7298,(R Z2425 u48 48),(R Z2425 u48 48)⟩,Z3425⟩,⟨⟨Z734,(R (R Z5690 u48 48) u112 112),Z734,Z734⟩,⟨(R u106 (R u100 Z1749 100) 106),(R Z6746 u74 74),(R u106 (R u100 Z1749 100) 106),(R u106 (R u100 Z1749 100) 106)⟩,⟨(R u53 Z2732 53),(R Z7502 u88 88),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3675⟩,⟨⟨(R u4 Z987 4),(R (R Z5850 u48 48) u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1981,(R Z6975 u88 88),Z1981,Z1981⟩,⟨(R u121 Z2936 121),Z7712,(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z3866⟩⟩,⟨⟨⟨Z322,Z5049,Z322,Z322⟩,⟨(R Z1336 u122 122),Z6266,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R (R Z2266 u36 36) u42 42),Z7179,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,Z3246⟩,⟨⟨(R u78 Z632 78),(R Z5359 u120 120),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z6530 u64 64),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7352 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3498⟩,⟨⟨Z750,(R (R Z5733 u48 48) u112 112),Z750,Z750⟩,⟨(R u100 (R u68 Z1853 68) 100),(R Z6821 u88 88),(R u100 (R u68 Z1853 68) 100),(R u100 (R u68 Z1853 68) 100)⟩,⟨(R u53 Z2754 53),Z7586,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3733⟩,⟨⟨(R Z1070 u86 86),Z5970,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2018,(R Z7015 u64 64),Z2018,Z2018⟩,⟨(R u57 Z3000 57),(R Z7758 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩,(R (R Z4093 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4133 u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1093,Z5990,Z1093,Z1093⟩,⟨Z2027,(R Z7036 u64 64),Z2027,Z2027⟩,⟨(R u57 Z3013 57),(R Z7768 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z330 u67 67) u72 72),(R Z5071 u86 86),(R (R Z330 u67 67) u72 72),(R (R Z330 u67 67) u72 72)⟩,⟨(R u91 Z1370 91),Z6294,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2295,Z7191,Z2295,Z2295⟩,Z3259⟩,⟨⟨Z639,Z5371,Z639,Z639⟩,⟨(R u32 Z1561 32),Z6545,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7368,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3506⟩,⟨⟨Z758,Z5738,Z758,Z758⟩,⟨(R u100 (R u68 Z1862 68) 100),(R Z6827 u88 88),(R u100 (R u68 Z1862 68) 100),(R u100 (R u68 Z1862 68) 100)⟩,⟨(R u53 Z2759 53),Z7628,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3741⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z4597,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1154,Z6078,Z1154,Z1154⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z7074 u74 74),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3083,(R Z7841 u64 64),Z3083,Z3083⟩⟩,⟨⟨(R u1 Z395 1),(R Z5164 u86 86),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u91 Z1393 91),Z6350,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2347,(R Z7231 u88 88),Z2347,Z2347⟩,Z3341⟩,⟨⟨(R u78 (R Z700 u74 74) 78),(R (R Z5525 u48 48) u112 112),(R u78 (R Z700 u74 74) 78),(R u78 (R Z700 u74 74) 78)⟩,⟨Z1599,Z6606,Z1599,Z1599⟩,⟨Z2634,(R Z7430 u88 88),Z2634,Z2634⟩,Z3586⟩,⟨⟨Z877,Z5808,Z877,Z877⟩,⟨(R u117 Z1913 117),(R (R Z6889 u74 74) u88 88),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2819 53),(R Z7656 u88 88),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3799⟩⟩,⟨⟨⟨Z175,(R (R Z4930 u48 48) u112 112),Z175,Z175⟩,⟨(R u32 Z1196 32),(R Z6150 u74 74),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u122 122),(R (R Z7115 u74 74) u88 88),(R (R u106 (R Z2188 u74 74) 106) u122 122),(R (R u106 (R Z2188 u74 74) 106) u122 122)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z515,(R (R Z5228 u48 48) u112 112),Z515,Z515⟩,⟨Z1469,Z6426,Z1469,Z1469⟩,⟨Z2412,Z7278,Z2412,Z2412⟩,Z3386⟩,⟨⟨Z716,(R (R Z5571 u48 48) u112 112),Z716,Z716⟩,⟨(R u65 Z1689 65),Z6682,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2690 u36 36),Z7462,(R Z2690 u36 36),(R Z2690 u36 36)⟩,Z3633⟩,⟨⟨(R u91 Z954 91),(R (R (R Z5839 u48 48) u112 112) u120 120),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1966,(R Z6934 u88 88),Z1966,Z1966⟩,⟨(R u57 Z2914 57),(R (R Z7686 u64 64) u88 88),(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z3833⟩⟩,⟨⟨⟨Z228,(R (R Z5036 u48 48) u112 112),Z228,Z228⟩,⟨Z1288,Z6226,Z1288,Z1288⟩,⟨Z2230,(R Z7159 u74 74),Z2230,Z2230⟩,Z3211⟩,⟨⟨(R u4 Z566 4),(R (R Z5295 u48 48) u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1505,(R (R Z6492 u64 64) u88 88),Z1505,Z1505⟩,⟨Z2442,Z7314,Z2442,Z2442⟩,Z3445⟩,⟨⟨Z739,Z5695,Z739,Z739⟩,⟨(R Z1787 u36 36),Z6773,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u117 Z2739 117),Z7518,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3690⟩,⟨⟨(R u53 Z1030 53),Z5855,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1995,(R (R Z6981 u64 64) u88 88),Z1995,Z1995⟩,⟨(R u121 Z2942 121),(R Z7722 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4175 u86 86) u120 120),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1100,Z6018,Z1100,Z1100⟩,⟨Z2033,(R Z7047 u74 74),Z2033,Z2033⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7784,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u4 Z339 4),(R (R (R Z5081 u48 48) u86 86) u112 112),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u91 Z1377 91),Z6309,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2318,Z7196,Z2318,Z2318⟩,Z3291⟩,⟨⟨Z651,Z5385,Z651,Z651⟩,⟨Z1568,Z6554,Z1568,Z1568⟩,⟨Z2576,Z7385,Z2576,Z2576⟩,Z3531⟩,⟨⟨(R (R (R (R Z809 u72 72) u76 76) u96 96) u112 112),Z5745,(R (R (R (R Z809 u72 72) u76 76) u96 96) u112 112),(R (R (R (R Z809 u72 72) u76 76) u96 96) u112 112)⟩,⟨(R u53 Z1874 53),(R Z6838 u64 64),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2763 53),(R Z7637 u88 88),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3754⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4665 u48 48) u112 112),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1174,(R Z6106 u74 74),Z1174,Z1174⟩,⟨(R u121 Z2123 121),(R Z7079 u74 74),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3096,(R Z7852 u64 64),Z3096,Z3096⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5173 u48 48) u86 86) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 Z1407 32),Z6362,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),(R Z7236 u88 88),(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,Z3355⟩,⟨⟨(R u78 (R Z704 u74 74) 78),(R Z5538 u120 120),(R u78 (R Z704 u74 74) 78),(R u78 (R Z704 u74 74) 78)⟩,⟨(R u32 Z1611 32),(R Z6626 u64 64),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2663,Z7438,Z2663,Z2663⟩,Z3593⟩,⟨⟨Z888,(R (R Z5818 u48 48) u112 112),Z888,Z888⟩,⟨Z1928,Z6901,Z1928,Z1928⟩,⟨(R u117 Z2843 117),(R Z7661 u88 88),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z182 1),(R (R Z4945 u48 48) u112 112),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1205,(R Z6164 u74 74),Z1205,Z1205⟩,⟨Z2196,(R Z7122 u74 74),Z2196,Z2196⟩,(R Z3179 u64 64)⟩,⟨⟨(R u91 Z535 91),Z5255,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1473,(R Z6450 u88 88),Z1473,Z1473⟩,⟨Z2416,(R Z7282 u64 64),Z2416,Z2416⟩,Z3413⟩,⟨⟨Z720,(R (R Z5656 u48 48) u112 112),Z720,Z720⟩,⟨(R (R Z1734 u36 36) u42 42),Z6716,(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u53 Z2721 53),Z7475,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3641⟩,⟨⟨(R u4 Z973 4),(R (R (R Z5843 u48 48) u112 112) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1972,Z6943,Z1972,Z1972⟩,⟨(R u57 Z2920 57),(R Z7696 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z3854⟩⟩,⟨⟨⟨(R u78 Z263 78),(R (R Z5040 u48 48) u112 112),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1305,Z6242,Z1305,Z1305⟩,⟨Z2238,(R (R Z7166 u64 64) u74 74),Z2238,Z2238⟩,(R Z3233 u64 64)⟩,⟨⟨(R Z620 u14 14),Z5301,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u32 Z1513 32),Z6506,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2446,(R Z7338 u88 88),Z2446,Z2446⟩,Z3470⟩,⟨⟨Z743,(R (R Z5718 u48 48) u112 112),Z743,Z743⟩,⟨(R u100 Z1796 100),Z6791,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u117 Z2744 117),Z7544,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3719⟩,⟨⟨(R u53 Z1041 53),Z5861,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2003,(R Z6991 u64 64),Z2003,Z2003⟩,⟨(R u57 Z2947 57),(R Z7732 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4265,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1132,Z6038,Z1132,Z1132⟩,⟨(R (R Z2056 u36 36) u48 48),(R Z7053 u74 74),(R (R Z2056 u36 36) u48 48),(R (R Z2056 u36 36) u48 48)⟩,⟨(R u121 Z3039 121),(R Z7796 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z5134 u86 86) u120 120),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u91 Z1384 91),Z6326,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2322,(R Z7201 u64 64),Z2322,Z2322⟩,(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨⟨(R u78 Z686 78),(R (R Z5398 u48 48) u112 112),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u91 Z1591 91),(R Z6566 u64 64),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2599,Z7405,Z2599,Z2599⟩,Z3538⟩,⟨⟨(R u65 Z840 65),(R (R Z5797 u48 48) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u53 Z1888 53),Z6854,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R (R Z2805 u86 86) u120 120),(R Z7641 u88 88),(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩,Z3776⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4687,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1179 u88 88),(R (R Z6122 u74 74) u88 88),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u106 Z2163 106),(R Z7093 u74 74),(R u106 Z2163 106),(R u106 Z2163 106)⟩,(R Z3100 u122 122)⟩,⟨⟨(R Z436 u74 74),(R (R (R Z5177 u48 48) u86 86) u112 112),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),Z6386,(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨Z2382,Z7246,Z2382,Z2382⟩,Z3373⟩,⟨⟨Z708,(R (R Z5559 u48 48) u112 112),Z708,Z708⟩,⟨(R u32 Z1618 32),Z6646,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2668,(R Z7443 u64 64),Z2668,Z2668⟩,Z3613⟩,⟨⟨(R (R Z914 u66 66) u84 84),(R (R Z5822 u48 48) u112 112),(R (R Z914 u66 66) u84 84),(R (R Z914 u66 66) u84 84)⟩,⟨Z1942,Z6908,Z1942,Z1942⟩,⟨(R u117 Z2847 117),(R (R Z7672 u64 64) u88 88),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4973,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 Z1268 121),Z6178,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2215,(R Z7131 u74 74),Z2215,Z2215⟩,Z3183⟩,⟨⟨(R u4 Z551 4),(R (R Z5278 u48 48) u112 112),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1496,(R Z6462 u88 88),Z1496,Z1496⟩,⟨Z2420,(R Z7292 u64 64),Z2420,Z2420⟩,Z3420⟩,⟨⟨Z729,(R (R Z5687 u48 48) u112 112),Z729,Z729⟩,⟨(R u106 Z1743 106),(R Z6734 u74 74),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2726 53),(R Z7487 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3647⟩,⟨⟨(R u4 Z982 4),(R (R (R Z5847 u48 48) u112 112) u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1976,(R Z6958 u64 64),Z1976,Z1976⟩,⟨(R u57 Z2927 57),Z7706,(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z3861⟩⟩,⟨⟨⟨Z302,Z5045,Z302,Z302⟩,⟨Z1315,Z6254,Z1315,Z1315⟩,⟨Z2242,Z7173,Z2242,Z2242⟩,Z3243⟩,⟨⟨(R u78 Z628 78),Z5331,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1533,Z6522,Z1533,Z1533⟩,⟨(R Z2450 u112 112),(R (R Z7342 u64 64) u88 88),(R Z2450 u112 112),(R Z2450 u112 112)⟩,Z3493⟩,⟨⟨Z747,(R (R Z5725 u48 48) u112 112),Z747,Z747⟩,⟨(R Z1817 u67 67),Z6804,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u117 Z2751 117),(R Z7567 u88 88),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3727⟩,⟨⟨(R u117 Z1065 117),Z5914,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2012,Z7003,Z2012,Z2012⟩,⟨(R u57 Z2953 57),Z7752,(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4393 u48 48) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1146,Z6062,Z1146,Z1146⟩,⟨(R u57 Z2095 57),(R (R Z7067 u64 64) u74 74),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3072,(R Z7831 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R u4 Z353 4),(R Z5146 u86 86),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u91 Z1389 91),Z6338,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2342,(R Z7227 u88 88),Z2342,Z2342⟩,Z3321⟩,⟨⟨(R u78 Z693 78),(R (R Z5402 u48 48) u112 112),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1595,Z6582,Z1595,Z1595⟩,⟨(R Z2610 u122 122),(R Z7425 u88 88),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3563⟩,⟨⟨Z859,(R (R Z5801 u48 48) u112 112),Z859,Z859⟩,⟨(R u117 Z1905 117),(R Z6873 u64 64),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2809 53),(R (R Z7651 u64 64) u88 88),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3786⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R (R Z4914 u48 48) u86 86) u112 112),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1186,(R Z6134 u74 74),Z1186,Z1186⟩,⟨(R (R u106 Z2183 106) u122 122),(R (R Z7111 u74 74) u88 88),(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R Z5192 u86 86),(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨Z1453,(R Z6402 u88 88),Z1453,Z1453⟩,⟨(R u106 (R u78 Z2392 78) 106),(R Z7256 u64 64),(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,Z3380⟩,⟨⟨Z712,(R (R Z5567 u48 48) u112 112),Z712,Z712⟩,⟨(R (R u32 Z1628 32) u64 64),Z6668,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2675,(R Z7452 u64 64),Z2675,Z2675⟩,Z3618⟩,⟨⟨(R Z938 u27 27),Z5831,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1949,Z6917,Z1949,Z1949⟩,⟨(R Z2881 u64 64),(R (R Z7677 u64 64) u88 88),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z5005 u48 48) u112 112),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6206,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2222,(R Z7146 u74 74),Z2222,Z2222⟩,(R Z3206 u122 122)⟩,⟨⟨(R u4 Z560 4),Z5291,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1500,(R Z6486 u88 88),Z1500,Z1500⟩,⟨Z2438,Z7301,Z2438,Z2438⟩,Z3427⟩,⟨⟨Z735,(R (R Z5691 u48 48) u112 112),Z735,Z735⟩,⟨(R u106 (R u100 Z1752 100) 106),(R Z6752 u88 88),(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,⟨(R u53 Z2735 53),(R Z7506 u88 88),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3682⟩,⟨⟨(R u4 Z989 4),(R (R Z5851 u48 48) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1982,(R Z6976 u88 88),Z1982,Z1982⟩,⟨(R u121 Z2937 121),(R Z7717 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z3868⟩⟩,⟨⟨⟨Z323,(R Z5053 u120 120),Z323,Z323⟩,⟨(R (R Z1337 u74 74) u122 122),Z6270,(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,⟨(R (R (R Z2268 u36 36) u42 42) u48 48),Z7182,(R (R (R Z2268 u36 36) u42 42) u48 48),(R (R (R Z2268 u36 36) u42 42) u48 48)⟩,Z3247⟩,⟨⟨(R u78 Z633 78),Z5362,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1553,Z6533,Z1553,Z1553⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7353,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3500⟩,⟨⟨Z751,(R (R (R Z5734 u48 48) u112 112) u120 120),Z751,Z751⟩,⟨(R u100 (R u68 Z1854 68) 100),(R Z6822 u88 88),(R u100 (R u68 Z1854 68) 100),(R u100 (R u68 Z1854 68) 100)⟩,⟨(R u53 Z2755 53),(R Z7587 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3735⟩,⟨⟨Z1079,Z5974,Z1079,Z1079⟩,⟨Z2021,(R Z7021 u64 64),Z2021,Z2021⟩,⟨(R u57 Z3001 57),Z7761,(R u57 Z3001 57),(R u57 Z3001 57)⟩,(R (R Z4095 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4161 u48 48) u86 86) u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1097,Z5998,Z1097,Z1097⟩,⟨Z2028,(R Z7038 u74 74),Z2028,Z2028⟩,⟨(R u121 Z3026 121),Z7770,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R (R Z332 u67 67) u72 72),(R Z5074 u86 86),(R (R Z332 u67 67) u72 72),(R (R Z332 u67 67) u72 72)⟩,⟨(R u91 Z1372 91),Z6298,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2299,Z7192,Z2299,Z2299⟩,Z3260⟩,⟨⟨Z641,Z5382,Z641,Z641⟩,⟨(R u32 Z1562 32),Z6546,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7369 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3527⟩,⟨⟨(R u32 Z764 32),Z5740,(R u32 Z764 32),(R u32 Z764 32)⟩,⟨(R u100 (R u68 Z1863 68) 100),(R (R Z6828 u64 64) u88 88),(R u100 (R u68 Z1863 68) 100),(R u100 (R u68 Z1863 68) 100)⟩,⟨(R u53 Z2760 53),(R Z7632 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3746⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4599,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1167,Z6082,Z1167,Z1167⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7076 u74 74),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3084,(R Z7842 u64 64),Z3084,Z3084⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z5165 u48 48) u86 86) u112 112),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1394,(R Z6354 u88 88),Z1394,Z1394⟩,⟨Z2348,(R Z7232 u88 88),Z2348,Z2348⟩,Z3351⟩,⟨⟨(R u78 (R Z701 u74 74) 78),Z5533,(R u78 (R Z701 u74 74) 78),(R u78 (R Z701 u74 74) 78)⟩,⟨(R u32 Z1607 32),Z6610,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2639,(R Z7431 u88 88),Z2639,Z2639⟩,Z3587⟩,⟨⟨Z882,Z5809,Z882,Z882⟩,⟨(R u117 Z1914 117),(R Z6895 u74 74),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2820 53),(R Z7657 u88 88),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4931,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u32 Z1197 32),(R Z6154 u74 74),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2189,(R (R Z7116 u74 74) u88 88),Z2189,Z2189⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R Z517 u27 27),(R Z5231 u120 120),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1470,Z6430,Z1470,Z1470⟩,⟨Z2413,Z7279,Z2413,Z2413⟩,Z3388⟩,⟨⟨Z717,(R Z5573 u120 120),Z717,Z717⟩,⟨(R u65 Z1700 65),Z6702,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2694,Z7466,Z2694,Z2694⟩,Z3635⟩,⟨⟨(R u91 Z958 91),(R (R Z5840 u48 48) u112 112),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1968,Z6935,Z1968,Z1968⟩,⟨(R u57 Z2916 57),(R (R Z7687 u64 64) u88 88),(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3835⟩⟩,⟨⟨⟨(R Z249 u14 14),(R (R Z5037 u48 48) u112 112),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1299,(R Z6232 u64 64),Z1299,Z1299⟩,⟨Z2233,(R Z7161 u74 74),Z2233,Z2233⟩,Z3228⟩,⟨⟨Z599,(R (R Z5296 u48 48) u112 112),Z599,Z599⟩,⟨Z1507,Z6493,Z1507,Z1507⟩,⟨Z2443,(R Z7332 u88 88),Z2443,Z2443⟩,Z3446⟩,⟨⟨Z740,Z5697,Z740,Z740⟩,⟨(R Z1788 u36 36),(R Z6781 u88 88),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u117 Z2740 117),Z7520,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3691⟩,⟨⟨(R u53 Z1032 53),Z5856,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1998,Z6986,Z1998,Z1998⟩,⟨(R u121 Z2943 121),Z7728,(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4227 u48 48) u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1101,Z6022,Z1101,Z1101⟩,⟨Z2046,(R Z7048 u74 74),Z2046,Z2046⟩,⟨(R u121 Z3036 121),Z7785,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z340 4),(R Z5104 u86 86),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u91 Z1378 91),Z6310,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2319,Z7197,Z2319,Z2319⟩,(R (R Z3311 u112 112) u120 120)⟩,⟨⟨(R u78 Z680 78),(R Z5386 u120 120),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1569,Z6561,Z1569,Z1569⟩,⟨Z2581,(R Z7387 u64 64),Z2581,Z2581⟩,Z3533⟩,⟨⟨Z811,Z5750,Z811,Z811⟩,⟨(R u53 Z1877 53),Z6842,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2784 117),(R Z7638 u88 88),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4669 u48 48) u112 112),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1176 u88 88),(R Z6110 u74 74),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u121 Z2125 121),(R Z7080 u74 74),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3097⟩,⟨⟨(R u65 Z428 65),(R (R (R (R Z5174 u48 48) u86 86) u112 112) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 Z1412 32),Z6370,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u106 Z2379 106),(R (R Z7237 u64 64) u88 88),(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3357⟩,⟨⟨Z705,(R (R Z5552 u48 48) u112 112),Z705,Z705⟩,⟨(R u32 Z1612 32),Z6630,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2665,Z7439,Z2665,Z2665⟩,Z3594⟩,⟨⟨Z899,(R (R (R Z5819 u48 48) u112 112) u120 120),Z899,Z899⟩,⟨Z1935,Z6902,Z1935,Z1935⟩,⟨(R u117 Z2844 117),(R Z7663 u88 88),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4946,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1235,(R (R Z6168 u64 64) u74 74),Z1235,Z1235⟩,⟨Z2198,(R Z7123 u74 74),Z2198,Z2198⟩,(R Z3180 u64 64)⟩,⟨⟨(R u91 Z538 91),Z5257,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1476,(R Z6453 u88 88),Z1476,Z1476⟩,⟨Z2417,Z7285,Z2417,Z2417⟩,Z3415⟩,⟨⟨Z722,(R (R Z5673 u48 48) u112 112),Z722,Z722⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z6719 u88 88),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u53 Z2722 53),Z7476,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3642⟩,⟨⟨(R u4 Z976 4),(R (R Z5844 u48 48) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1973,Z6944,Z1973,Z1973⟩,⟨(R u57 Z2921 57),Z7699,(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z3858⟩⟩,⟨⟨⟨(R (R (R Z277 u66 66) u72 72) u86 86),(R (R Z5041 u48 48) u112 112),(R (R (R Z277 u66 66) u72 72) u86 86),(R (R (R Z277 u66 66) u72 72) u86 86)⟩,⟨Z1310,(R Z6246 u88 88),Z1310,Z1310⟩,⟨Z2239,(R Z7168 u74 74),Z2239,Z2239⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z621 u14 14),(R Z5308 u120 120),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u32 Z1515 32),Z6510,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2447,(R Z7339 u88 88),Z2447,Z2447⟩,Z3471⟩,⟨⟨Z744,Z5719,Z744,Z744⟩,⟨Z1803,(R Z6792 u64 64),Z1803,Z1803⟩,⟨(R u117 Z2745 117),(R Z7556 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3721⟩,⟨⟨(R u53 Z1043 53),(R Z5865 u120 120),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2007,Z6995,Z2007,Z2007⟩,⟨(R u57 Z2948 57),Z7735,(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4267,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1135,Z6042,Z1135,Z1135⟩,⟨(R u100 Z2057 100),(R (R Z7056 u74 74) u88 88),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7806,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z5135 u86 86),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u91 Z1386 91),Z6328,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2325,(R Z7203 u88 88),Z2325,Z2325⟩,(R (R (R Z3315 u96 96) u112 112) u120 120)⟩,⟨⟨(R u78 Z687 78),(R (R (R Z5399 u48 48) u112 112) u120 120),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u91 Z1592 91),(R Z6568 u64 64),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2602,Z7409,Z2602,Z2602⟩,Z3540⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5798 u48 48) u112 112) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u53 Z1891 53),Z6870,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2806,(R (R Z7642 u64 64) u88 88),Z2806,Z2806⟩,Z3778⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4904 u86 86),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R Z1180 u88 88),(R Z6126 u74 74),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u106 Z2164 106),(R (R Z7107 u74 74) u88 88),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R Z3101 u122 122)⟩,⟨⟨(R Z461 u14 14),(R Z5184 u86 86),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1447,Z6390,Z1447,Z1447⟩,⟨(R u78 Z2383 78),Z7248,(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3375⟩,⟨⟨Z709,Z5564,Z709,Z709⟩,⟨(R u32 Z1620 32),Z6654,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2670,Z7444,Z2670,Z2670⟩,Z3614⟩,⟨⟨(R (R Z915 u66 66) u86 86),Z5823,(R (R Z915 u66 66) u86 86),(R (R Z915 u66 66) u86 86)⟩,⟨Z1945,Z6910,Z1945,Z1945⟩,⟨(R u117 Z2848 117),(R Z7674 u88 88),(R u117 Z2848 117),(R u117 Z2848 117)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4977,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1270 121),Z6190,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2216,(R Z7135 u74 74),Z2216,Z2216⟩,Z3199⟩,⟨⟨(R u4 Z554 4),Z5280,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1497,(R Z6469 u88 88),Z1497,Z1497⟩,⟨Z2421,(R Z7295 u88 88),Z2421,Z2421⟩,Z3422⟩,⟨⟨Z732,(R (R Z5688 u48 48) u112 112),Z732,Z732⟩,⟨Z1744,(R (R Z6736 u74 74) u88 88),Z1744,Z1744⟩,⟨(R u53 Z2728 53),(R Z7488 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3649⟩,⟨⟨(R u4 Z984 4),(R (R (R Z5848 u48 48) u112 112) u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1977,(R Z6970 u64 64),Z1977,Z1977⟩,⟨(R u57 Z2928 57),Z7710,(R u57 Z2928 57),(R u57 Z2928 57)⟩,Z3862⟩⟩,⟨⟨⟨Z303,Z5046,Z303,Z303⟩,⟨Z1319,Z6258,Z1319,Z1319⟩,⟨Z2252,(R Z7176 u88 88),Z2252,Z2252⟩,Z3244⟩,⟨⟨(R u78 Z629 78),(R (R Z5333 u48 48) u112 112),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u78 Z1536 78),Z6526,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R Z2451 u112 112),Z7347,(R Z2451 u112 112),(R Z2451 u112 112)⟩,Z3495⟩,⟨⟨Z748,Z5730,Z748,Z748⟩,⟨(R u100 (R u68 Z1848 68) 100),(R Z6806 u88 88),(R u100 (R u68 Z1848 68) 100),(R u100 (R u68 Z1848 68) 100)⟩,⟨(R u117 Z2752 117),(R Z7576 u88 88),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3729⟩,⟨⟨(R u117 Z1067 117),(R Z5958 u74 74),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2013,Z7006,Z2013,Z2013⟩,⟨(R u57 Z2955 57),(R Z7753 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4395 u48 48) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1150,Z6066,Z1150,Z1150⟩,⟨(R u57 Z2100 57),(R Z7068 u74 74),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3073 u64 64),(R Z7832 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z387,(R (R (R Z5158 u48 48) u86 86) u112 112),Z387,Z387⟩,⟨(R u91 Z1390 91),Z6342,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2344,(R Z7228 u88 88),Z2344,Z2344⟩,Z3331⟩,⟨⟨(R u78 Z694 78),Z5403,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u91 Z1596 91),Z6594,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2611 u122 122),(R Z7426 u88 88),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3566⟩,⟨⟨Z864,Z5804,Z864,Z864⟩,⟨(R u117 Z1907 117),Z6876,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2810 53),(R Z7653 u88 88),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4916 u86 86),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u32 Z1191 32),(R Z6138 u74 74),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u122 122),(R (R Z7112 u74 74) u88 88),(R (R u106 (R Z2185 u74 74) 106) u122 122),(R (R u106 (R Z2185 u74 74) 106) u122 122)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z5196,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1458,Z6409,Z1458,Z1458⟩,⟨(R u106 (R u78 Z2393 78) 106),Z7263,(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,Z3382⟩,⟨⟨Z713,(R (R (R Z5568 u48 48) u112 112) u120 120),Z713,Z713⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z6670 u64 64),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2677,Z7455,Z2677,Z2677⟩,Z3619⟩,⟨⟨Z940,(R Z5834 u120 120),Z940,Z940⟩,⟨Z1957,(R Z6920 u88 88),Z1957,Z1957⟩,⟨(R Z2883 u64 64),(R Z7679 u88 88),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z5022 u48 48) u112 112),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6210,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2224,(R Z7156 u74 74),Z2224,Z2224⟩,(R Z3207 u122 122)⟩,⟨⟨(R u4 Z561 4),(R (R Z5292 u48 48) u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1501 32),(R (R Z6489 u64 64) u88 88),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2439,Z7304,Z2439,Z2439⟩,Z3430⟩,⟨⟨Z736,(R (R Z5692 u48 48) u112 112),Z736,Z736⟩,⟨(R u106 Z1755 106),Z6758,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u53 Z2736 53),(R Z7510 u88 88),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3683⟩,⟨⟨(R u4 Z990 4),(R (R Z5852 u48 48) u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1984,(R Z6977 u88 88),Z1984,Z1984⟩,⟨(R u121 Z2938 121),Z7719,(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z3873⟩⟩,⟨⟨⟨Z327,(R Z5061 u86 86),Z327,Z327⟩,⟨(R (R Z1338 u74 74) u122 122),Z6274,(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨(R u106 (R u100 Z2270 100) 106),Z7186,(R u106 (R u100 Z2270 100) 106),(R u106 (R u100 Z2270 100) 106)⟩,Z3256⟩,⟨⟨(R u78 Z634 78),Z5364,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u32 Z1555 32),Z6537,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7356,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3501⟩,⟨⟨Z752,(R (R Z5735 u48 48) u112 112),Z752,Z752⟩,⟨(R u100 (R u68 Z1857 68) 100),(R Z6823 u88 88),(R u100 (R u68 Z1857 68) 100),(R u100 (R u68 Z1857 68) 100)⟩,⟨(R u53 Z2756 53),(R Z7596 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3737⟩,⟨⟨Z1084,(R Z5982 u88 88),Z1084,Z1084⟩,⟨Z2024,(R Z7026 u64 64),Z2024,Z2024⟩,⟨(R u57 Z3002 57),(R Z7762 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩,(R Z4123 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4163 u48 48) u86 86) u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1098,Z6006,Z1098,Z1098⟩,⟨Z2029,(R (R Z7041 u74 74) u88 88),Z2029,Z2029⟩,⟨(R u121 Z3027 121),Z7776,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R Z333 u67 67),(R Z5076 u86 86),(R Z333 u67 67),(R Z333 u67 67)⟩,⟨(R u91 Z1373 91),(R Z6302 u88 88),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2310,Z7193,Z2310,Z2310⟩,Z3261⟩,⟨⟨Z644,(R (R Z5383 u48 48) u112 112),Z644,Z644⟩,⟨(R u32 Z1563 32),Z6549,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7371,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3528⟩,⟨⟨(R u32 Z766 32),(R Z5743 u120 120),(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R u100 (R u68 Z1864 68) 100),Z6833,(R u100 (R u68 Z1864 68) 100),(R u100 (R u68 Z1864 68) 100)⟩,⟨(R u53 Z2761 53),(R Z7634 u88 88),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3749⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4649 u48 48) u112 112),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1169,Z6090,Z1169,Z1169⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z7077 u74 74),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3085,(R Z7848 u64 64),Z3085,Z3085⟩⟩,⟨⟨(R u1 Z398 1),(R Z5171 u86 86),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1405 32),Z6358,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2356,(R Z7233 u88 88),Z2356,Z2356⟩,Z3352⟩,⟨⟨(R u78 Z702 78),Z5534,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u32 Z1608 32),Z6614,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2660,(R Z7432 u88 88),Z2660,Z2660⟩,Z3589⟩,⟨⟨Z885,(R Z5813 u120 120),Z885,Z885⟩,⟨(R u117 Z1917 117),(R Z6899 u74 74),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2821 53),(R Z7658 u88 88),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4932,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u32 Z1200 32),(R Z6158 u74 74),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2191,(R (R (R Z7117 u64 64) u74 74) u88 88),Z2191,Z2191⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u91 Z531 91),(R (R Z5251 u48 48) u112 112),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1471,Z6438,Z1471,Z1471⟩,⟨Z2414,Z7280,Z2414,Z2414⟩,Z3390⟩,⟨⟨Z718,Z5575,Z718,Z718⟩,⟨Z1712,(R Z6710 u64 64),Z1712,Z1712⟩,⟨(R u100 Z2695 100),Z7468,(R u100 Z2695 100),(R u100 Z2695 100)⟩,Z3637⟩,⟨⟨(R u91 Z961 91),(R (R Z5841 u48 48) u112 112),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1969,Z6937,Z1969,Z1969⟩,⟨(R u57 Z2917 57),Z7691,(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3837⟩⟩,⟨⟨⟨(R Z250 u14 14),(R (R (R Z5038 u48 48) u112 112) u120 120),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1300,Z6234,Z1300,Z1300⟩,⟨Z2236,(R (R Z7162 u64 64) u74 74),Z2236,Z2236⟩,Z3230⟩,⟨⟨Z615,(R (R Z5297 u48 48) u112 112),Z615,Z615⟩,⟨Z1509,Z6494,Z1509,Z1509⟩,⟨Z2444,(R Z7334 u88 88),Z2444,Z2444⟩,Z3462⟩,⟨⟨Z741,(R Z5698 u120 120),Z741,Z741⟩,⟨(R Z1789 u36 36),Z6782,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u117 Z2741 117),Z7522,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3692⟩,⟨⟨(R u53 Z1033 53),(R Z5859 u120 120),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z2000,Z6989,Z2000,Z2000⟩,⟨(R u121 Z2944 121),(R Z7729 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4229,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1102,(R Z6026 u64 64),Z1102,Z1102⟩,⟨(R (R Z2052 u36 36) u48 48),(R Z7051 u74 74),(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,⟨(R u121 Z3037 121),(R Z7786 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z341 4),(R (R (R Z5108 u48 48) u86 86) u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u91 Z1379 91),Z6318,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2320,Z7199,Z2320,Z2320⟩,(R (R Z3312 u96 96) u120 120)⟩,⟨⟨(R u78 Z681 78),(R (R Z5390 u48 48) u112 112),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1573,Z6562,Z1573,Z1573⟩,⟨Z2582,(R Z7396 u64 64),Z2582,Z2582⟩,Z3534⟩,⟨⟨(R u1 Z814 1),(R (R Z5789 u48 48) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u53 Z1879 53),(R Z6847 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2785 117),(R Z7639 u88 88),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4671 u48 48) u112 112),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1177 u88 88),(R Z6114 u74 74),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u121 Z2126 121),(R (R Z7081 u64 64) u74 74),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3098⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5175 u48 48) u86 86) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1418 u27 27),Z6378,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u106 Z2380 106),Z7242,(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3359⟩,⟨⟨Z706,(R Z5555 u120 120),Z706,Z706⟩,⟨(R u32 Z1614 32),Z6634,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2666,Z7441,Z2666,Z2666⟩,Z3595⟩,⟨⟨(R (R (R Z911 u66 66) u84 84) u86 86),(R (R Z5820 u48 48) u112 112),(R (R (R Z911 u66 66) u84 84) u86 86),(R (R (R Z911 u66 66) u84 84) u86 86)⟩,⟨Z1937,(R Z6905 u88 88),Z1937,Z1937⟩,⟨(R u117 Z2845 117),(R (R Z7666 u64 64) u88 88),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4947,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u57 Z1242 57),Z6170,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2207,(R Z7126 u74 74),Z2207,Z2207⟩,(R Z3181 u64 64)⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R (R Z5261 u48 48) u112 112),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1485,(R Z6454 u88 88),Z1485,Z1485⟩,⟨Z2418,Z7288,Z2418,Z2418⟩,Z3417⟩,⟨⟨Z723,(R (R Z5680 u48 48) u112 112),Z723,Z723⟩,⟨(R (R Z1738 u36 36) u42 42),Z6725,(R (R Z1738 u36 36) u42 42),(R (R Z1738 u36 36) u42 42)⟩,⟨(R u53 Z2724 53),Z7477,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3644⟩,⟨⟨(R u4 Z978 4),(R (R Z5845 u48 48) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1974,(R Z6945 u64 64),Z1974,Z1974⟩,⟨(R u57 Z2922 57),Z7703,(R u57 Z2922 57),(R u57 Z2922 57)⟩,Z3859⟩⟩,⟨⟨⟨Z281,Z5042,Z281,Z281⟩,⟨Z1311,Z6250,Z1311,Z1311⟩,⟨Z2240,(R Z7170 u74 74),Z2240,Z2240⟩,(R Z3235 u64 64)⟩,⟨⟨(R u78 Z626 78),(R Z5309 u120 120),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1518,Z6512,Z1518,Z1518⟩,⟨(R Z2448 u112 112),(R Z7340 u88 88),(R Z2448 u112 112),(R Z2448 u112 112)⟩,Z3472⟩,⟨⟨Z745,Z5720,Z745,Z745⟩,⟨Z1805,(R Z6794 u88 88),Z1805,Z1805⟩,⟨(R u117 Z2747 117),Z7562,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3725⟩,⟨⟨(R u117 Z1062 117),Z5867,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2008,(R Z7000 u64 64),Z2008,Z2008⟩,⟨(R u57 Z2950 57),(R Z7740 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4285 u48 48) u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1137,(R Z6054 u88 88),Z1137,Z1137⟩,⟨(R (R (R Z2080 u72 72) u112 112) u120 120),(R Z7059 u74 74),(R (R (R Z2080 u72 72) u112 112) u120 120),(R (R (R Z2080 u72 72) u112 112) u120 120)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7817 u64 64),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u4 Z351 4),(R Z5137 u86 86),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u91 Z1387 91),Z6330,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2334,Z7213,Z2334,Z2334⟩,(R (R (R Z3316 u96 96) u112 112) u120 120)⟩,⟨⟨(R u78 Z688 78),(R (R Z5400 u48 48) u112 112),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1593,Z6570,Z1593,Z1593⟩,⟨(R Z2607 u122 122),Z7421,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3543⟩,⟨⟨(R u65 Z845 65),(R (R Z5799 u48 48) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1900 117),Z6871,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2807 53),(R Z7643 u88 88),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4905 u86 86),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1181,(R Z6129 u74 74),Z1181,Z1181⟩,⟨(R u106 Z2167 106),(R (R Z7109 u74 74) u88 88),(R u106 Z2167 106),(R u106 Z2167 106)⟩,(R Z3102 u122 122)⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z5188 u86 86) u120 120),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1448,Z6394,Z1448,Z1448⟩,⟨(R u78 Z2384 78),Z7251,(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3376⟩,⟨⟨Z710,Z5565,Z710,Z710⟩,⟨(R u32 Z1623 32),Z6662,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2671,Z7447,Z2671,Z2671⟩,Z3615⟩,⟨⟨(R (R (R Z916 u66 66) u84 84) u86 86),Z5826,(R (R (R Z916 u66 66) u84 84) u86 86),(R (R (R Z916 u66 66) u84 84) u86 86)⟩,⟨Z1947,Z6914,Z1947,Z1947⟩,⟨Z2878,(R Z7675 u88 88),Z2878,Z2878⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z4995 u48 48) u112 112),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1271 121),Z6193,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2219,(R (R Z7136 u64 64) u74 74),Z2219,Z2219⟩,Z3200⟩,⟨⟨(R u4 Z555 4),(R Z5281 u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1498,(R Z6470 u88 88),Z1498,Z1498⟩,⟨(R Z2423 u48 48),Z7297,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3424⟩,⟨⟨Z733,(R (R (R Z5689 u48 48) u112 112) u120 120),Z733,Z733⟩,⟨(R u106 Z1746 106),(R Z6742 u74 74),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2729 53),(R Z7501 u88 88),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3651⟩,⟨⟨(R u4 Z986 4),(R (R (R Z5849 u48 48) u112 112) u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1979,(R Z6973 u88 88),Z1979,Z1979⟩,⟨(R u57 Z2929 57),(R Z7711 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3864⟩⟩,⟨⟨⟨Z321,Z5048,Z321,Z321⟩,⟨Z1325,Z6262,Z1325,Z1325⟩,⟨(R (R (R Z2264 u36 36) u42 42) u48 48),Z7178,(R (R (R Z2264 u36 36) u42 42) u48 48),(R (R (R Z2264 u36 36) u42 42) u48 48)⟩,Z3245⟩,⟨⟨(R u78 Z631 78),(R (R Z5356 u48 48) u112 112),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u78 Z1545 78),Z6528,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R Z2452 u112 112),Z7351,(R Z2452 u112 112),(R Z2452 u112 112)⟩,Z3496⟩,⟨⟨Z749,(R (R Z5732 u48 48) u112 112),Z749,Z749⟩,⟨(R u100 (R u68 Z1851 68) 100),(R Z6818 u88 88),(R u100 (R u68 Z1851 68) 100),(R u100 (R u68 Z1851 68) 100)⟩,⟨Z2753,(R (R Z7577 u64 64) u88 88),Z2753,Z2753⟩,Z3732⟩,⟨⟨(R u117 Z1069 117),Z5966,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2016,(R Z7008 u64 64),Z2016,Z2016⟩,⟨Z2999,Z7757,Z2999,Z2999⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4491,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1151,Z6070,Z1151,Z1151⟩,⟨(R u57 Z2102 57),(R (R Z7070 u74 74) u88 88),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z3074 u64 64),(R Z7836 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z5160 u86 86),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1391 91),Z6344,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2345,(R Z7229 u88 88),Z2345,Z2345⟩,Z3337⟩,⟨⟨(R u78 Z698 78),(R Z5404 u120 120),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u91 Z1597 91),(R Z6597 u64 64),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2613,(R Z7428 u88 88),Z2613,Z2613⟩,Z3568⟩,⟨⟨Z869,Z5805,Z869,Z869⟩,⟨(R u117 Z1909 117),(R Z6883 u64 64),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2817 53),(R Z7654 u88 88),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4919 u86 86),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u32 Z1193 32),(R Z6142 u74 74),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u122 122),(R (R Z7113 u74 74) u88 88),(R (R u106 (R Z2186 u74 74) 106) u122 122),(R (R u106 (R Z2186 u74 74) 106) u122 122)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z493,(R (R Z5201 u48 48) u112 112),Z493,Z493⟩,⟨Z1461,Z6418,Z1461,Z1461⟩,⟨(R u78 Z2394 78),(R Z7264 u64 64),(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3384⟩,⟨⟨Z714,(R (R Z5569 u48 48) u112 112),Z714,Z714⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z6672 u64 64),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2679,Z7459,Z2679,Z2679⟩,Z3620⟩,⟨⟨(R Z941 u27 27),Z5837,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1963,Z6923,Z1963,Z1963⟩,⟨(R Z2884 u64 64),(R (R Z7681 u64 64) u88 88),(R Z2884 u64 64),(R Z2884 u64 64)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z219 65),Z5024,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1279 121),Z6214,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2225,(R (R Z7157 u64 64) u74 74),Z2225,Z2225⟩,Z3208⟩,⟨⟨(R u4 Z563 4),(R (R Z5293 u48 48) u112 112),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 Z1502 32),(R (R Z6490 u64 64) u88 88),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2440,(R Z7306 u64 64),Z2440,Z2440⟩,Z3441⟩,⟨⟨Z737,Z5693,Z737,Z737⟩,⟨Z1765,Z6762,Z1765,Z1765⟩,⟨(R u117 Z2737 117),(R (R Z7511 u64 64) u88 88),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3684⟩,⟨⟨Z1023,(R Z5853 u120 120),Z1023,Z1023⟩,⟨Z1986,(R Z6979 u88 88),Z1986,Z1986⟩,⟨(R u121 Z2939 121),Z7720,(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3874⟩⟩,⟨⟨⟨(R (R Z328 u67 67) u72 72),(R Z5064 u86 86),(R (R Z328 u67 67) u72 72),(R (R Z328 u67 67) u72 72)⟩,⟨(R (R Z1339 u74 74) u122 122),Z6282,(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,⟨(R u106 Z2271 106),(R Z7187 u64 64),(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3257⟩,⟨⟨(R u78 Z635 78),Z5365,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 Z1556 32),Z6538,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7361 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3503⟩,⟨⟨Z753,(R (R Z5736 u48 48) u112 112),Z753,Z753⟩,⟨(R u100 (R u68 Z1859 68) 100),(R Z6824 u88 88),(R u100 (R u68 Z1859 68) 100),(R u100 (R u68 Z1859 68) 100)⟩,⟨(R u53 Z2757 53),Z7621,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3738⟩,⟨⟨Z1088,(R Z5984 u88 88),Z1088,Z1088⟩,⟨Z2025,(R Z7030 u64 64),Z2025,Z2025⟩,⟨(R u57 Z3010 57),(R Z7765 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩,(R Z4125 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26151 ok26151)
