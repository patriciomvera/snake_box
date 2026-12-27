import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s32612 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424613) (lf 990879885126238240) (lf 90117)) (node (lf 8486285992611741450374) (lf 9298122878036193493036) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027399365) (lf 1080987063388209230) (lf 14027399365) (lf 14027399365)) (node (lf 7584194661) (lf 1044913188270882828) (lf 7584194661) (lf 7584194661))) (node (node (lf 1646737) (lf 1080958476085460999) (lf 936845484885508144) (lf 1646737)) (node (lf 97318524510375) (lf 963865985822670894) (lf 97318524510375) (lf 97318524510375)) (node (lf 117112149942421) (lf 9298194964217533874272) (lf 117112149942421) (lf 117112149942421)) (node (lf 1859795) (lf 7674566188674247294990) (lf 1859795) (lf 1859795))) (node (node (lf 14161191059) (lf 1089656) (lf 999920076843614278) (lf 14161191059)) (node (lf 828761849185206420) (lf 8855446060660679245876) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1008925627905540248) (lf 138003608666132) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17114587327) (lf 8117288049742616723476) (lf 17114587327) (lf 17114587327))) (node (node (lf 14832378005) (lf 1144046255808168048) (lf 14832378005) (lf 14832378005)) (node (lf 1564847) (lf 15435874382) (lf 1564847) (lf 1564847)) (node (lf 15101321377) (lf 124809469362224) (lf 15101321377) (lf 15101321377)) (node (lf 3375413) (lf 882787994900594710) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1204359) (lf 3457393) (lf 8117459193125526880288) (lf 1204359)) (node (lf 15637815465) (lf 9372026947921477763116) (lf 15637815465) (lf 15637815465)) (node (lf 44535523139655) (lf 9298122900026426048596) (lf 44535523139655) (lf 44535523139655)) (node (lf 7449927727) (lf 999890386136907788) (lf 7449927727) (lf 7449927727))) (node (node (lf 11476885643) (lf 954862085975212084) (lf 990893079265771576) (lf 11476885643)) (node (lf 62125695688749) (lf 8855473078959908634670) (lf 62125695688749) (lf 62125695688749)) (node (lf 9003002018649834291348) (lf 1022398488668962828) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16980549813) (lf 999890386271125518) (lf 16980549813) (lf 16980549813))) (node (node (lf 14295670933) (lf 8926462030) (lf 14295670933) (lf 14295670933)) (node (lf 16577454247) (lf 12482887738) (lf 16577454247) (lf 16577454247)) (node (lf 120410684874907) (lf 1022421579353014298) (lf 120410684874907) (lf 120410684874907)) (node (lf 3514795) (lf 8117396136133673811988) (lf 3514795) (lf 3514795))) (node (node (lf 4228079639) (lf 9371729710346070769708) (lf 4228079639) (lf 4228079639)) (node (lf 1450145) (lf 14362116182) (lf 1450145) (lf 1450145)) (node (lf 13134604257418382426180) (lf 124809065988156) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3547567) (lf 999913476552523798) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1351813) (lf 3375485) (lf 7010555471708161441828) (lf 1351813)) (node (lf 12550758563) (lf 8855274920576303972398) (lf 12550758563) (lf 12550758563)) (node (lf 131955422724240) (lf 9372026969911710318676) (lf 131955422724240) (lf 131955422724240)) (node (lf 16175194289) (lf 7010429358823966933006) (lf 16175194289) (lf 16175194289))) (node (node (lf 79174434898054) (lf 12483338298) (lf 127557308121148) (lf 79174434898054)) (node (lf 16174686381) (lf 12080234548) (lf 16174686381) (lf 16174686381)) (node (lf 135804653068487) (lf 138003608600588) (lf 135804653068487) (lf 135804653068487)) (node (lf 66528305946681) (lf 122055320633358) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 3825475609) (lf 1135023663390621780) (lf 3825475609) (lf 3825475609)) (node (lf 1531963) (lf 1135009369000886330) (lf 1531963) (lf 1531963)) (node (lf 16980353243) (lf 1022425977802244128) (lf 16980353243) (lf 16980353243)) (node (lf 3227925) (lf 999917874464882708) (lf 3227925) (lf 3227925))) (node (node (lf 2886000675) (lf 7822257251347178405932) (lf 2886000675) (lf 2886000675)) (node (lf 11953940559313576148996) (lf 15033368672) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131957033582760) (lf 124809469526084) (lf 131957033582760) (lf 131957033582760)) (node (lf 3178833) (lf 122056125939738) (lf 3178833) (lf 3178833)))) (node (node (node (lf 335889) (lf 117656804573189) (lf 792724797909237798) (lf 335889)) (node (lf 792728653582860428) (lf 1008901980485697582) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14430134419) (lf 8486511200076538052698) (lf 14430134419) (lf 14430134419)) (node (lf 811091) (lf 7969669057857863204878) (lf 811091) (lf 811091))) (node (node (lf 11879456911) (lf 14228185172) (lf 1044949475510583358) (lf 11879456911)) (node (lf 12550824099) (lf 7896161325630509187124) (lf 12550824099) (lf 12550824099)) (node (lf 66526426865737) (lf 138003608616974) (lf 66526426865737) (lf 66526426865737)) (node (lf 14020088513050675347548) (lf 999913476015652878) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 6107127819) (lf 1135026961925505114) (lf 6107127819) (lf 6107127819)) (node (lf 33539064504365) (lf 9371954898024021098554) (lf 33539064504365) (lf 33539064504365)) (node (lf 1843297) (lf 1022438072698765348) (lf 1843297) (lf 1843297)) (node (lf 3260709) (lf 999887088273063958) (lf 3260709) (lf 3260709))) (node (node (lf 774711505958748292) (lf 139649520484396) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 127008023044291) (lf 17046683768) (lf 127008023044291) (lf 127008023044291)) (node (lf 1958125) (lf 1022438076188426328) (lf 1958125) (lf 1958125)) (node (lf 3359067) (lf 999890387479085088) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 286727) (lf 3408231) (lf 7969849211738563002400) (lf 286727)) (node (lf 3825541159) (lf 981879284820557868) (lf 3825541159) (lf 3825541159)) (node (lf 15638077641) (lf 131948912345166) (lf 15638077641) (lf 15638077641)) (node (lf 7315693613) (lf 6051252709085342334988) (lf 7315693613) (lf 7315693613))) (node (node (lf 7379454317793767374980) (lf 1144008872278605868) (lf 7969849220534656024624) (lf 7379454317793767374980)) (node (lf 105015240155279) (lf 8486484154289517969454) (lf 105015240155279) (lf 105015240155279)) (node (lf 134704738771141) (lf 1080990361923141732) (lf 134704738771141) (lf 134704738771141)) (node (lf 2007157) (lf 1044923084009897998) (lf 2007157) (lf 2007157))) (node (node (lf 12013756563) (lf 16912449543) (lf 1044953874765119568) (lf 12013756563)) (node (lf 1098977826827436180) (lf 1080962874132430900) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12765696388745191374922) (lf 1022413882503069718) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 17114734817) (lf 7010501419716539875348) (lf 17114734817) (lf 17114734817))) (node (node (lf 990879889287708812) (lf 1144052852273938437) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 17114325179) (lf 17046683726) (lf 17114325179) (lf 17114325179)) (node (lf 15101304993) (lf 1022421581366280248) (lf 15101304993) (lf 15101304993)) (node (lf 3277113) (lf 122055857504278) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1335435) (lf 3359091) (lf 8117504229121800667168) (lf 1335435)) (node (lf 3154485291) (lf 98967723868206) (lf 3154485291) (lf 3154485291)) (node (lf 12322920481182758518798) (lf 981901275053113428) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16175194343) (lf 1044931879968833548) (lf 16175194343) (lf 16175194343))) (node (node (lf 9887652990688889487364) (lf 1008905279020367879) (lf 1044939579503132728) (lf 9887652990688889487364)) (node (lf 62125695672337) (lf 1135002771931463726) (lf 62125695672337) (lf 62125695672337)) (node (lf 12618104419557713788998) (lf 1130491476795719692) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8523817079) (lf 7674638246268285353998) (lf 8523817079) (lf 8523817079))) (node (node (lf 5838659603) (lf 963886877550231636) (lf 5838659603) (lf 5838659603)) (node (lf 1107989974287270038) (lf 123157785346106) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 9224362949183415074970) (lf 1022438072027676698) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211529) (lf 990873288056471572) (lf 3211529) (lf 3211529))) (node (node (lf 1288063580436119566) (lf 7822230229749414133804) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 5570601027) (lf 138552827412566) (lf 5570601027) (lf 5570601027)) (node (lf 13208400242012121219142) (lf 15571116092) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3342661) (lf 999920073622388758) (lf 3342661) (lf 3342661)))) (node (node (node (lf 188423) (lf 3473789) (lf 7674674287159932289060) (lf 188423)) (node (lf 33538393350187) (lf 116559910174766) (lf 33538393350187) (lf 33538393350187)) (node (lf 1728595) (lf 1008923970986836054) (lf 1728595) (lf 1728595)) (node (lf 16175145169) (lf 999880490666328078) (lf 16175145169) (lf 16175145169))) (node (node (lf 1140973581) (lf 102263507681338) (lf 15571075132) (lf 1140973581)) (node (lf 1466419) (lf 123157382692916) (lf 1466419) (lf 1466419)) (node (lf 8191327264458147414166) (lf 1022401787338113038) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1693419988130136120) (lf 7969849201842958352398) (lf 1693419988130136120) (lf 1693419988130136120))) (node (node (lf 10805780631) (lf 117656670634070) (lf 10805780631) (lf 10805780631)) (node (lf 33539064487963) (lf 954865383637680186) (lf 33539064487963) (lf 33539064487963)) (node (lf 16980353237) (lf 1022438072430329888) (lf 16980353237) (lf 16980353237)) (node (lf 3162391) (lf 6789095455934860443670) (lf 3162391) (lf 3162391))) (node (node (lf 12013838499) (lf 8855274919476792344620) (lf 12013838499) (lf 12013838499)) (node (lf 116561454579844) (lf 16107044964) (lf 116561454579844) (lf 116561454579844)) (node (lf 131957033337000) (lf 1022435875957178438) (lf 131957033337000) (lf 131957033337000)) (node (lf 3342673) (lf 999920073890824218) (lf 3342673) (lf 3342673)))) (node (node (node (lf 598057) (lf 810742499852582956) (lf 1044936279760240678) (lf 598057)) (node (lf 1062944631225090188) (lf 95665565319214) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48933972369477) (lf 9371954915616207143002) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023669) (lf 5903651735997144842254) (lf 2023669) (lf 2023669))) (node (node (lf 14026940557) (lf 14362402902) (lf 999920076306743358) (lf 14026940557)) (node (lf 31339638579221) (lf 954862085102796852) (lf 31339638579221) (lf 31339638579221)) (node (lf 103971162662587912732344344) (lf 1130491477332590612) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 114852565098911132447113276) (lf 999920073085517838) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12550627467) (lf 123154228772960) (lf 12550627467) (lf 12550627467)) (node (lf 1423171021246464044) (lf 1135009369001066554) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 53332287299617) (lf 1022425978204897318) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227943) (lf 1044925283570057238) (lf 3227943) (lf 3227943))) (node (node (lf 1368103) (lf 94566053691436) (lf 1368103) (lf 1368103)) (node (lf 1035945575395639430) (lf 1080980466318344270) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1941675) (lf 127558584303704) (lf 1941675) (lf 1941675)) (node (lf 3490139) (lf 7674638256163890004000) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 548875) (lf 3359083) (lf 7305793446681575456800) (lf 548875)) (node (lf 11342766245) (lf 8855446056262632734764) (lf 11342766245) (lf 11342766245)) (node (lf 5302214723) (lf 1135039055815114830) (lf 5302214723) (lf 5302214723)) (node (lf 138554573168812) (lf 7969714092754625363980) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 5033385995) (lf 1008901983103090734) (lf 7969930285327948841008) (lf 5033385995)) (node (lf 131403384938639) (lf 9371927869829187059758) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510330671253) (lf 1144046255204073572) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121131061) (lf 7674584203072756809742) (lf 8121131061) (lf 8121131061))) (node (node (lf 10182836929063844724740) (lf 116557158711374) (lf 999920078051573848) (lf 10182836929063844724740)) (node (lf 12819308711) (lf 9298194940028278063156) (lf 12819308711) (lf 12819308711)) (node (lf 12765696388194831515674) (lf 1022431474689376278) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2072801) (lf 6494001592850987663380) (lf 2072801) (lf 2072801))) (node (node (lf 120957017686156) (lf 6641611587432091074604) (lf 120957017686156) (lf 120957017686156)) (node (lf 12819308705) (lf 14227898452) (lf 12819308705) (lf 12819308705)) (node (lf 15101206689) (lf 1022438074040942648) (lf 15101206689) (lf 15101206689)) (node (lf 3440955) (lf 8117423158830949711894) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597603) (lf 3375481) (lf 999917875270189088) (lf 1597603)) (node (lf 3959775243) (lf 8855247898978539700270) (lf 3959775243) (lf 3959775243)) (node (lf 62128917192783) (lf 9298167936022699835476) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040911023) (lf 999903580276637708) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731940491) (lf 1035926877187244039) (lf 1044956072177795128) (lf 9731940491)) (node (lf 11879702701) (lf 837768491972378676) (lf 11879702701) (lf 11879702701)) (node (lf 119311441748119) (lf 124803965485068) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523800663) (lf 1044931880103051278) (lf 8523800663) (lf 8523800663))) (node (node (lf 963853893275631750) (lf 116557158842452) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1515577) (lf 12483231802) (lf 1515577) (lf 1515577)) (node (lf 68725987057755) (lf 127558583795738) (lf 68725987057755) (lf 68725987057755)) (node (lf 3326217) (lf 7674701299961603538964) (lf 3326217) (lf 3326217))) (node (node (lf 6509830169) (lf 810742497637990444) (lf 6509830169) (lf 6509830169)) (node (lf 14161584323) (lf 126458467762266) (lf 14161584323) (lf 14161584323)) (node (lf 131407143297191) (lf 1022435875420307518) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260743) (lf 7010483408616565243930) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1237127) (lf 3383707) (lf 936838887815741476) (lf 1237127)) (node (lf 33538124849165) (lf 11677761582) (lf 33538124849165) (lf 33538124849165)) (node (lf 6107586627) (lf 1080981565830103126) (lf 6107586627) (lf 6107586627)) (node (lf 8892402629997261095088) (lf 6051207674188580175886) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 2214731789) (lf 1135009369000722439) (lf 1044942878440718398) (lf 2214731789)) (node (lf 11289668610479358230546) (lf 12080578612) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 9076798001593970114710) (lf 124804099702798) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007675) (lf 7674728318260832927758) (lf 1007675) (lf 1007675))) (node (node (lf 12416393365) (lf 1135024762902249558) (lf 12416393365) (lf 12416393365)) (node (lf 94905178115550791936065562) (lf 981886980059775034) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 140202833862871) (lf 127558583844896) (lf 140202833862871) (lf 140202833862871)) (node (lf 3490079) (lf 999883789738131478) (lf 3490079) (lf 3490079))) (node (node (lf 1351717) (lf 116559775957036) (lf 1351717) (lf 1351717)) (node (lf 56630687899719) (lf 131956831289446) (lf 56630687899719) (lf 56630687899719)) (node (lf 892971) (lf 127558584156230) (lf 892971) (lf 892971)) (node (lf 3490133) (lf 8117306070738196004896) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1384583) (lf 11543085063) (lf 7969930279830390702118) (lf 1384583)) (node (lf 34637904994343) (lf 8265096203806836424750) (lf 34637904994343) (lf 34637904994343)) (node (lf 51132995510293) (lf 9298194960918998990938) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007219) (lf 7674539167076483022862) (lf 2007219) (lf 2007219))) (node (node (lf 1204243) (lf 15033171975) (lf 1044943978355015748) (lf 1204243)) (node (lf 33538661720085) (lf 963869284357554228) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441764553) (lf 124804502355988) (lf 119311441764553) (lf 119311441764553)) (node (lf 14093884496544902529086) (lf 675621311992741908) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 981886983751221386) (lf 131950321729636) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4228341807) (lf 1135009369001230394) (lf 4228341807) (lf 4228341807)) (node (lf 1585320401054597152) (lf 127558583894054) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3408175) (lf 792716001816215574) (lf 3408175) (lf 3408175))) (node (node (lf 10847144907794660253702) (lf 8265096202707324796972) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 5973286983) (lf 117654455763022) (lf 5973286983) (lf 5973286983)) (node (lf 1958059) (lf 15571116254) (lf 1958059) (lf 1958059)) (node (lf 3375457) (lf 1044931881311010848) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 999906880153747488) (lf 1138821)) (node (lf 11879653541) (lf 1035922480349102124) (lf 11879653541) (lf 11879653541)) (node (lf 12175256455500754599946) (lf 8043744303011894837332) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584211023) (lf 7010501415318493364236) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624254603) (lf 12080021509) (lf 8117540266714912718896) (lf 13624254603)) (node (lf 8781505959783715651726) (lf 9298167915131978907694) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8117540287063797563540) (lf 9372081023002843512934) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7852564565) (lf 7305658328797149446158) (lf 7852564565) (lf 7852564565))) (node (node (lf 12147925139) (lf 8926298190) (lf 12147925139) (lf 12147925139)) (node (lf 12819259559) (lf 9372026952319524274228) (lf 12819259559) (lf 12819259559)) (node (lf 121510733439131) (lf 138003608682518) (lf 121510733439131) (lf 121510733439131)) (node (lf 3227907) (lf 7010555462912068419604) (lf 3227907) (lf 3227907))) (node (node (lf 2214780943) (lf 8264925065921484406828) (lf 2214780943) (lf 2214780943)) (node (lf 1564833) (lf 138552693194836) (lf 1564833) (lf 1564833)) (node (lf 1892579) (lf 104460248924220) (lf 1892579) (lf 1892579)) (node (lf 3244349) (lf 7969885235038023893014) (lf 3244349) (lf 3244349)))) (node (node (node (lf 303109) (lf 3473785) (lf 127558248300576) (lf 303109)) (node (lf 11611234443) (lf 837765193437495342) (lf 11611234443) (lf 11611234443)) (node (lf 12396644407632502259728) (lf 8855473099850629562452) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1657386792662171728) (lf 5534689832924518449166) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1171471) (lf 1135006070465789959) (lf 127556100014140) (lf 1171471)) (node (lf 11879702673) (lf 837768493448773684) (lf 11879702673) (lf 11879702673)) (node (lf 135804250415303) (lf 1022431474018287628) (lf 135804250415303) (lf 135804250415303)) (node (lf 2089207) (lf 1044936278149627918) (lf 2089207) (lf 2089207))) (node (node (lf 5972893719) (lf 116557293224020) (lf 5972893719) (lf 5972893719)) (node (lf 1515701) (lf 1008908577555464250) (lf 1515701) (lf 1515701)) (node (lf 123709890978005) (lf 1022418281220735008) (lf 123709890978005) (lf 123709890978005)) (node (lf 3293453) (lf 1044939577087213588) (lf 3293453) (lf 3293453))) (node (node (lf 1319057) (lf 9297969755648862617644) (lf 1319057) (lf 1319057)) (node (lf 1613893) (lf 139652607492186) (lf 1613893) (lf 1613893)) (node (lf 9076870067985174806694) (lf 1022425980218163268) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408207) (lf 7674638252865355120666) (lf 3408207) (lf 3408207)))) (node (node (node (lf 139271) (lf 3506559) (lf 999903581887250468) (lf 139271)) (node (lf 95119232770189) (lf 138550143057966) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916739) (lf 9298239994716249522262) (lf 14295916739) (lf 14295916739)) (node (lf 958515) (lf 675618013457858574) (lf 958515) (lf 958515))) (node (node (lf 5436088337) (lf 638983) (lf 1044943977952362558) (lf 5436088337)) (node (lf 12148170899) (lf 1008905279020580916) (lf 12148170899) (lf 12148170899)) (node (lf 66526963769431) (lf 1022435872199081998) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056379) (lf 7969885230639977381902) (lf 2056379) (lf 2056379))) (node (node (lf 14564139161) (lf 119855693889626) (lf 14564139161) (lf 14564139161)) (node (lf 1126004372998078618) (lf 1008908577824047162) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1144037465621479638) (lf 1022421580024102948) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3277089) (lf 7010483406417541988374) (lf 3277089) (lf 3277089))) (node (node (lf 95119098552483) (lf 11543543852) (lf 95119098552483) (lf 95119098552483)) (node (lf 98530627489893313900199942) (lf 16107110512) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811083) (lf 1130524466708447312) (lf 811083) (lf 811083)) (node (lf 3490135) (lf 747685503100567584) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1384581) (lf 94566926286892) (lf 828759092486406192) (lf 1384581)) (node (lf 91277957943850287122169894) (lf 9371900848231422787630) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 102762974726248130400518164) (lf 1080987063388242016) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2023603) (lf 6493974567954688507918) (lf 2023603) (lf 2023603))) (node (node (lf 3422773267) (lf 15436128358) (lf 999920076709396548) (lf 3422773267)) (node (lf 99517816152213) (lf 9298140896832749518900) (lf 99517816152213) (lf 99517816152213)) (node (lf 1008925627905638600) (lf 1022431474555158548) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 17114783967) (lf 7674539170375017906196) (lf 17114783967) (lf 17114783967))) (node (node (lf 10403094669) (lf 1135033558256893959) (lf 10403094669) (lf 10403094669)) (node (lf 1432213954964701230) (lf 14362001486) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 15101321433) (lf 1022425978875985968) (lf 15101321433) (lf 15101321433)) (node (lf 3244337) (lf 828744798835245078) (lf 3244337) (lf 3244337))) (node (node (lf 11745419427) (lf 9371900847131911159852) (lf 11745419427) (lf 11745419427)) (node (lf 13490512069) (lf 119854821228622) (lf 13490512069) (lf 13490512069)) (node (lf 2056363) (lf 6493893502061884063756) (lf 2056363) (lf 2056363)) (node (lf 3490145) (lf 1044936279357587488) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 548869) (lf 3457381) (lf 122056528592928) (lf 548869)) (node (lf 1384489) (lf 8265123224305089069100) (lf 1384489) (lf 1384489)) (node (lf 14564270277) (lf 1135030259721961550) (lf 14564270277) (lf 14564270277)) (node (lf 8389533805) (lf 6051198665889813790732) (lf 8389533805) (lf 8389533805))) (node (node (lf 1384601) (lf 94566926450732) (lf 122057602334768) (lf 1384601)) (node (lf 97318524510351) (lf 9298122879135705120814) (lf 97318524510351) (lf 97318524510351)) (node (lf 121510599237829) (lf 9298240000213807661152) (lf 121510599237829) (lf 121510599237829)) (node (lf 1859763) (lf 7969714093854136991758) (lf 1859763) (lf 1859763))) (node (node (lf 10403111059) (lf 1106040) (lf 127558248611910) (lf 10403111059)) (node (lf 1098979476296319140) (lf 9298167918430513791028) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1008925627771322520) (lf 127558583746580) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 9408965512754617893054) (lf 999887088138846228) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14832377997) (lf 138547391594616) (lf 14832377997) (lf 14832377997)) (node (lf 2089151) (lf 16107044942) (lf 2089151) (lf 2089151)) (node (lf 123709890961617) (lf 138003608895536) (lf 123709890961617) (lf 123709890961617)) (node (lf 3473717) (lf 891795194289553430) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1335431) (lf 3482023) (lf 999907979665391648) (lf 1335431)) (node (lf 15637881001) (lf 1135001672419835948) (lf 15637881001) (lf 15637881001)) (node (lf 44535523106831) (lf 9371909876321398472788) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523735119) (lf 7010555458514021908492) (lf 8523735119) (lf 8523735119))) (node (node (lf 13624369291) (lf 954862082686615559) (lf 122058139205688) (lf 13624369291)) (node (lf 62125695688745) (lf 9298194936729743179822) (lf 62125695688745) (lf 62125695688745)) (node (lf 1761367) (lf 1022399588180606988) (lf 1761367) (lf 1761367)) (node (lf 16443416757) (lf 1044926382544830478) (lf 16443416757) (lf 16443416757))) (node (node (lf 7822230218758660702340) (lf 9060679758) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16577454231) (lf 116560715481146) (lf 16577454231) (lf 16577454231)) (node (lf 9224371956933029675210) (lf 1022424877887946778) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3547567) (lf 1044936278552281108) (lf 3547567) (lf 3547567))) (node (node (lf 4228079631) (lf 6862999537914772619308) (lf 4228079631) (lf 4228079631)) (node (lf 104465954111648) (lf 126458199326806) (lf 104465954111648) (lf 104465954111648)) (node (lf 13134604257418382426148) (lf 124809334456380) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3195205) (lf 1044949472826228758) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1613957) (lf 3391869) (lf 999895885305741348) (lf 1613957)) (node (lf 12550758539) (lf 837765196256067630) (lf 12550758539) (lf 12550758539)) (node (lf 131956429430928) (lf 1135023662652391508) (lf 131956429430928) (lf 131956429430928)) (node (lf 132507057856689) (lf 7231790287708884205582) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 95667176464518) (lf 12483354682) (lf 990910671452045372) (lf 95667176464518)) (node (lf 16174686377) (lf 116560312827956) (lf 16174686377) (lf 16174686377)) (node (lf 122609976533143) (lf 127558583681036) (lf 122609976533143) (lf 122609976533143)) (node (lf 1693419988264583256) (lf 127552878772238) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 5972959257) (lf 1144030862645379156) (lf 5972959257) (lf 5972959257)) (node (lf 34638710399027) (lf 8265096210403906191418) (lf 34638710399027) (lf 34638710399027)) (node (lf 139103322218709) (lf 1022431475360464928) (lf 139103322218709) (lf 139103322218709)) (node (lf 3277077) (lf 999920073488171028) (lf 3277077) (lf 3277077))) (node (node (lf 3422871587) (lf 7896044227642150830124) (lf 3422871587) (lf 3422871587)) (node (lf 117111478853827) (lf 138553498501216) (lf 117111478853827) (lf 117111478853827)) (node (lf 1080992019110232232) (lf 138003609059396) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3211601) (lf 7674701303260138422298) (lf 3211601) (lf 3211601)))) (node (node (node (lf 598033) (lf 119855827861509) (lf 8117360117232259432486) (lf 598033)) (node (lf 1062946280693907620) (lf 95664223141934) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14698569923) (lf 8855446081551400173658) (lf 14698569923) (lf 14698569923)) (node (lf 811059) (lf 8117243010447808053262) (lf 811059) (lf 811059))) (node (node (lf 14026940559) (lf 14362001413) (lf 8117540274411494113342) (lf 14026940559)) (node (lf 12550824083) (lf 8265096207105371308084) (lf 12550824083) (lf 12550824083)) (node (lf 66526426865689) (lf 127558583697422) (lf 66526426865689) (lf 66526426865689)) (node (lf 14020088513050675347516) (lf 1044949472289357838) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 6107389979) (lf 1144034161180262490) (lf 6107389979) (lf 6107389979)) (node (lf 68723570860085) (lf 1035930175722520634) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332555800657) (lf 124809469263908) (lf 53332555800657) (lf 53332555800657)) (node (lf 3309861) (lf 1044923084546768918) (lf 3309861) (lf 3309861))) (node (node (lf 810740302977712260) (lf 954857684640317484) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 963880284776317062) (lf 139654889193596) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1941731) (lf 1130524467245318232) (lf 1941731) (lf 1941731)) (node (lf 3391835) (lf 1044926383752790048) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548871) (lf 3424615) (lf 8117423164328507850784) (lf 548871)) (node (lf 3288670245) (lf 9298140892434703007788) (lf 3288670245) (lf 3288670245)) (node (lf 15638143177) (lf 138546787418190) (lf 15638143177) (lf 15638143177)) (node (lf 8389500973) (lf 6493974566855176880140) (lf 8389500973) (lf 8389500973))) (node (node (lf 1138699) (lf 11678031918) (lf 8117423173124600873008) (lf 1138699)) (node (lf 131403519221903) (lf 8855419035764380090414) (lf 131403519221903) (lf 131403519221903)) (node (lf 119311307415701) (lf 1135033558256894052) (lf 119311307415701) (lf 119311307415701)) (node (lf 8389599349) (lf 6493992582353198022670) (lf 8389599349) (lf 8389599349))) (node (node (lf 14161240211) (lf 16912539772) (lf 999920077514702928) (lf 14161240211)) (node (lf 1098979476296204436) (lf 98964100382772) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 12765696388745191374874) (lf 1022418280549646358) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 2089201) (lf 7674584206371291693076) (lf 2089201) (lf 2089201))) (node (node (lf 120957017735316) (lf 1144052852743716988) (lf 120957017735316) (lf 120957017735316)) (node (lf 140200551866543) (lf 117661971955796) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101272273) (lf 1022424879901212728) (lf 15101272273) (lf 15101272273)) (node (lf 3309881) (lf 127553415643158) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1597579) (lf 3391859) (lf 999913477223612448) (lf 1597579)) (node (lf 3959791659) (lf 8043591159733843034158) (lf 3959791659) (lf 3959791659)) (node (lf 12322920480632667160590) (lf 9298140914424935563348) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 17114734831) (lf 855760899175579660) (lf 17114734831) (lf 17114734831))) (node (node (lf 1206973497100812292) (lf 98964972798004) (lf 999913478834225208) (lf 1206973497100812292)) (node (lf 11215841098488869093392) (lf 1144009971320422446) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12618104419557713788950) (lf 1022407284762116108) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8121147495) (lf 7969786151448175050766) (lf 8121147495) (lf 8121147495))) (node (node (lf 10256777027746147745798) (lf 981901276059746388) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1107986675349635222) (lf 12483067962) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 9224371956382669815962) (lf 1130524463084568602) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227913) (lf 122055723286548) (lf 3227913) (lf 3227913))) (node (node (lf 1288063580436086798) (lf 7896017206044386557996) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 5033746499) (lf 139652339056726) (lf 5033746499) (lf 5033746499)) (node (lf 13208400242012121219110) (lf 1022424880303865918) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3162439) (lf 127558248218646) (lf 3162439) (lf 3162439)))) (node (node (node (lf 319495) (lf 3506557) (lf 8117396144929766834212) (lf 319495)) (node (lf 33538393350181) (lf 117659421818926) (lf 33538393350181) (lf 33538393350181)) (node (lf 5839167571) (lf 8486511197877514797142) (lf 5839167571) (lf 5839167571)) (node (lf 16175145137) (lf 1044916486940033038) (lf 16175145137) (lf 16175145137))) (node (node (lf 2214731791) (lf 1080966174076698682) (lf 7969876249829001691198) (lf 2214731791)) (node (lf 3959857203) (lf 12080414772) (lf 3959857203) (lf 3959857203)) (node (lf 9076798002144061571222) (lf 1022405085873045518) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1024123) (lf 8117423154432903200782) (lf 1024123) (lf 1024123))) (node (node (lf 12416393367) (lf 117656804851798) (lf 12416393367) (lf 12416393367)) (node (lf 94905178124558541550665770) (lf 9298113878533520130106) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1135030266232520916) (lf 1130524463487221792) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3211543) (lf 7010456384819777716246) (lf 3211543) (lf 3211543))) (node (node (lf 11476983971) (lf 837764096744439852) (lf 11476983971) (lf 11476983971)) (node (lf 116561655931012) (lf 983140) (lf 116561655931012) (lf 116561655931012)) (node (lf 909421) (lf 1022438074980466758) (lf 909421) (lf 909421)) (node (lf 3375445) (lf 6125057710773940551712) (lf 3375445) (lf 3375445)))) (node (node (node (lf 79791760605869320014184452) (lf 810742494416699399) (lf 855775192826740774) (lf 79791760605869320014184452)) (node (lf 1062946280693858444) (lf 1135002771931119662) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 51133264076869) (lf 1080983764853358682) (lf 51133264076869) (lf 51133264076869)) (node (lf 2056437) (lf 6493947546356924235790) (lf 2056437) (lf 2056437))) (node (node (lf 14027071633) (lf 14630821978) (lf 1044956072580448318) (lf 14027071633)) (node (lf 33538930286629) (lf 9298113875234985246772) (lf 33538930286629) (lf 33538930286629)) (node (lf 103972048137830297584074776) (lf 1022407285298987028) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1139548161054703836) (lf 1044956069359222798) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 14698111115) (lf 1135030260460388448) (lf 14698111115) (lf 14698111115)) (node (lf 1423205656064114732) (lf 1144016568390025274) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 1585320401323098192) (lf 1022431475763118118) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3309863) (lf 747680005542428694) (lf 3309863) (lf 3309863))) (node (node (lf 56628003282983) (lf 1135001672419491884) (lf 56628003282983) (lf 56628003282983)) (node (lf 1646665) (lf 116556286296142) (lf 1646665) (lf 1646665)) (node (lf 1958115) (lf 124809469722716) (lf 1958115) (lf 1958115)) (node (lf 3539291) (lf 7969786161343779700768) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 286739) (lf 3391851) (lf 7674728328156437577760) (lf 286739)) (node (lf 11879653543) (lf 9298167914032467279916) (lf 11879653543) (lf 11879653543)) (node (lf 6107553867) (lf 1144046255204073550) (lf 6107553867) (lf 6107553867)) (node (lf 1957999) (lf 8117288045344570212364) (lf 1957999) (lf 1957999))) (node (node (lf 9597722763) (lf 1135002771930857479) (lf 8117504237917893689392) (lf 9597722763)) (node (lf 7010555477762724118670) (lf 1008901980754280494) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 134705007206549) (lf 1144052852273938532) (lf 134705007206549) (lf 134705007206549)) (node (lf 8389566565) (lf 999889286759481358) (lf 8389566565) (lf 8389566565))) (node (node (lf 10182981044251920580612) (lf 117656804573262) (lf 1044956074325278808) (lf 10182981044251920580612)) (node (lf 12819308695) (lf 9371981916323250487348) (lf 12819308695) (lf 12819308695)) (node (lf 122610379350227) (lf 1022435872735952918) (lf 122610379350227) (lf 122610379350227)) (node (lf 1974497) (lf 7010510426915794632724) (lf 1974497) (lf 1974497))) (node (node (lf 2214813719) (lf 6862972516317008347180) (lf 2214813719) (lf 2214813719)) (node (lf 1564857) (lf 126458065109076) (lf 1564857) (lf 1564857)) (node (lf 8302034753247350751392) (lf 124809469427768) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3473723) (lf 999903580947726358) (lf 3473723) (lf 3473723)))) (node (node (node (lf 7158066364012550996100) (lf 3408249) (lf 1044953871543894048) (lf 7158066364012550996100)) (node (lf 11745468587) (lf 9297969756748374245422) (lf 11745468587) (lf 11745468587)) (node (lf 62127843434513) (lf 9371954912317672259668) (lf 62127843434513) (lf 62127843434513)) (node (lf 17114718383) (lf 1044949472155140108) (lf 17114718383) (lf 17114718383))) (node (node (lf 11610988683) (lf 1080962875541815348) (lf 936853181466918972) (lf 11610988683)) (node (lf 97318524526737) (lf 7822257255745224917044) (lf 97318524526737) (lf 97318524526737)) (node (lf 122610110881991) (lf 1022421578413490188) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986798679) (lf 7674674275065304383502) (lf 7986798679) (lf 7986798679))) (node (node (lf 1677910037) (lf 1035944471454072916) (lf 1677910037) (lf 1677910037)) (node (lf 66524279119913) (lf 138550948364346) (lf 66524279119913) (lf 66524279119913)) (node (lf 68725718605909) (lf 1022407286104293408) (lf 68725718605909) (lf 68725718605909)) (node (lf 3195149) (lf 7969849205141493235732) (lf 3195149) (lf 3195149))) (node (node (lf 6509830161) (lf 8486313016404165951532) (lf 6509830161) (lf 6509830161)) (node (lf 13624729795) (lf 131956025983066) (lf 13624729795) (lf 13624729795)) (node (lf 9076870068535266394310) (lf 124809469476926) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3293511) (lf 7969714100451206758426) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1368199) (lf 3408255) (lf 990882084149493796) (lf 1368199)) (node (lf 90673421238059478307651620) (lf 126455514972206) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6107586579) (lf 1135024762163855446) (lf 6107586579) (lf 6107586579)) (node (lf 974965) (lf 6124994650483552600078) (lf 974965) (lf 974965))) (node (node (lf 3288473613) (lf 1144016568994218042) (lf 7969885257028256448574) (lf 3288473613)) (node (lf 1482931) (lf 138550545711156) (lf 1482931) (lf 1482931)) (node (lf 1777753) (lf 1022424877082640398) (lf 1777753) (lf 1777753)) (node (lf 2072827) (lf 999906878945787918) (lf 2072827) (lf 2072827))) (node (node (lf 14563877013) (lf 1144031962157006934) (lf 14563877013) (lf 14563877013)) (node (lf 94905178124557991190806554) (lf 8855419042361449857082) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 140202699612375) (lf 1022413883442593828) (lf 140202699612375) (lf 140202699612375)) (node (lf 3178785) (lf 6493974572352735019030) (lf 3178785) (lf 3178785))) (node (node (lf 55528894308389) (lf 117659287601196) (lf 55528894308389) (lf 55528894308389)) (node (lf 47834057990211) (lf 15436021862) (lf 47834057990211) (lf 47834057990211)) (node (lf 909411) (lf 972891875365814352) (lf 909411) (lf 909411)) (node (lf 3359063) (lf 999889287967440928) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1646727) (lf 954857687928700972) (lf 999913477626265638) (lf 1646727)) (node (lf 26941189316623) (lf 8855392014166615818286) (lf 26941189316623) (lf 26941189316623)) (node (lf 102762974726248130400632900) (lf 9298239996915272777818) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056439) (lf 999883789201260558) (lf 2056439) (lf 2056439))) (node (node (lf 1543675923) (lf 15033491552) (lf 999913479639531588) (lf 1543675923)) (node (lf 93091568025196665124454420) (lf 8265123228703135580212) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311441764505) (lf 1022421578950361108) (lf 119311441764505) (lf 119311441764505)) (node (lf 1720444884832141374) (lf 7010438369321756573716) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 10805797013) (lf 8926462052) (lf 10805797013) (lf 10805797013)) (node (lf 69823216705583) (lf 1144016568390189114) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101321437) (lf 1022418282294476848) (lf 15101321437) (lf 15101321437)) (node (lf 3457327) (lf 7010555464011580047382) (lf 3457327) (lf 3457327))) (node (node (lf 11342766243) (lf 8855392013067104190508) (lf 11342766243) (lf 11342766243)) (node (lf 5436416069) (lf 1135024762163740750) (lf 5436416069) (lf 5436416069)) (node (lf 1859787) (lf 16846225630) (lf 1859787) (lf 1859787)) (node (lf 3408225) (lf 7674674284960909033504) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204357) (lf 3375473) (lf 1044942876427452448) (lf 1204357)) (node (lf 12416524453) (lf 9298194935630231552044) (lf 12416524453) (lf 12416524453)) (node (lf 14698504387) (lf 8265105231896812109908) (lf 14698504387) (lf 14698504387)) (node (lf 7584210991) (lf 7231862344203410636812) (lf 7584210991) (lf 7584210991))) (node (node (lf 10403045515) (lf 12080685108) (lf 999920075367219248) (lf 10403045515)) (node (lf 8781505959783715618958) (lf 1080959575597547566) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 9003002018649834406036) (lf 1135039055815180400) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7852564533) (lf 7674593210272011567118) (lf 7852564533) (lf 7852564533))) (node (node (lf 14295408787) (lf 9060515918) (lf 14295408787) (lf 14295408787)) (node (lf 12819259543) (lf 1135006070466347060) (lf 12819259543) (lf 12819259543)) (node (lf 121510733373595) (lf 127558583762966) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260675) (lf 7674638249566820237332) (lf 3260675) (lf 3260675))) (node (node (lf 4228128791) (lf 8855220876281263800364) (lf 4228128791) (lf 4228128791)) (node (lf 12416589985) (lf 139652204838996) (lf 12416589985) (lf 12416589985)) (node (lf 1859779) (lf 124807723647036) (lf 1859779) (lf 1859779)) (node (lf 3309885) (lf 8117459187627968741398) (lf 3309885) (lf 3309885)))) (node (node (node (lf 565253) (lf 3506553) (lf 7010510435711887654948) (lf 565253)) (node (lf 11745452195) (lf 7822257252446690033710) (lf 11745452195) (lf 11745452195)) (node (lf 12396716465226540187664) (lf 9298194957620464107604) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1657386792662171696) (lf 5903624714399380570126) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 3154255887) (lf 1135006071204577332) (lf 972891874627551292) (lf 3154255887)) (node (lf 16174686383) (lf 8855274923874838855732) (lf 16174686383) (lf 16174686383)) (node (lf 119311441649815) (lf 1022435872064864268) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781975) (lf 855761998687207438) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214797333) (lf 1135023662652096517) (lf 2214797333) (lf 2214797333)) (node (lf 12416622745) (lf 102261292908602) (lf 12416622745) (lf 12416622745)) (node (lf 15101305051) (lf 124805307662368) (lf 15101305051) (lf 15101305051)) (node (lf 3326221) (lf 999907978860085268) (lf 3326221) (lf 3326221))) (node (node (lf 1843361) (lf 9371756731943835041836) (lf 1843361) (lf 1843361)) (node (lf 55531042021443) (lf 15033204832) (lf 55531042021443) (lf 55531042021443)) (node (lf 132506789404873) (lf 1022431477776384068) (lf 132506789404873) (lf 132506789404873)) (node (lf 3440975) (lf 999895884634652698) (lf 3440975) (lf 3440975)))) (node (node (node (lf 204807) (lf 3539327) (lf 1044939578160955428) (lf 204807)) (node (lf 97318390243469) (lf 139649654702126) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916691) (lf 1144031961552978006) (lf 14295916691) (lf 14295916691)) (node (lf 974947) (lf 7010438366023221690382) (lf 974947) (lf 974947))) (node (node (lf 5436219409) (lf 1105998) (lf 7969930293024530235454) (lf 5436219409)) (node (lf 1532083) (lf 1035926877187457076) (lf 1532083) (lf 1532083)) (node (lf 66526426882121) (lf 1022438071222370318) (lf 66526426882121) (lf 66526426882121)) (node (lf 2072701) (lf 999907978457432078) (lf 2072701) (lf 2072701))) (node (node (lf 7969822190145161576596) (lf 119855828107354) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1126004372998013082) (lf 8486511182484352008250) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 139653010940122) (lf 1022424878559035428) (lf 139653010940122) (lf 139653010940122)) (node (lf 3178789) (lf 7674566193072293806102) (lf 3178789) (lf 3178789))) (node (node (lf 99517413499043) (lf 131952938975276) (lf 99517413499043) (lf 99517413499043)) (node (lf 98531217821732469624815622) (lf 138554572243056) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 811051) (lf 124809469624400) (lf 811051) (lf 811051)) (node (lf 3211609) (lf 7010510433512864399392) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1646725) (lf 1035922481221517356) (lf 7674674293757002055728) (lf 1646725)) (node (lf 91277957880799342247591950) (lf 8043744282121173909550) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 121510599237843) (lf 1135030259721994336) (lf 121510599237843) (lf 121510599237843)) (node (lf 2056419) (lf 6789122473134578204686) (lf 2056419) (lf 2056419))) (node (node (lf 10134659219) (lf 15436144742) (lf 1044949476047454278) (lf 10134659219)) (node (lf 101716973625493) (lf 9371927873127721943092) (lf 101716973625493) (lf 101716973625493)) (node (lf 8265118743802991411352) (lf 1022435872601735188) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 17114783935) (lf 1044919785877618708) (lf 17114783935) (lf 17114783935))) (node (node (lf 14832328853) (lf 1135033558995271782) (lf 14832328853) (lf 14832328853)) (node (lf 1564859) (lf 14630469710) (lf 1564859) (lf 1564859)) (node (lf 123710025179297) (lf 1022431476434206768) (lf 123710025179297) (lf 123710025179297)) (node (lf 3260721) (lf 7674674279463350894614) (lf 3260721) (lf 3260721))) (node (node (lf 127005338427555) (lf 8265105209906579554348) (lf 127005338427555) (lf 127005338427555)) (node (lf 14027399367) (lf 1135026961187029070) (lf 14027399367) (lf 14027399367)) (node (lf 1663147) (lf 639588116927201292) (lf 1663147) (lf 1663147)) (node (lf 3514795) (lf 855771894291857440) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 90119) (lf 3539301) (lf 127554086731808) (lf 90119)) (node (lf 2751782949) (lf 981879283478380588) (lf 2751782949) (lf 2751782949)) (node (lf 15638012101) (lf 1144037459110920270) (lf 15638012101) (lf 15638012101)) (node (lf 7584194605) (lf 675616913946230796) (lf 7584194605) (lf 7584194605))) (node (node (lf 1646745) (lf 94566053412871) (lf 127555160473648) (lf 1646745)) (node (lf 105015240155303) (lf 8265123225404600696878) (lf 105015240155303) (lf 105015240155303)) (node (lf 134705007239381) (lf 1144037459111116896) (lf 134705007239381) (lf 134705007239381)) (node (lf 1728691) (lf 8117288046444081840142) (lf 1728691) (lf 1728691))) (node (node (lf 12013723795) (lf 16912449541) (lf 8117540284307098763344) (lf 12013723795)) (node (lf 1098979476296319124) (lf 9371954894725486215220) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1794139) (lf 1022401787874983958) (lf 1794139) (lf 1794139)) (node (lf 17114833121) (lf 1044923084412551188) (lf 17114833121) (lf 17114833121))) (node (node (lf 14832279693) (lf 138547525812344) (lf 14832279693) (lf 14832279693)) (node (lf 17114325167) (lf 983118) (lf 17114325167) (lf 17114325167)) (node (lf 15101305049) (lf 127558583975984) (lf 15101305049) (lf 15101305049)) (node (lf 3211577) (lf 936831191234347030) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1597575) (lf 3506545) (lf 1044943975939096608) (lf 1597575)) (node (lf 8560118009301034123428) (lf 9372080991117006307372) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12322920481182758551622) (lf 8265123246295321624660) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8523735087) (lf 7674638245168773726220) (lf 8523735087) (lf 8523735087))) (node (node (lf 7453250302387237781643) (lf 954862086109429812) (lf 127555697344568) (lf 7453250302387237781643)) (node (lf 62125695688721) (lf 9298239972726016966702) (lf 62125695688721) (lf 62125695688721)) (node (lf 48934106488855) (lf 1022401787203895308) (lf 48934106488855) (lf 48934106488855)) (node (lf 138554908508340) (lf 792711603769704462) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 1237015) (lf 138547525812302) (lf 1237015) (lf 1237015)) (node (lf 855785096216887446) (lf 117660227125306) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 9224371956933029675162) (lf 1022431474957811738) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3383707) (lf 855765297222090772) (lf 3383707) (lf 3383707))) (node (node (lf 4228046863) (lf 98967589650476) (lf 4228046863) (lf 4228046863)) (node (lf 4765294659) (lf 131955757547606) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076771388835266596) (lf 15235530812) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227973) (lf 999917874599100438) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1105927) (lf 3416479) (lf 1044931881579446308) (lf 1105927)) (node (lf 6862972516324592599178) (lf 9297996778346138517550) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1080987069898621072) (lf 1144030862041350228) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 16175177937) (lf 7674512145478718750734) (lf 16175177937) (lf 16175177937))) (node (node (lf 95667109314694) (lf 102263641718842) (lf 122060286918716) (lf 95667109314694)) (node (lf 16174686353) (lf 117659824472116) (lf 16174686353) (lf 16174686353)) (node (lf 135804653068439) (lf 1022398488803180558) (lf 135804653068439) (lf 135804653068439)) (node (lf 1693419988264583224) (lf 7231979438893234110478) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 5973155865) (lf 1008923973335646294) (lf 5973155865) (lf 5973155865)) (node (lf 34638710399003) (lf 954865382295502906) (lf 34638710399003) (lf 34638710399003)) (node (lf 15101305045) (lf 1022435873407041568) (lf 15101305045) (lf 15101305045)) (node (lf 3293461) (lf 5903651740395191353366) (lf 3293461) (lf 3293461))) (node (node (lf 11208532131) (lf 8043618180232095678508) (lf 11208532131) (lf 11208532131)) (node (lf 109964384813188) (lf 139653010145376) (lf 109964384813188) (lf 109964384813188)) (node (lf 128108541313192) (lf 127558584139844) (lf 128108541313192) (lf 128108541313192)) (node (lf 3244369) (lf 7969849208440028119066) (lf 3244369) (lf 3244369)))) (node (node (node (lf 335897) (lf 138547525812229) (lf 999895885439959078) (lf 335897)) (node (lf 8707655931444491223180) (lf 1035923578652573742) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698569875) (lf 1008926171352268890) (lf 14698569875) (lf 14698569875)) (node (lf 679987) (lf 999881590177972238) (lf 679987) (lf 679987))) (node (node (lf 10805715085) (lf 14362386518) (lf 999917877283455038) (lf 10805715085)) (node (lf 1482805) (lf 954862083760619572) (lf 1482805) (lf 1482805)) (node (lf 66526963769417) (lf 1022399588717477908) (lf 66526963769417) (lf 66526963769417)) (node (lf 14020088513050675216444) (lf 8117540248023215046670) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 12550627475) (lf 123154228609120) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860077) (lf 1080966172667314234) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332555800609) (lf 127558583877668) (lf 53332555800609) (lf 53332555800609)) (node (lf 3162407) (lf 738672806287671318) (lf 3162407) (lf 3162407))) (node (node (lf 810742502000967812) (lf 981879282807193644) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1035937878814244998) (lf 963886874261880910) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2056429) (lf 124809469689944) (lf 2056429) (lf 2056429)) (node (lf 3440987) (lf 792721499374354464) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 155659) (lf 3457383) (lf 999903581618815008) (lf 155659)) (node (lf 3825541157) (lf 1008900881242652716) (lf 3825541157) (lf 3825541157)) (node (lf 8560262142083443769540) (lf 1080990361923141710) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16175177901) (lf 7231844329804901122060) (lf 16175177901) (lf 16175177901))) (node (node (lf 1006739467) (lf 11678048302) (lf 999903582692556848) (lf 1006739467)) (node (lf 96218744414351) (lf 981880384332185646) (lf 96218744414351) (lf 96218744414351)) (node (lf 134704738771093) (lf 1144040757645852772) (lf 134704738771093) (lf 134704738771093)) (node (lf 8121131109) (lf 738668408241160206) (lf 8121131109) (lf 8121131109))) (node (node (lf 7748434236364146507923) (lf 17046741118) (lf 1044956073788407888) (lf 7748434236364146507923)) (node (lf 12416606375) (lf 1135006070466183220) (lf 12416606375) (lf 12416606375)) (node (lf 12765696388745191309338) (lf 1022424877619511318) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 2089185) (lf 8117306064141126238228) (lf 2089185) (lf 2089185))) (node (node (lf 120957017735308) (lf 1144052852273938439) (lf 120957017735308) (lf 120957017735308)) (node (lf 17114325167) (lf 119860995244116) (lf 17114325167) (lf 17114325167)) (node (lf 123709622460577) (lf 1022431476971077688) (lf 123709622460577) (lf 123709622460577)) (node (lf 3359035) (lf 7674701301061115166742) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335443) (lf 3424627) (lf 1044949473497317408) (lf 1335443)) (node (lf 3959808043) (lf 8264952088618760306734) (lf 3959808043) (lf 3959808043)) (node (lf 1712209) (lf 1008922871475208276) (lf 1712209) (lf 1712209)) (node (lf 16175194287) (lf 936825693676208140) (lf 16175194287) (lf 16175194287))) (node (node (lf 1206988890263601156) (lf 98962757812231) (lf 1044949475107930168) (lf 1206988890263601156)) (node (lf 11216124826914795094032) (lf 9372080992216517935150) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12618104419007622332438) (lf 1022413881831981068) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8121147479) (lf 8117360104038119899150) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429659287) (lf 1008922873689800788) (lf 14429659287) (lf 14429659287)) (node (lf 1107989974287171734) (lf 126456320278586) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1810525) (lf 124809469181978) (lf 1810525) (lf 1810525)) (node (lf 3260681) (lf 127553281425428) (lf 3260681) (lf 3260681))) (node (node (lf 1288063580033433614) (lf 8043591158634331406380) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 13356277955) (lf 123159932829786) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563297027211302) (lf 1022431477373730878) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3211591) (lf 6493974574551758274586) (lf 3211591) (lf 3211591)))) (node (node (node (lf 581639) (lf 3539325) (lf 1044936279626022948) (lf 581639)) (node (lf 26941055082509) (lf 119858445107246) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107603027) (lf 8855446079352376918102) (lf 6107603027) (lf 6107603027)) (node (lf 132506789224625) (lf 5682272792713718054926) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3288473615) (lf 102263507845178) (lf 8117450202418946539582) (lf 3288473615)) (node (lf 3959840803) (lf 126455917625396) (lf 3959840803) (lf 3959840803)) (node (lf 9076770979996205891734) (lf 1022407284896333838) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1040507) (lf 999903580410855438) (lf 1040507) (lf 1040507))) (node (node (lf 14563877015) (lf 1135024762163740677) (lf 14563877015) (lf 14563877015)) (node (lf 94905178124558541550665754) (lf 8265105217603160948794) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123710025195735) (lf 124809469231136) (lf 123710025195735) (lf 123710025195735)) (node (lf 3227927) (lf 7674539171474529533974) (lf 3227927) (lf 3227927))) (node (node (lf 12013887651) (lf 9371783753541599313964) (lf 12013887651) (lf 12013887651)) (node (lf 1630279) (lf 16912449636) (lf 1630279) (lf 1630279)) (node (lf 893027) (lf 124809469542470) (lf 893027) (lf 893027)) (node (lf 3391829) (lf 6493992592248802672672) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1187975) (lf 837764097616855084) (lf 8117423167627042734118) (lf 1187975)) (node (lf 1433647) (lf 1144009971320078382) (lf 1433647) (lf 1433647)) (node (lf 51133264076821) (lf 1144034160576069722) (lf 51133264076821) (lf 51133264076821)) (node (lf 2007267) (lf 6789095451536813932558) (lf 2007267) (lf 2007267))) (node (node (lf 14027202705) (lf 14630838362) (lf 127558248546366) (lf 14027202705)) (node (lf 33538930286613) (lf 9371900851529957670964) (lf 33538930286613) (lf 33538930286613)) (node (lf 103972048137830297449857048) (lf 1022413882368851988) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2089087) (lf 127558248153102) (lf 2089087) (lf 2089087))) (node (node (lf 14698373275) (lf 126452763508836) (lf 14698373275) (lf 14698373275)) (node (lf 1423205656064065580) (lf 9298239979323086733370) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 1585320401323098144) (lf 1022438072832983078) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3522861) (lf 7305658333195195957270) (lf 3522861) (lf 3522861))) (node (node (lf 10846892702916925472774) (lf 7896161321232462676012) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 4899528773) (lf 1135023662652096590) (lf 4899528773) (lf 4899528773)) (node (lf 2056431) (lf 138003609256028) (lf 2056431) (lf 2056431)) (node (lf 3244381) (lf 8117360113933724549152) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 548883) (lf 3457387) (lf 7969876233336327274528) (lf 548883)) (node (lf 12416524455) (lf 9371954890327439704108) (lf 12416524455) (lf 12416524455)) (node (lf 5302214667) (lf 138546787582030) (lf 5302214667) (lf 5302214667)) (node (lf 7584211047) (lf 999887087601975308) (lf 7584211047) (lf 7584211047))) (node (node (lf 10403029131) (lf 1144009971924451374) (lf 999913478297354288) (lf 10403029131)) (node (lf 8781505959783715651750) (lf 8486511175887282241582) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 134704470204565) (lf 9298240003512342544486) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389566549) (lf 1044925283033186318) (lf 8389566549) (lf 8389566549))) (node (node (lf 83418980840614172431630340) (lf 119855827861582) (lf 127558248759384) (lf 83418980840614172431630340)) (node (lf 12416508055) (lf 1080962874669400116) (lf 12416508055) (lf 12416508055)) (node (lf 122610379350219) (lf 1022438071759241238) (lf 122610379350219) (lf 122610379350219)) (node (lf 139654890127584) (lf 6789194534027151147028) (lf 139654890127584) (lf 139654890127584))) (node (node (lf 2214813711) (lf 95669054717996) (lf 2214813711) (lf 2214813711)) (node (lf 12819243169) (lf 131955623329876) (lf 12819243169) (lf 12819243169)) (node (lf 827491) (lf 138003608961080) (lf 827491) (lf 827491)) (node (lf 3506491) (lf 1044939577221431318) (lf 3506491) (lf 3506491)))) (node (node (node (lf 106501) (lf 3424633) (lf 999920074293477408) (lf 106501)) (node (lf 11611234467) (lf 9371756733043346669614) (lf 11611234467) (lf 11611234467)) (node (lf 62128917192777) (lf 1080980466318475348) (lf 62128917192777) (lf 62128917192777)) (node (lf 1974385) (lf 999917873928011788) (lf 1974385) (lf 1974385))) (node (node (lf 11611021453) (lf 98964972961844) (lf 972881979022753852) (lf 11611021453)) (node (lf 132503030849709) (lf 8043618184630142189620) (lf 132503030849709) (lf 132503030849709)) (node (lf 135804653084887) (lf 1022424876948422668) (lf 135804653084887) (lf 135804653084887)) (node (lf 17114783975) (lf 7969822180245194080270) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214797335) (lf 1080980467727859796) (lf 2214797335) (lf 2214797335)) (node (lf 66524279119897) (lf 139650460008506) (lf 66524279119897) (lf 66524279119897)) (node (lf 68725987057749) (lf 1022408385615937568) (lf 68725987057749) (lf 68725987057749)) (node (lf 3244301) (lf 8117423157731438084116) (lf 3244301) (lf 3244301))) (node (node (lf 1297089471455625232) (lf 8855247897879028072492) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14161600707) (lf 14630715482) (lf 14161600707) (lf 14161600707)) (node (lf 9076870068535266394278) (lf 138003609010238) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3162443) (lf 999887088541499418) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1630343) (lf 3441023) (lf 122056797028388) (lf 1630343)) (node (lf 90673421238057828838834188) (lf 131953073193006) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14430150867) (lf 1144031961552814166) (lf 14430150867) (lf 14430150867)) (node (lf 958563) (lf 6493929531958414721038) (lf 958563) (lf 958563))) (node (node (lf 5435957261) (lf 638981) (lf 8117459209618201296958) (lf 5435957261)) (node (lf 12550840499) (lf 139650057355316) (lf 12550840499) (lf 12550840499)) (node (lf 53332287348821) (lf 1022425976594284558) (lf 53332287348821) (lf 53332287348821)) (node (lf 2089211) (lf 1044942875219492878) (lf 2089211) (lf 2089211))) (node (node (lf 12416458905) (lf 1008926172358901850) (lf 12416458905) (lf 12416458905)) (node (lf 102816351084699) (lf 981886981401952314) (lf 102816351084699) (lf 102816351084699)) (node (lf 1144037465621479638) (lf 1022418281489170468) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3211553) (lf 6789122477532624715798) (lf 3211553) (lf 3211553))) (node (node (lf 55528894341157) (lf 119858310889516) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630151012419) (lf 138553901154406) (lf 56630151012419) (lf 56630151012419)) (node (lf 909387) (lf 1022435876628267088) (lf 909387) (lf 909387)) (node (lf 3408215) (lf 1044925284241145888) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1187973) (lf 981879285692973100) (lf 1044949473899970598) (lf 1187973)) (node (lf 34637904994319) (lf 954858786567913518) (lf 34637904994319) (lf 34637904994319)) (node (lf 102762974726248130400632852) (lf 9372026973210245202010) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023651) (lf 6051252710184853962766) (lf 2023651) (lf 2023651))) (node (node (lf 1812111379) (lf 1089636) (lf 1044949475913236548) (lf 1812111379)) (node (lf 101716973740197) (lf 981883681524891700) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709622493385) (lf 1022424877485293588) (lf 123709622493385) (lf 123709622493385)) (node (lf 1720444884832075838) (lf 7674521155976508391444) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 10805797005) (lf 1135033558256893957) (lf 10805797005) (lf 10805797005)) (node (lf 8523341883) (lf 9372080998813587701818) (lf 8523341883) (lf 8523341883)) (node (lf 123710025212065) (lf 124806381404208) (lf 123710025212065) (lf 123710025212065)) (node (lf 3522863) (lf 7674638250666331865110) (lf 3522863) (lf 3522863))) (node (node (lf 11745435815) (lf 954857687056285740) (lf 11745435815) (lf 11745435815)) (node (lf 5973286981) (lf 1008926169741606990) (lf 5973286981) (lf 5973286981)) (node (lf 1859755) (lf 5903597691702104670220) (lf 1859755) (lf 1859755)) (node (lf 3440993) (lf 7969822190140798730272) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1597573) (lf 3408241) (lf 7674737335355692335136) (lf 1597573)) (node (lf 15637749925) (lf 9371981911925203976236) (lf 15637749925) (lf 15637749925)) (node (lf 14698504331) (lf 8855401042256591503444) (lf 14698504331) (lf 14698504331)) (node (lf 8523735143) (lf 7674584201973245181964) (lf 8523735143) (lf 8523735143))) (node (node (lf 11476787339) (lf 12080021511) (lf 855785088431390776) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 1135002771931299886) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9002984002601856041108) (lf 1144052852273938552) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7852433461) (lf 7969741115451901263886) (lf 7852433461) (lf 7852433461))) (node (node (lf 12147957909) (lf 126452763508814) (lf 12147957909) (lf 12147957909)) (node (lf 12013854871) (lf 1144013269855305780) (lf 12013854871) (lf 12013854871)) (node (lf 122610245066907) (lf 1022405086678351898) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293443) (lf 7010591491709087449108) (lf 3293443) (lf 3293443))) (node (node (lf 4228128783) (lf 783720901215895596) (lf 4228128783) (lf 4228128783)) (node (lf 1515697) (lf 119861129461846) (lf 1515697) (lf 1515697)) (node (lf 1859747) (lf 124808529051708) (lf 1859747) (lf 1859747)) (node (lf 3162431) (lf 999907978994302998) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1155205) (lf 3187075) (lf 6789194542823244169252) (lf 1155205)) (node (lf 12550791339) (lf 8264979110216524578862) (lf 12550791339) (lf 12550791339)) (node (lf 131956429430984) (lf 9371981933915436531796) (lf 131956429430984) (lf 131956429430984)) (node (lf 13577312605488510795824) (lf 6124985643284297842702) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5301985295) (lf 1144013270325116980) (lf 990906273405468732) (lf 5301985295)) (node (lf 11879686313) (lf 837768494790950964) (lf 11879686313) (lf 11879686313)) (node (lf 135804250415255) (lf 1022438071088152588) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023655) (lf 972855590743670798) (lf 2023655) (lf 2023655))) (node (node (lf 3825410069) (lf 1135023663256404052) (lf 3825410069) (lf 3825410069)) (node (lf 1515689) (lf 1080966172667134010) (lf 1515689) (lf 1515689)) (node (lf 139103053766869) (lf 1022421579755667488) (lf 139103053766869) (lf 139103053766869)) (node (lf 3178773) (lf 999913476418306068) (lf 3178773) (lf 3178773))) (node (node (lf 2617548835) (lf 102266124582956) (lf 2617548835) (lf 2617548835)) (node (lf 55531042054213) (lf 126458870415456) (lf 55531042054213) (lf 55531042054213)) (node (lf 132506789404841) (lf 1022435875822960708) (lf 132506789404841) (lf 132506789404841)) (node (lf 3457359) (lf 1044931880908357658) (lf 3457359) (lf 3457359)))) (node (node (node (lf 335879) (lf 1105925) (lf 1044949473765752868) (lf 335879)) (node (lf 130304007577765) (lf 954858784151945262) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698602707) (lf 9372081014206750490710) (lf 14698602707) (lf 14698602707)) (node (lf 974931) (lf 7305586271203111387150) (lf 974931) (lf 974931))) (node (node (lf 9731956877) (lf 14228168788) (lf 8117504245614475083838) (lf 9731956877)) (node (lf 1466531) (lf 1080962874132250676) (lf 1466531) (lf 1466531)) (node (lf 66526426882073) (lf 122055320952846) (lf 66526426882073) (lf 66526426882073)) (node (lf 68727329235005) (lf 7969930266636251168782) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1269787) (lf 1135026961187028997) (lf 1269787) (lf 1269787)) (node (lf 1126002723126591642) (lf 8855446063959214129210) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 139653010940118) (lf 1022431475628900388) (lf 139653010940118) (lf 139653010940118)) (node (lf 3195173) (lf 7969714098252183502870) (lf 3195173) (lf 3195173))) (node (node (lf 99517413531813) (lf 11543707692) (lf 99517413531813) (lf 99517413531813)) (node (lf 118210990497987) (lf 139654083887216) (lf 118210990497987) (lf 118210990497987)) (node (lf 614443) (lf 138003609157712) (lf 614443) (lf 614443)) (node (lf 3227993) (lf 7674593220167616217120) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1253521) (lf 1035922479140667399) (lf 1044936280431329328) (lf 1253521)) (node (lf 91277957943850287122169870) (lf 8265105211006091182126) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 119311307530437) (lf 1144037459110953056) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056403) (lf 720654009731645454) (lf 2056403) (lf 2056403))) (node (node (lf 10403094675) (lf 16107217008) (lf 999917877820325958) (lf 10403094675)) (node (lf 134702591025317) (lf 1008905279289163828) (lf 134702591025317) (lf 134702591025317)) (node (lf 1008925627905638552) (lf 1022438071625023508) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 17114718431) (lf 7231844334202947633172) (lf 17114718431) (lf 17114718431))) (node (node (lf 14832328845) (lf 1135039056419192944) (lf 14832328845) (lf 14832328845)) (node (lf 12819325103) (lf 15033172046) (lf 12819325103) (lf 12819325103)) (node (lf 15101321425) (lf 1022435874480783408) (lf 15101321425) (lf 15101321425)) (node (lf 3309873) (lf 7969822184643240591382) (lf 3309873) (lf 3309873))) (node (node (lf 15503515811) (lf 963864884968865836) (lf 15503515811) (lf 15503515811)) (node (lf 14564270279) (lf 123152013983822) (lf 14564270279) (lf 14564270279)) (node (lf 9224444023323630321834) (lf 7674485122781442850828) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3375461) (lf 936836688792485920) (lf 3375461) (lf 3375461)))))) (node (node (node (node (node (lf 155655) (lf 3359079) (lf 7674701306558673305632) (lf 155655)) (node (lf 3288670247) (lf 8855419034664868462636) (lf 3288670247) (lf 3288670247)) (node (lf 14564335817) (lf 126450683117646) (lf 14564335817) (lf 14564335817)) (node (lf 8389501029) (lf 999881590043754508) (lf 8389501029) (lf 8389501029))) (node (node (lf 1646761) (lf 1135001672419213319) (lf 7674701315354766327856) (lf 1646761)) (node (lf 97318524477583) (lf 981880382990008366) (lf 97318524477583) (lf 97318524477583)) (node (lf 121510599237781) (lf 9372081019704308629600) (lf 121510599237781) (lf 121510599237781)) (node (lf 9224480056518695862450) (lf 999887087736193038) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14161207443) (lf 16912523388) (lf 999917878491414608) (lf 14161207443)) (node (lf 9002839869819446395028) (lf 1035926877187637300) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 50033349713947) (lf 1022405086409916438) (lf 50033349713947) (lf 50033349713947)) (node (lf 2089213) (lf 6493992585651732906004) (lf 2089213) (lf 2089213))) (node (node (lf 87971266199692) (lf 139647037456504) (lf 87971266199692) (lf 87971266199692)) (node (lf 12819325103) (lf 16912449614) (lf 12819325103) (lf 12819325103)) (node (lf 15101305041) (lf 124806918275128) (lf 15101305041) (lf 15101305041)) (node (lf 3227961) (lf 972859988790181910) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1204363) (lf 3539313) (lf 7969930276531855818784) (lf 1204363)) (node (lf 1400875) (lf 6862999539014284247086) (lf 1400875) (lf 1400875)) (node (lf 12322920481182758551566) (lf 8855419056655101018196) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7449731119) (lf 999895883695128588) (lf 7449731119) (lf 7449731119))) (node (node (lf 1155085) (lf 963869285364187188) (lf 999903583229427768) (lf 1155085)) (node (lf 62125695672361) (lf 9372026949020989390894) (lf 62125695672361) (lf 62125695672361)) (node (lf 47834326425623) (lf 1022405085738827788) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023543) (lf 7010555459613533536270) (lf 2023543) (lf 2023543))) (node (node (lf 5838675991) (lf 139647037456462) (lf 5838675991) (lf 5838675991)) (node (lf 1107989974287270054) (lf 119859250413626) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 9224371956933029609626) (lf 1022435873004388378) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178761) (lf 936830091722719252) (lf 3178761) (lf 3178761))) (node (node (lf 1288063580436119574) (lf 810742496161595436) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 5033730115) (lf 14362280022) (lf 5033730115) (lf 5033730115)) (node (lf 1892455) (lf 16846143548) (lf 1892455) (lf 1892455)) (node (lf 3260741) (lf 1044953870872805398) (lf 3260741) (lf 3260741)))) (node (node (node (lf 122887) (lf 3441021) (lf 7010591500505180471332) (lf 122887)) (node (lf 1417261) (lf 11677581358) (lf 1417261) (lf 1417261)) (node (lf 1080987069898621072) (lf 8265123247394833252438) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 16175177905) (lf 7969660050658608447502) (lf 16175177905) (lf 16175177905))) (node (node (lf 1187857) (lf 954865384510095418) (lf 122060555386940) (lf 1187857)) (node (lf 8855234388183685070992) (lf 119858847760436) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 9076798002144061571270) (lf 1022399588314824718) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13872496543863466033208) (lf 7674701296663068655630) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10268893333) (lf 1080981567373705302) (lf 10268893333) (lf 10268893333)) (node (lf 33539064487979) (lf 8855392020763685584954) (lf 33539064487979) (lf 33539064487979)) (node (lf 16980386013) (lf 1130522264463933472) (lf 16980386013) (lf 16980386013)) (node (lf 3326229) (lf 6493947550754970746902) (lf 3326229) (lf 3326229))) (node (node (lf 11476967587) (lf 8264979109117012951084) (lf 11476967587) (lf 11476967587)) (node (lf 954873085387358340) (lf 15435874404) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1080992019110232232) (lf 1022431477910601798) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3260753) (lf 999903581216161818) (lf 3260753) (lf 3260753)))) (node (node (node (lf 598041) (lf 139647037456389) (lf 1044931881713664038) (lf 598041)) (node (lf 1062946280693907596) (lf 1080959575597367342) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1744981) (lf 9298167939321234718810) (lf 1744981) (lf 1744981)) (node (lf 111830139851395718072385586) (lf 1044917586451677198) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11879456909) (lf 14362001415) (lf 1044953873557159998) (lf 11879456909)) (node (lf 31339638579237) (lf 8855392017465150701620) (lf 31339638579237) (lf 31339638579237)) (node (lf 66526963769369) (lf 1022405086275698708) (lf 66526963769369) (lf 66526963769369)) (node (lf 14020088513050138345532) (lf 999917874062229518) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 14698111123) (lf 1035951068658057312) (lf 14698111123) (lf 14698111123)) (node (lf 68723570810925) (lf 102262635266106) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332555735073) (lf 1022424878693253158) (lf 53332555735073) (lf 53332555735073)) (node (lf 3211559) (lf 999889287296352278) (lf 3211559) (lf 3211559))) (node (node (lf 810742502202318980) (lf 1008900880974069804) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 8486466154191170060422) (lf 1008922871206674510) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941707) (lf 138003609223256) (lf 1941707) (lf 1941707)) (node (lf 3473755) (lf 7010555469509138186272) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 286731) (lf 3506535) (lf 1044939577892519968) (lf 286731)) (node (lf 3825606697) (lf 8486511174787770613804) (lf 3825606697) (lf 3825606697)) (node (lf 1663051) (lf 1135033558256894030) (lf 1663051) (lf 1663051)) (node (lf 16980484269) (lf 7674566187574735667212) (lf 16980484269) (lf 16980484269))) (node (node (lf 1812045835) (lf 95666571952174) (lf 1044939578966261808) (lf 1812045835)) (node (lf 105015105904783) (lf 9298140893534214635566) (lf 105015105904783) (lf 105015105904783)) (node (lf 134705007206597) (lf 131949449314404) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121131093) (lf 7010501416418004992014) (lf 8121131093) (lf 8121131093))) (node (node (lf 1220629) (lf 17046757502) (lf 127558248693840) (lf 1220629)) (node (lf 12416606359) (lf 1144013269855141940) (lf 12416606359) (lf 12416606359)) (node (lf 104576584816600607743361050) (lf 1022425977131155478) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2072817) (lf 1044925283435839508) (lf 2072817) (lf 2072817))) (node (node (lf 120956615032972) (lf 1144052852877934716) (lf 120956615032972) (lf 120956615032972)) (node (lf 12819308721) (lf 123159530176596) (lf 12819308721) (lf 12819308721)) (node (lf 15101272225) (lf 1022435875017654328) (lf 15101272225) (lf 15101272225)) (node (lf 3391803) (lf 7969849206241004863510) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597587) (lf 3252619) (lf 8117540257918819696672) (lf 1597587)) (node (lf 3959775267) (lf 8486313017503677579310) (lf 3959775267) (lf 3959775267)) (node (lf 53331750412361) (lf 8855446078252865290324) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114718439) (lf 122055186415628) (lf 17114718439) (lf 17114718439))) (node (node (lf 1206988890464952324) (lf 1035926879268028468) (lf 999917876880801848) (lf 1206988890464952324)) (node (lf 11216124826914660876304) (lf 102266661453876) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 122610110882003) (lf 1022418279878557708) (lf 122610110882003) (lf 122610110882003)) (node (lf 8523800679) (lf 999895883829346318) (lf 8523800679) (lf 8523800679))) (node (node (lf 14429642899) (lf 1008922871206674439) (lf 14429642899) (lf 14429642899)) (node (lf 1107989973884518550) (lf 131953878499386) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 53332555817045) (lf 138003608715290) (lf 53332555817045) (lf 53332555817045)) (node (lf 3293449) (lf 7231979442191768993812) (lf 3293449) (lf 3293449))) (node (node (lf 1318945) (lf 8264952087519248678956) (lf 1318945) (lf 1318945)) (node (lf 13624713411) (lf 14630551642) (lf 13624713411) (lf 13624713411)) (node (lf 128108608413863) (lf 972881979761164350) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227975) (lf 6789122479731647971354) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1171591) (lf 3359103) (lf 855774093315112996) (lf 1171591)) (node (lf 33538393350157) (lf 123156980039726) (lf 33538393350157) (lf 33538393350157)) (node (lf 6107619411) (lf 9298167937122211463254) (lf 6107619411) (lf 6107619411)) (node (lf 16174948529) (lf 5903633721598635327502) (lf 16174948529) (lf 16174948529))) (node (node (lf 5435957263) (lf 1135009369000722437) (lf 999906882167013438) (lf 5435957263)) (node (lf 3959840787) (lf 131953475846196) (lf 3959840787) (lf 3959840787)) (node (lf 9076798002144061472918) (lf 1022413881966198798) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1007707) (lf 1044939576684560398) (lf 1007707) (lf 1007707))) (node (node (lf 10805780629) (lf 1135024762163740679) (lf 10805780629) (lf 10805780629)) (node (lf 94905178124558541550600218) (lf 8265123232001670463546) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 140202833862875) (lf 138003608764448) (lf 140202833862875) (lf 140202833862875)) (node (lf 3408159) (lf 7969687076654419230742) (lf 3408159) (lf 3408159))) (node (node (lf 8338730055520019054755) (lf 11543363628) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630151028807) (lf 17046683748) (lf 56630151028807) (lf 56630151028807)) (node (lf 893003) (lf 138003609075782) (lf 893003) (lf 893003)) (node (lf 3424597) (lf 7674584212968361459744) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1253511) (lf 11543814188) (lf 999906880556400678) (lf 1253511)) (node (lf 26941189349415) (lf 8043735274921919152174) (lf 26941189349415) (lf 26941189349415)) (node (lf 48933972254741) (lf 1035947769116541018) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007251) (lf 7010456380421731205134) (lf 2007251) (lf 2007251))) (node (node (lf 7674638256168252850316) (lf 15033475168) (lf 999907982081310788) (lf 7674638256168252850316)) (node (lf 31339638464533) (lf 8265105214304626065460) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709622509781) (lf 1022418280415428628) (lf 123709622509781) (lf 123709622509781)) (node (lf 1720444884832141422) (lf 6789077440436839301140) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 120409073868939) (lf 126450683117575) (lf 120409073868939) (lf 120409073868939)) (node (lf 1564735) (lf 9372026955618059157562) (lf 1564735) (lf 1564735)) (node (lf 1585320401323032608) (lf 138003608813606) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3359023) (lf 999890386807996438) (lf 3359023) (lf 3359023))) (node (node (lf 10847144904496058220550) (lf 8043735273822407524396) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5436416071) (lf 1008923970718318670) (lf 5436416071) (lf 5436416071)) (node (lf 1958091) (lf 127558584336476) (lf 1958091) (lf 1958091)) (node (lf 3318163) (lf 999895885037305888) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539307) (lf 8117450185926272122912) (lf 77978150488493595035746308)) (node (lf 15637749927) (lf 1144008871808630828) (lf 15637749927) (lf 15637749927)) (node (lf 6107521091) (lf 1144052852273938510) (lf 6107521091) (lf 6107521091)) (node (lf 8523751535) (lf 1044923083875680268) (lf 8523751535) (lf 8523751535))) (node (node (lf 11476770955) (lf 837768495663366196) (lf 1044949474571059248) (lf 11476770955)) (node (lf 8781442908838841073806) (lf 8855446057362144362542) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 9003002018649834406084) (lf 1135033558257041510) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8389566517) (lf 747675607495917582) (lf 8389566517) (lf 8389566517))) (node (node (lf 10182981059645284720644) (lf 123154362794062) (lf 127558248792156) (lf 10182981059645284720644)) (node (lf 16577405079) (lf 9298239976024551850036) (lf 16577405079) (lf 16577405079)) (node (lf 122610379350171) (lf 124809469149206) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162371) (lf 792714902304587796) (lf 3162371) (lf 3162371))) (node (node (lf 4228128795) (lf 7822203208151649861676) (lf 4228128795) (lf 4228128795)) (node (lf 1564849) (lf 14228062292) (lf 1564849) (lf 1564849)) (node (lf 843875) (lf 127558584041528) (lf 843875) (lf 843875)) (node (lf 3522875) (lf 7674737329858134196246) (lf 3522875) (lf 3522875)))) (node (node (node (lf 172037) (lf 3449251) (lf 1044956070567182368) (lf 172037)) (node (lf 12550774955) (lf 102266258800686) (lf 12550774955) (lf 12550774955)) (node (lf 62128917192721) (lf 116556286427220) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129722499121) (lf 999920072951300108) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 774698310208405636) (lf 1135006071070359604) (lf 122058541875260) (lf 774698310208405636)) (node (lf 11879702697) (lf 8264979113515059462196) (lf 11879702697) (lf 11879702697)) (node (lf 122610110881943) (lf 1022425976460066828) (lf 122610110881943) (lf 122610110881943)) (node (lf 17114783959) (lf 999900281875922958) (lf 17114783959) (lf 17114783959))) (node (node (lf 3825410071) (lf 116557159006292) (lf 3825410071) (lf 3825410071)) (node (lf 1405154423310975000) (lf 954865381221711930) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1567320846489067604) (lf 1022413883174158368) (lf 1567320846489067604) (lf 1567320846489067604)) (node (lf 3260685) (lf 999903580813508628) (lf 3260685) (lf 3260685))) (node (node (lf 1319065) (lf 810742498980167724) (lf 1319065) (lf 1319065)) (node (lf 8338874188302428700867) (lf 138553095848026) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076843046387410583718) (lf 127558584090686) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3342667) (lf 1044925283838492698) (lf 3342667) (lf 3342667)))) (node (node (node (lf 57349) (lf 3473791) (lf 127554355167268) (lf 57349)) (node (lf 97318390292645) (lf 11677925422) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698586323) (lf 9298194958719975735382) (lf 14698586323) (lf 14698586323)) (node (lf 958547) (lf 6789077437138304417806) (lf 958547) (lf 958547))) (node (node (lf 3288604689) (lf 1089614) (lf 999907981678657598) (lf 3288604689)) (node (lf 12148170915) (lf 981883680853704756) (lf 12148170915) (lf 12148170915)) (node (lf 66526426882133) (lf 1022431474152505358) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056411) (lf 7674737325460087685134) (lf 2056411) (lf 2056411))) (node (node (lf 14563942553) (lf 1080983766262743130) (lf 14563942553) (lf 14563942553)) (node (lf 1126004372998078634) (lf 9298140900131284402234) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123160269373654) (lf 124805576097828) (lf 123160269373654) (lf 123160269373654)) (node (lf 3244321) (lf 720658407778156566) (lf 3244321) (lf 3244321))) (node (node (lf 88253503491431971867082756) (lf 123156845821996) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 56630687948871) (lf 139653412798566) (lf 56630687948871) (lf 56630687948871)) (node (lf 909355) (lf 1022438075651555408) (lf 909355) (lf 909355)) (node (lf 3424599) (lf 6494001599448057430048) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1253509) (lf 1008900880973791239) (lf 999917875672842278) (lf 1253509)) (node (lf 34637770711055) (lf 9298113871936450363438) (lf 34637770711055) (lf 34637770711055)) (node (lf 102762974726246480931749908) (lf 1135026961187274842) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023635) (lf 6125039686479826386958) (lf 2023635) (lf 2023635))) (node (node (lf 3422740499) (lf 1106020) (lf 1044953873959813188) (lf 3422740499)) (node (lf 101716973740181) (lf 8855419039062914973748) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709622493337) (lf 1022425976996937748) (lf 123709622493337) (lf 123709622493337)) (node (lf 14093884496544902529086) (lf 999881590580625428) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14832378011) (lf 1135033558861054054) (lf 14832378011) (lf 14832378011)) (node (lf 8523341871) (lf 14227767374) (lf 8523341871) (lf 8523341871)) (node (lf 123710025179345) (lf 1022424879364341808) (lf 123710025179345) (lf 123710025179345)) (node (lf 3211569) (lf 999895884366217238) (lf 3211569) (lf 3211569))) (node (node (lf 15503532199) (lf 9298113870836938735660) (lf 15503532199) (lf 15503532199)) (node (lf 5973352521) (lf 119853479051342) (lf 5973352521) (lf 5973352521)) (node (lf 2056395) (lf 6051171644292049518604) (lf 2056395) (lf 2056395)) (node (lf 3473761) (lf 999900283083882528) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1138823) (lf 3441009) (lf 7969885240535582031904) (lf 1138823)) (node (lf 12416589993) (lf 9298239971626505338924) (lf 12416589993) (lf 12416589993)) (node (lf 119860392116362) (lf 963886876543598676) (lf 119860392116362) (lf 119860392116362)) (node (lf 7449927759) (lf 999889286625263628) (lf 7449927759) (lf 7449927759))) (node (node (lf 13624270987) (lf 12080701492) (lf 936849882932019256) (lf 13624270987)) (node (lf 1450033) (lf 1144009971320258606) (lf 1450033) (lf 1450033)) (node (lf 9003002017000365523092) (lf 1022395190134030348) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980549845) (lf 8117315068041846112270) (lf 16980549845) (lf 16980549845))) (node (node (lf 14295441557) (lf 131950455947342) (lf 14295441557) (lf 14295441557)) (node (lf 12819161239) (lf 9372080995515052818484) (lf 12819161239) (lf 12819161239)) (node (lf 122610245001371) (lf 124804905009178) (lf 122610245001371) (lf 122610245001371)) (node (lf 3416479) (lf 7674674278363839266836) (lf 3416479) (lf 3416479))) (node (node (lf 1812127759) (lf 9297942734051098345516) (lf 1812127759) (lf 1812127759)) (node (lf 1515681) (lf 123159664394326) (lf 1515681) (lf 1515681)) (node (lf 59930162274341) (lf 118753900298300) (lf 59930162274341) (lf 59930162274341)) (node (lf 3350935) (lf 8117504223624242528278) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1220741) (lf 3219847) (lf 792723698397610020) (lf 1220741)) (node (lf 11745452171) (lf 837765194913890350) (lf 11745452171) (lf 11745452171)) (node (lf 123159329702032) (lf 9298239993616737894484) (lf 123159329702032) (lf 123159329702032)) (node (lf 16175194321) (lf 6493920524759159963662) (lf 16175194321) (lf 16175194321))) (node (node (lf 783705509597364358) (lf 1144013270459334708) (lf 122059749982268) (lf 783705509597364358)) (node (lf 11879686289) (lf 9371783757939645825076) (lf 11879686289) (lf 11879686289)) (node (lf 122609976631447) (lf 124809469067276) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023639) (lf 990869989521588238) (lf 2023639) (lf 2023639))) (node (node (lf 5972893717) (lf 1135023662652096519) (lf 5972893717) (lf 5972893717)) (node (lf 1515673) (lf 102262635085882) (lf 1515673) (lf 1515673)) (node (lf 14832853205) (lf 1022424878290599968) (lf 14832853205) (lf 14832853205)) (node (lf 3195157) (lf 1044949472692011028) (lf 3195157) (lf 3195157))) (node (node (lf 3422855203) (lf 837764093925867564) (lf 3422855203) (lf 3422855203)) (node (lf 11953868501719538221060) (lf 131956428636256) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 131957033582792) (lf 1022438074846249028) (lf 131957033582792) (lf 131957033582792)) (node (lf 3490127) (lf 7674674281662374150170) (lf 3490127) (lf 3490127)))) (node (node (node (lf 204817) (lf 9060335621) (lf 1044956070835617828) (lf 204817)) (node (lf 130303739076749) (lf 981880382318821422) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134467) (lf 1008926170010091610) (lf 14430134467) (lf 14430134467)) (node (lf 974899) (lf 7674521152677973508110) (lf 974899) (lf 974899))) (node (node (lf 10805715087) (lf 14227767303) (lf 999913479236878398) (lf 10805715087)) (node (lf 1466515) (lf 1135006070466002996) (lf 1466515) (lf 1466515)) (node (lf 66526963769429) (lf 124809469083662) (lf 66526963769429) (lf 66526963769429)) (node (lf 68726792364093) (lf 8117504219226196017166) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6107127827) (lf 1135026961187028999) (lf 6107127827) (lf 6107127827)) (node (lf 9224227823600260169882) (lf 9298167921729048674362) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139652943790294) (lf 1022435873675477028) (lf 139652943790294) (lf 139652943790294)) (node (lf 3227941) (lf 8117288050842128351254) (lf 3227941) (lf 3227941))) (node (node (lf 6641602578041397330052) (lf 138550008840236) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127008023060679) (lf 16912449656) (lf 127008023060679) (lf 127008023060679)) (node (lf 109412288176133264657432618) (lf 127558584238160) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3277145) (lf 7969741125347505913888) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1384593) (lf 1080958477495304236) (lf 855780690384879664) (lf 1384593)) (node (lf 91277957943849737030778894) (lf 8855401021365870575662) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 119311307530389) (lf 8855473106447699329120) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056371) (lf 7010483402019495477262) (lf 2056371) (lf 2056371))) (node (node (lf 12013707411) (lf 16107233392) (lf 1044953874094030918) (lf 12013707411)) (node (lf 134702591025301) (lf 8486511179185817124916) (lf 134702591025301) (lf 134702591025301)) (node (lf 977398781112287384) (lf 124809469132820) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 17114718399) (lf 7969714097152671875092) (lf 17114718399) (lf 17114718399))) (node (node (lf 10805747853) (lf 1135039056553410672) (lf 10805747853) (lf 10805747853)) (node (lf 17114325179) (lf 819278) (lf 17114325179) (lf 17114325179)) (node (lf 123710025113761) (lf 1022438073504071728) (lf 123710025113761) (lf 123710025113761)) (node (lf 3277107) (lf 999900282412793878) (lf 3277107) (lf 3277107))) (node (node (lf 15503581351) (lf 963864886311043116) (lf 15503581351) (lf 15503581351)) (node (lf 15638012103) (lf 1035951066443415630) (lf 15638012103) (lf 15638012103)) (node (lf 1941613) (lf 999877191997177868) (lf 1941613) (lf 1941613)) (node (lf 3391845) (lf 972865486348320800) (lf 3391845) (lf 3391845)))))))
set_option maxRecDepth 524288 in
private def p32612 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x456e8ad8666a4c31ff43b7c8510edd497e1028d70a497492c035525d80d6492c057525b846e09a2405c6290b691f863f088510fe215aa3ddc80b106e1eea92cc2db064d495e4118802a4ab18742d4472b905e1cac0355239900220dc423517382960222142c28504011d2641e87489057211441586668e5b1cb4035474da4721d323edc7db0e7f20fc39f47338e6645cc157525386c6271a928c9bb249f0d8c4e6524d80d602a4925d2370e511f763ee882f24931d5c0da52458a624912923c53111e549162998b8ea4872edc5e1852f173149063c38778a47f0144029832ea47b1a6c416c837105a199a91dc82f0fb948e64178756a46f20fc399523586ca0d8c434523381d60222396c72d022620643a1519b80d6466c3ef475f905e1d7a918c1e9065548be16282c3011148b61158365069d48ae15a92298c5a0a62913d1270d2a173c37052258da615248905223869e487c28844a1865e0c9c081814b0261126624c866f0941488690385290bfa11942318239046a00ca90fc7970f421faa8aad1550fc14876115822f03ad1f5e41b87d68f7f1fec3df521b81da022290cc7a10f2d485e1588294a42b0ac414c480d90462032427c57908791bc6427878d0d9a1bc432f834aa4271fcc2b65211a2ae2102907c63b053e0a52906c6d102c61432905c8450fe516b62cb85aca4131abc30e86eea40f17cc3408528a40b0f5c2d451c58ff247128a2c6d9047a4512901c0e10181472e261832ea23f04940d646f586ee189436687f90de90d76202808885c71b6488e835d223e0b8417191caa403466c035511d8db217ec1208243223947fe3ab8787905e1e1a3c5c7ef0f1547f622784aaa3f7185c8f751f98c2e1bba40ac8150bbd472636c868505c20b8c8e4852aa3ef11b487251f58d2a2ba238fc71f10851c9639288410dc50d6e36c823d06fa0d6a8f9c23d0bf947be36787f923de47128f8c6710d0a126a8f7c7e10dde1c9432988410dc147b642887e0a38b1b3c286850b0baa47128f5c6cd0de905be36c824302de0d728f4c6230de9479e1bd86d905b60d628f2c0bd1d991fe6365884f10a61c9438f88410fc64792390c7210ff14796286850b0b9e195c37051e38db20d6a8f0c69f0935477e26a84aaa3bb0cc48edc29f074513f6245818a89f313e404284fc899f116422d80328993133c33b84c8a3b31b34370877523af1b34357861d0de147562778592a3a716642ce820090231c9440885dea3a3177c420885110211fa639087e8a39f1b641ae514d8d9a473c37088410e4a1f84427914ca39f104c31186cd0ca6195c37784430a11473642287e2a39710748e4c41b0065110e22187e2a38f46d442a51c58cba1bba8e1c59b0b3a00ca8e0c6b10ddd45161be9144a37f18ec8dec843108a20728ddd123103546c630291b10c761dbc428881aa373185c8dbc6cd0de11dd68d3884e8e471c8c3ba435785b60d5a8dac837101546ce1168278a36308a41508278a34717c42f082629027204c2ef45ad87ae16b237bc6f7234609e28d7c5df0fce208c40a43578be217b41bd8356a35b0b0413151ab889612a2377c6cd0ddd46a63f091a790a221023b9c8230ee54696366822d06e609fc37b91a38ee6208c42b51a1818a030c013807d0261467e07d8122a33b01ac3c4919b90321cb28ccc2df0d0e041c1945197875a0f928cac043013202da185c041042207140f14301860219c4185519388ba149207fc10101fe1a1a8c8c2d506ad446635f8130a04f0b4c194501f8d7a446280ed01d203e0fbc813501d87e20fdc80e518f807e054404445b18b3216c42fe518d838a07828c5c365227146262cd83c4a307460c2fe86d702e1461e109821104c5461680d83f32059404680883ef07da404a808d01d07e64042812d02507da406a8c1c6d9046e17f28c0c159081645e28bfc011000211bc1df4fcb840e082c7e5517d9fc608147ea517b801e000412581d6a2f3014c10a8088a2ef083c19b51758a3e17f28b1d163055545ce41f8776a2e30fec222516f8c92111a8b6c7011e0545ae2cc86d50d6a1a1a8b4c17f0611459e1c9839d1fcd459620486490b8d458e3bb875d907e1d723d5c83d0f551e3e1a981ad0f1e21143a751618d961e343ca87250e4221043f4850b0a1a195c2e786e8a2bf0dc405e81a8a2bb1024044515b905a20dc3c8515988961354254515790a21e320f9c2dd067a07cc193515590a21fc2221c71f10a510f621e80810885446e88d852aa25f1b64897513b8b2a1a6c304913aa2a713542b551518d7e1a1a8a7c12103154536366862308261bbc32e8508a297058c1a95149a2461fc28a3c6970c160d9c371514585b60d5a89fc6cd228944e6366913f0e4a210489c878f0e3e214c8a2c6f30dea194c2e586e2a2730d3432c9138a287214c8a0c8450f1d44fe366878d109e0d3432f86f2a27b0b2c1a5513b83aa169289cc34f0ba21b8a89bc2db226b1b641ab5133880a171a898c6cd0fc21f8c392871f1082214c37085cb0ddd44be11b835aa25b058c116850b0cca0d4a895c6a90d9a08ac165836106ea0d2c3c7871f10a61bca894c5df10a6204e4228812a24f1b3c22685330a1144963678163069d448e428884ea2431a7c375511f8a521a141ae511d8a52446e2318465006544662cc863103fe16e22e0c6b90e0516fe2df80870b81) (ReplayFast.packedGroup 6 0x11d417486c6a5f71aa434592e8a5f31c7c37052f78c0e1a4c37052f5813a0312979c23723214bc61208243099d4bbe0ed8262a5c3113497052e5a5ca15b2976c3b1078d4bae1be92aaa5d344c428485cf0baa1b843ba86eea5c31a5429988452262142442992e0a5cf17fc37047a18f421f12972c7f30fe21c7c89186e10b961bba971d1230a124b862ea86eea5bf1fa428552dd846e05b48e752db88ae125a96cc7750dc54b5e0b682e28f9f1f3c42552d582da14a2969c2cb06c60d32968c3ad07c50d36371921106994b3e31786b507fa102c2d952cd8c5e1ad42dc85b3042e1722965c455092d4b2642586e0a58f040c88c52c5a39a1422961c3bf0f4601aa960c68d0b414afe41b86c3257b1f4c41852bb82ba0d6295cc33106054ade04d80bea56b1c7c41952b38446170a909c68d0d89434e11b91cea0672114909480f8826113c404880f239a1efc3e885110856067c2564f999f320694869477d8efa1ca27d3d0331f4e066c87352b181360312156c7290efa0ab2957c77f077d4ab68d486e8a55708f489a52a98a7e148a953c209105121168e6871f10894a9604d9202a547026c06052a188ae148a94fc2cb06a54a768aa856ca53746a4370529589be14bc2b55283832a15ba937c4b30a01454e29a9152a4cf08640f352658442170a92ec44d24ab104c284522d857e0af404452278f521f92911c68f09be1b0a910c7290efa0aba90ec54d08ba148a902c4d90d8546c61168352a34b038406151a18a6621128bfc2290f9145ee26b86c2a2cf00d492e514b8dae488289ec6d124451bde36686f68f1f1b443c7512d86e244b288dc04f2529214616f926e894348fc25048458d96489a41fc2a1236120f636b911a906f1acc90248358c4a4692417c6d1229520a62cb928290471b4489e48218b2e495240cc60d24c9205e3069266850b014c142481580724872403c6d12459200602891a08fff0fd48bf47fb841645ea3f7c39f22cd0d3e368834e8b4316542d04111806e04422d4c5970b51075e01c81d6878300ec1e043bf80760efa056c035015902a601a80a8815700d405540af806a02ba095c0490255045601b811483df012c0f741ed809607b208bc037022d07c602581f0822700dc08943db809a0f6a1ecc04d07b11bce36686f28b57165c2d547cd908a1f323ecc8450ffd199e42886668fa7214440347c790a21f4a00bc819002d1e9e40c87a68ec320643b0473790321cda3bdc8190ef51ec640c87c68f5f20643d84719905e1c623d2c82f0f491da641787688e8320bc3a047a1905e1eba3b6c7a10ed91f463fd87d88f9f1fec3e847518ff61d423e4c82310291ede41188208f6b20dc41a47a9906e1f3a3cfc837100110663cf84188f471e7c3d4479d8f3e1f223cdc7ef0f351df63f7877c8ed71fbc3b547638fde1d8a3bfc83f0f451cbe41e872e8e2f20f438b4765907a1e72398c83d0ec9199e41486668bbf205c2ef44198f6e1062397c7b508310b463bf82d080d71cc403547298e5e01aa393c72900d51c6e393806a802f1c6c00b471d8e3a005a38cc719002d4a661ba8163069a1994366834f0bba197c2eb91b70fc7214c42287e30a2147a636691e886971b441a543538da20d4a1a6c6d106990d4636883508dc31b2c37046e98d961ba2373c6cb0dcd1436367850c8a231b3c28845098d9e1422285c6cf0a15143e367850e8b4716542d145a58b2a169293fc05524fd49f6027927ca4e3166c9385203809e480a405c599101548ae119922aa233014488c51218da644828cfc03f233d465e02a9196a52f188c8e051938dae464a8c8c6d923214636108918ca2cb088c8b2420180a608021f3c05507cd0fa602a83e887cb01541f243e380aa0f8a381c6d50e05170636a85c083c301040f045278dae149a292c6d70a490d7e36c835e8a571b5c29545238dae148a294c6d70a51073e2ce81ce876f166c1db40c5809e03122dcc5990b7104c602881308187013c06140bf809e02fa060c04f018102de01e80b6824700fc09145b78b3216da2dac5990b6916ce2cc85b283bf01040ef41e78082079a0f1c04103c5079602081e4878b010c1e243c980860f221e3c043078d0f2e02183ca86b31b641ac51478d96451a375c6d30dd54a060279280a4f71b2c93d525b8082496a931c60d24c5481e36b9206a3a7014c8e951898086462238bc717002d4a5605f809d2527027c2fe529180d6044439f8728a51f0f9c2cd83b50d0d4a36343810d250d4a2e2fa824304821a1c944c45f08c200ca943c5f50be602948e152858322062c04a80b6a50718742d5528181c649f293fc3b307c949f604f80c0a4f71b3c3688b56a4f3015426452778b3a17d40f18264a4eb16542cb8c8a98af1abc3588c56a4e7115424e527187fa100c1db526fa47e00b40818201065d49b67e98f0305de3fda92dc0710046078a79dcf3d1c92108c79d50d79d9a437c21190d68f2f1e5c3d0925a8e4b1b2c392520ba2461ff2421d20b10851bc636586f0a4d740ec1398e8ea4d31a4c30386e38d961b8a933c2c1046e0992893c413224d469e1eb8dcc8dcb1b2c372513d845a44f2378c6e3234e1bc23dec8230f791e3601f803d003600640c881870a2e05c2392c7250f194996160826aa4b7216c8eb4803807a010492d47839006208c3c15263807a010415a823304c9)) (q (ReplayFast.packedGroup 6 0x1ca43c59176a8f717842f48298a8f303ac21f47df8f4e1f7a18ed1190639467e0a3919ea62707140ef506184ee4182841c2db0d7a0ca2170c2e1262541562188a469c5f38bc82a824d210551de32783a2a8eb037c95b51c98d0a4722a39c5fb0482090c41e532da65a2152a11d423106151c630392b8a06714c426f9032a6f711549bd546f90621b1a974c6b1089e4ba2a36d2d90ddd4ba629892e8906f165c41b546b829204c228ec6850a26147488e835ea8d31b848d492548fc31f8492a5155a2aa4a52a33c6e1256a1b0a941c4310826186430185310dc22124420884b0f7a47b4390842725061432a32c5530e05518ea258638a57f18642cb92bea8c31f4c420545f90921edc31c51c98a5610748e4545d88ba131aa2dc1fd065549263959248a8b30bac2d154578a6645329bfc6d926fd515642a87b50d85464e2a69192a8a70804193545181a60aac05492370eed513e36192bd0b515136362944b8f6a207aa24c4050795511e20283c4a88b0f5c94b88570f7a1092a21d1a90a15510636a86b9287f0b4c343543d84560d2aa1dc29f0c7550e635e8686a83f185c354941f236d4ae642b885524ae1ed42d186c503a24ae233cc679060550dea128856a86b153426354338fb220729e0d3c110a950c622a8500a85f1f644195377a4ae4ddaa16d123236d209e3b68826a8570b6408c8304a85309ac13381db047200caa13c4570a7e4c62a12c7b70c75508e89186eea8431a5c1b186e2a83f46ec31c541d8a6a506e34a86e0a8335064a0d89ef0a6227daa0dc52f0a6a282aa0cc9f1140614cc509541784ee07b2a0ac107020a1a1aa09c6310529005600a83c0a8230444a07c337281b1e2c3a253f787da0e9408993f7077d502e01883c4a813001405547318e6207b413680be8fff1ffc05547dd80d2019403087dd09d1501e17d8122a80b102c2e25403809a01247ce54018c5e1c0a9ffc3bf0f461cea9fec0830a014fee0768446a7f301f428049ff81d211124fac6690cee126a4f6c9f509be13644f649f593ea13544ff53f78f461d1a9fac1570a014fce043807f08894f2e30193caa7e31af431881ff0b694fbe2f385fb04c54fb6307832d8d421baa192c32d0cf20c929f5c223081617229f4c47d09121a1a9e1c0dd27854f9e0848686a7cb03cc08953e38392078a3b1c06700c601a40eb87630e8a1ce4006c111001a02a29c7c06700c6003c009938ea7c30c5c1878686863b0c7434353df8ec61ce29eec73501514e3e054938f02254f6e07a8112a7b3130c1f153d7822e1d8c3a253d58126037406053d38d0619d419553d1a36e4f3e8a1834aa79b08640f153cba37e1b829e4c6a302420c1418493c78436078299ac53126694f1634a85350dc90d76021835ca787024c05b41ef840e07ba9e0c7b50d894efe3e8883aa77b1a6434d868d15d14eee2e591b68ccf199c41853b98cbe0d2a9dbc0cd01963fa29dac0d9019e39e20f8c20703e14ece1fb8ddea76311b408953af8c161a543714fed9fda42642b49092a75b1abc8eb91c710414eae116827ca7531ed442a53a7837a075a9d2c25b03c14e8e68182f11ac9476634991d893fb181c30589fc991f323c28b91e6a7430f34256539f8db20b6c8a8539d879a10a29cdc44b08e94aee06f80c2991f323c95d53998c4a46da9cbc19f1cfd323e6478517261d4e5616d8328991f323c5d953938d6246da9c8c68b0dc94c3e16d930ea71f1cdc3a1538d960231e40ea8a10a7171aa4379538983fe0cba9c3c10302614e1632e85d50a114e0e303934ea70308a49955125845a44929bfc2db0d0d4df6354934ea6f71a8c343536d8fd61fa490c885926d91bde31286f6a6f30b6c1bd9134a6ef07442d1537583aa1a6c2d153738bba0d4a9b8d141105d4dbe1bb86f2a6db0dd48f586f30bae197c1a9536786ee4d9a9b5c36310454d9e31291ea991f141464792bb8ae6156a647cc8f25754d56355882ca6470b741004c8f991e4d5459781630a5a4c8c3f4884b26ce4da619c82d326294d9e58a86e506c62b3a9b2c371045a20ba9b1c371045a1fac90c882ea6c308cc133535f84660a629aec1af07454d6e0b18350a6b3076c100535794820d8c5184c8f991e4aee3838bda991f0b6c1c4852d191e4d5c42091ed25764c8a647c68b0d26323a9abc6e1226a08dc99d53558db615cc282854a962b1a5c3458b14a6a71134285531582424c529a8c4130c4e10aa391c4430a19177e39185dea69f1b849a6c7750de54d2e35d8686a693176428453398d2e182c99c5347812600ca986c63326194d1630586e0a6871894550534186fa4cba991d3230a194cfe26b84aaa26344c48e2533d85aa473a99dc60b13b54ce61b386e8a66f0b541ac53358ff21bca8bfc62722fd4cce12191e2a663058c1a985dd24194cbe11e9190a65b1ed4363532b817a189c13e53298326065c7c753278f321d040885325810e020c28151df8896477a991c41317054c862fd8266a63b4c745f4531f882602f43138426a63b104c906531b8bce448298cc6a30242126a98bc3c509314c563518304a627090489a5241866e4904157531185aa0c12987c37f06b13e967d281991dcd4c361c28702a6171cfc393530980fa140a983c5cf0dc14c16115836106a14c0e30786eaa60345242b652ff846e44d297ec2d50d0d0ba63d487b5105a) (ReplayFast.packedGroup 6 0xeb41e2557785ae00caabac24d0ec555ce1d683eb078955c6071843ea467052491947df8fbe0efa97ec6d925f955be0b48165238555b6070911aaad70b4c18153f987f60f9214dc08127f10a4e14d85f1052555a62cb86151021559e8c886a10bd21baaab2c233056251ec133556390b647aaab0c5270a5211742ae555f9dce129476d555d85b60dec97f55538292554c09884650a45556e1b890b48b4b212492b85a4aab3166c1e355578c0216828a4d1f9229215c2aaac0df2545554e0a48107270e14a2aa8c45d0aa6148aaa7c339204d553633883289f330e843284ed99f323b62aa5c6b309ae4afaaa4c6032841551e345946ca3ef47dc79b50fd9dce441c21190fcaa8b18a42d953e582664f92aa1d119020e1a1aaa0c4c302614f9e08593e6aa7f023406480aaaa7b09642fe553b837a07b2a9cc3fd011154de0269248aa6b18d421e5533811e54a2a98c3fd02ae12cc2bd850084d7038c060426184c217a41355439805a080416f94388fbf1f7c274552f880a0f1aa96c3ff07c554ae1d683f9078d13ee20184faaa53035405543d987de0f62a93c53f2a4b115c294552381be0302a90c53f0aad547ea0a8130aa3b0ff41f1551b8eaa06d2a8cc0fb0261545e19e950eaa2b115c2925513880e16342805511877e0044055550f8036008404442fd8032007c04442f585fa0bd4343400da46e0032a06c13d05da45dca068116aa1b50543ed5479880e51e2a85c04d074a4b0aa84c2f503c5541e11185c485ef048c17b82ff0d0d4f6e09d93da8133025c04c85fcaa0b12dca7f5503806e06d43aa87570e7e1cac0038112a6270844989472d806e1cb2a80c037027e0fdc39654ff829a4e1aa7ec45509a153ee203858b088d1eb61f683a507b20efc3bf87aca48b1a2c3715243a48a490c5d6853517194916922924285070a0c14585fca7bf03a404c80b6815b02b49ef93a6a9f303d41778110a9ef01f4042843ea9eb082419b54f387fe16bc93f47db829a12dc09847298e521e2c19b47af82261f6c2744107897e041c09840038f5e480400183d8a5a30fe4968515d81da4572a78c03b07ea4802a77c4a51a3553b665c8569197553ae6d885691b5953a604d91c2a9cf349c2b48d2499cb17d467254e580a2014c9e947e1889a1f82a71cd8d0ad2363aa61d4c31aaa361c1788ceea983032c66b529187d65304a6a4ce584d24f34133473999ce04fc6a2436b8c1e19b437585f5048e151c672836b0e724a440c28267194e53746a194df8c9e10f2948cce50e7234ec307866d0dd6339ca6f929105ca0bc41768d33294634e2a6fc5f50b3205f413394cf1aa1537606a80aea523339439c8ce70c1e19b4375859b0a920f2469f85f50b3234740c380f5016635442df8649299e350c1318d3707e652d410e80db1a6a171402582070816351409f92908e73183c33686eb0bea060c1d0826686d73394307866d0dd617d412386db0e721e6c1b594df04d2099c9e683a105ca5372a6fc17d030634721b5c7350e823394307866d0dd61b6ca6f8183030a34ec67380f506d634e4a70c2ed027a04421b5cd3b0e721e6c123839306d60d1469e54dfa9c21ce43cd8ce5194e0e7ca6f54e18e721e6c30785f5014e099c1ce94df8c1e17d41338269279a0b94336868319ca1bac12386db060a0604a6ec36d1a75536e20393faa9b31edc3f34ce599ca1a0c2cc86750b3a0e7415882bd29af0e5ca2954d59b8a0fcc6ef525fa4be3592a69c2f1274d533e32585be99cb183c33686eb0b3615241e485470bea53442cc82470db6099c131817d01660614672925b8e1e16fa67dc143027633ea672d25b1b5233946cb8d030436533a672c143026a04ec67d8ce509f212dc67f54cf8b3a078c17294d3299e03d40798d04a9a701448e180f1299d52d62fa94d10d021a0c33680530616470c18283150219496e341859d0cda0cc418281e324b60c2c04380830406470c28180f11b520504a5a8d851b8a340c6b88de901ae0bb4088804b07ea4c2aa58c0dd29615346020803d04d1533e993836ca98b17d4341859d0cda099c13194852989533606894cb811e02a29e6c59d279953260a984870a05531e06d80cd19ad531618281e2a987530c67882eb19d5530e17682ef1aad53062c389fea97f36742b48da0a97352e439354bd81a2036465c54bb8e561c9c39a800d8e7e0032a5cc73f022d52de24883c8a96b00dc01d8cf4a52300dc94842fb85f6528aa59cddf0ad237a2a58c093017d52be6c282071ae152561fe94949bcb35346ed85691bc952b667d856919f152ae3e4879306a152a61398ce2a94f1804a0f54a599e611bc6d554a38b3a522a3c0d1570f01343e02680491a1d528606b9220a93f19d434085990b360f942665491a93e3524a488d44a93f527c2b485671bc1527e6eb85651ba952762ce821d03c5489e285922708e9526e69f846f1a895266227850aa92f166c24183c6a4ef01d403f80e901da49daa4ac5990b3612cc1f3549388020f12a48c5631a85521601f94848f2f0dcc3cb8822a91f50dc8db477d8efa0aaaa46c30b0529469e074843e92cf19d4340859900a201544b384d1128a469c48b548b8436078aa44cd391a660bbc673548784260802a42c0fd012a470aa41c16b02ce00caa40c6170d5246daa3fc10902e1466e8cd84e88f430f643d08438a8fb))) (q (q (ReplayFast.packedGroup 6 0x283c7c389faa55714bc94e9352a2ab10c48aa965c87170e2c955565d8a5e497219dc2d3023a0cec182565b8c5e16cab2cc6ad0ccf199c8bd56578d6e131ab2ac261030a0c02afec44b2bf9594e1eb84a8aca30544091564f82da08f499e564d8d86592e23585a0ac931af419353558b2e4d52b23c6bf251559162998bb8ac8717cc343564185b21a1ab1fc11d2a311dae34a86cb08961daa907c12503d20cba0e7c2dd039e07e40e385ef2b7d07ee0fd920e831300f401f8188ac7b14cc9a955c38a66570aa52d4a51b6158eeaf78a8aac73189c3e45637a3262e9ab1ac6c308d255d2b19c05300aa16e2b18c6150c7558be0438200ac5b0714195562b838a0802b14c6150d5616aab13c2db07124bfab12c0f5022111de01b803b08ed588e35586c4ac430e24ade561f82c65782b02c6190c751dae2cb96048e3b1dac38e561d847e08ec01954d9a9b218eab0dc41d08360b6401981db060558660878474ac2f18242d05615a31a0c02b09c45d0d0d204630f8810ac230b7c019517b8d1e45eab07c36f2b5916de35e85b68d8f1a3c36356018d1e5802b06c1ff064d56d69f895b5203d45ee356917aac17021404185c8ac13180431c5607aaea50cea1986388bb3176441656058d6620b2b01c1e906620c9ab00c5970d5656e2acec2d72b3957fe31786b50b6957f626b8474abf703f409145db8da21f943f5882d2432176c1a9480f87ae203c41b559d846a5672afcc5e70bf609a2afbd3d503194f5e9eb93e70bfa08fc0b855f5808200f413055f3a80216faaf8c347105957be319838d0b814cfe356933eabdb18045e655eb805e05c2af4d3e702e1579e13081790601579607380b6abc7076c13443af875e107a9d8cf8903323b027bfcff727623dfaaf0c44d28e7104c28851c9a8e647248e74f3388e23ccaaefc7b70c7957763009575286618eaaedc3af0791576630d863aabaf06440739284abab01ac3ce8438aba714ec8c946c78d5a135c36355d182a6048aae7c05507c200caae6c2150401572e1f084c6ab9346bc28755c7a5460a4aae2c14d0261504e0ff9412a7131af49c455c3889a143aae0d3bf0d8556fe14a9203053956f689b85f10b8156ee35586150b564af436255b98d9e113441555b78d1e552a962d47323920d7a60fc6a90d62307a8e0d1c1089e4b1442953778d1a1804ac89481053e215c9bb8262ab6b088c1ff85c88cf319a433c52ef846a4bbaad9d2570f6e168c125863aab630b4c0ed81ceab5f07fcac5832f064e00bc0a58130ab5b07fc35e832706621b12907c631241d56ae95880c5013a473a0e7c23b03f2073aad4c6070d26168aad3c53b2b4b567ca4185250a4e1194ad1c41d006556860fe81ceab3f118c20d8522ab3b076c0e750d385aa434aacdc41b083a520c0198119031556661809597a7de09840bc8528ab2b5644a4082a3054a215caca87730096011c13f5595a902215c92b957510aa1ed4ac886a92b261b0c0a294f10f1245da2efc4130bbe4caaac9d3c12901310e3468693188552ae36894aaab23185c3009437a86e5202ac7c63103fe483a15ac62d04660ad430682950616098a9c7d2d91082175c9c7558d846618342fe513d82c647ac37985d70baa197489e558ba03e54b49f855898a764b5a3bad1470eea4d9aac3c60117295136a26863aa5b34b648db5585a84248449b5543d85960d84a1e55038276540a894c6cd22514f5e2fb93d68fbf0fd43ef550b87da542a056c20501590bde0a882f6a98b178ca624003809a000aa5ac5e32969504609e9410a57f1acc95f528b8db24a2a947c055251d44b6368912ca873474ca1c55478d52551aa22c623288950161119404907f186c41f4f8b8d6e3e2a919c051246555ae19c956aa9f304f4a7c54d3840a534aac1c13b022521162998844ab031aac909551382ae544aa84c21b2a1155de0a39518a8f31634a3c52778bc649daabac601258133962f18ce4a80f0544a0348378c3e20da9ecc3fb27b14e9610c93a4a76f033c9db53b581b64ed2953c6af254d4cee301933a90531abc41448218d5e2082142c2130509525e2019496a8031ad4a00557387f649fa8cbc3f9232d4636020918ca253165c89491d6a7af4f9c0518170a763066475b42d985b255da3d7c13f0f5d4d8615a9360a74f486442686e4a71f455c1a552938b9617449e851cb8d7a16e28b7c40b0a053e2e3179401098616e27c3d01f03fe472a7c2c21903bd3e0e1fb80db0e35120624084950d0d3e0611f829125253de607192a29ee303d409f93b09ed718343284f6580761e94395800b077d03ae07092b680d301a47c083f51f0e0fcc7c2858b00d23e041f68f8307ea3e1c1f580eb0a0212cc7c440eb80d23e0403e80ea9de34e3c3b14e058c6a1102075cf8b07e63e141f5916e80d355cc7c183ef1f0a3e2c32495731f060fbc7c2806901d638141f5844689fb4b342df406980d2560cab98f8307e23e1c24184fc9c0b55cc7c183ef1f0a0fc42c58f8680d355cc7c18f8b07de3e141f88f8700ce01a4ac1846709163bc4ac28f652b02088c10b82211ef23dac7b882ef037a55d470280952afa091c9eb93a6ab0355cc7c18f8b07de3e141f59580ab0b55cc7c18f8b07de3e141f5821d2b01560e1f583caab0319242e4557f81c602faabec0e9016d4576110915caaf7028c05085fcaaf3) (ReplayFast.packedGroup 6 0x1b2c23384f91092211c420880d0f6e1f5c57f836305962a545f789fb1896186411586ab2ad218e421085a8952b1a3c22584d70d5a367c416476b94222c046268c7f19060b2c3b54a0f8aa65a6c7b994010e1617842f885ef0c265544b46852d02ee05f40ae8a0f04ce0a7c5e18a9527962d7254acec50c061b8476286031092211c3db87b518c22b245ad8a949d8b2c0454b8b5b86e2208a507cbc327ae4cec3708849108e21043db87b522ae31845078b5a98c3588c8ee863a941f283c54a8371100d12ae17b86b905a6318419c954f0e160c9c09281e92c7e585418081d12352447c2558c4f08963b12255c4ab169a31345f78a7d1892186c1168371017a56a4930827ea3533184aa5512586e202f47644c8386ca4eba630c2d30d72154cb4d8f7328020ce42f085f10bde0c9caa8968d02f65854180918726b10bde1c182f6907f47b49a9482386c6208a17bc83f05ee1a3c3858c8318c2319c5af8b0318060b2cb0f87eb24324d9454c911f84660ac4a094c838d1e20fc38582f718c249ec3478c6716be2c0c6018c81089a0b2cb0f93550fc931865d6853318c2320c30186e1108247b4893963d02c62ce2641cb5d16022a5c1b1816322c24492630c533046618cc158966f26be1fa49ea884b25ce099a41fc6b9107e553c0928c61089a320c762c68f189e135c35695c1267d320e2268533108a1f5499f8c492d464bdc63dd1a92c79318662384ab8896135c35684ab169f4efc8bd483f85a649ec35c868f0e1620fc31794011f0e0ce4aa78327098612dc0f492cd0b66020420280c3169e319c5af8c8318062a6463d822d0826587c31385952cbd2d3e35c911f0c062d3c29986e1108247b4b374b4f969e2fd4542822d06e2189c05e8ec504fe3b2423592f90ee120fe17b870b24f6119c41f8c6118ce2d7c6418c031532320411684132c3e189c2cb8c7b2cbf1f9c30087c898c3119c17b870b107e1ae4169868f223e180c5d68533108a318437088090662210419391ed03d25a7288fcc6316ba300454b88452a9e058c1b880bd0e9e447a41fc6b905a648fc11986332bde16fc15883392a9e57d49af8295074604b426184b7087a037c06081f5011200ac1e4840c85ef1c2c41f838305ee5a8423384f924f61a3cb2f8c6716be2c0c54c8c4f089a0b2c1b8936509ae1ab46d7915aacbf1a3c9eb86032cbe14cc42286e1106621048f6935322f65a8e0b18b4cad3b58a4b4e56a187060bdc2ab95eead3b449c5ff476b8ed6211aa91d15726b53186301868f0dc2211c42087b523da588c630925d17fd36660c58191012a05c217bc2f7107e1c2c93d868f2a46319c5098b5f1606320c6018a9904560d8430283710c4e0a846cc85deaa474f5ca9186030a66597e5a78a850f1a2bcaa91d3d70c06597c37053d794222d745808a970c161e361b8958485ef20fc35c86d508ce18ccaf7969d2a460e7c1ce878d052a0a4c2f485f5047e08ec02793d525125a84197867105be4f5c17b8186ad43467c097969f82e2061aa91c83f2d3a18cc35c86d508ce0c9c19286710d06467ca9183a12d3e17a4adf829d01364f540c3569fa7ae152c0c55523852a0a4c1d1823f2a455a7638581ff2d3a319c5098b5f1606320c6018c8104560d8416586050c32058c209859729555a760ff81e90d1e5a7c299966f0fd2212c370860b0c062842b37d69d2cdd5a7e501969f15e651848a3483f907e0ce416986b907060c9ca8cd615023a5464aa751d1a6761b828d7c66d231a0c0a41fd1af05a60ce435c8383064e07a4385927b0d1e119c41f933b2d4247445a789c716722d6451e966f082616548bf87e6a3a34cec1b29419140628444f38a0d13321b8430d84130b2a08b48e8483f94262d7c6418a9906e220fab50c68f26761b8cb2fc84910821dcc8f6966f2d3a280c6318bf5150a594e115837105424caa8d7c70b235e4cecaf68c82a35f1ae41c1930d05a60ce419381ff03d21c2c8d796532d4146be93d8c6714262d7c6418c0324ea08ac30c8413235e587ab29c4a305a61ae4347965306ca280c508965f108a2024b1456a18d1e594c3718849108220348f6969d2d3f318cb148c60a24b0dc4892569d82c658f2aa5c68f173e2efc5be954b17795a6e2a995eeac230b74b085699a7aa099ab4bc5fb08361074a688032ad2b15049f656938d6e1a1ab48c6a914c24b62b3ad67516b95a3e36b923f0d0e166c2ce920711de520ab46c45d0aa614aab45c5fb0a515a1e36b845d0d7e5a1ab44c041007e0c22b43c6a1287d51963198f738d6e5192753cfe71ee60664753568582c64db42855349905a47349a45683a41212a45ad83cd203d5876903961d0a51202e35e880aad0308441004a618c4a2982b3fd57508d61b0aa16d42d10814e9e0b1936d2c3d29863118a6090474e9c411567d969e2d7c5b0967b8d524b82ac6c62d2b1959e633784d0a3e71b5431991f2acef05b499b5675969a2ce4adb8b5aaca70e2c5a78b39253714cc94d9126a46304949184aff95de2b6457f844b09ae1ab4b2956739406589c5a75671950a449c530566f969e449c59c566d817a3b9ab0ec46308ca58742fe566b879a0f5c80f8c8087170b541c5566982ba58f2b33cecb1f2206648055665a5ee2eeab31cb5f25ee2d62b30c1e92c5142462b39090abbf10c430c95dea53b14bc94e965cacbf)) (q (ReplayFast.packedGroup 6 0x57f290ac63324294d7e30186e0a6b31004222534b80de048a9a4d1ed2b854cfe03e82c6a5f3214c8e695e1180548ae28184cca33b05b4b4591e2988f08cc6234b5b96b652028adc45d2695317e983948087b31eac1ec41fb847607ea624d2f910652a4e204843e941f03349104a0d8d9620ac4168853108e19e2501c6a923f122a636786ef10aa4d2442947838d1e112cb2c42f383aa4dd43c182f28f630ddc8db4781859608ac0ea83510f020bca3c8c3752879110e1b98625045a4f420d3c7910d521ec4454844d088648ac50181a70f221aa430b8a0d06f6557416d92eb2ace1bbc300861710ae0b9c3db89af141e28b2506c7b116510b9e30086a90d1e0b9a221c52d0885280e3c887b12456185c5ac955d05b64bac5068a930c0a0ddc150943691531e443d8922b11522ca4333955d05b64bac5018a8506ee0a84ac842e790ae215498392570f6a168c17386c49153317c3338b5888872ca48f382db25d60574527936f0886142a3d8c79111522eb49158bbb06ea1aa434794812b265644a53885710aa214c983820f01b6495c3da91cd059655d436183f5028a11ac19b925d0f121ec421c48a98f221aa4347915b06de48aca40885710aa495c3da8c491776564cac894a7260e55d4361820f01b60b2c01d83f5028a0cdc454919c9893069c2a088550f6a1e44354868f27da0b4c350832d267e178cb4392b922f631228adc1a70f2248ac8ad8ac906ea0b2ca409307177548ae0d3870f177d456e8ad922aa67f18144eb530f905a1f9428453078b2a1aa4366868f10ae215492b87b525cf58d4416526186ea5202915c2d306721a84b4a8305060658fc8edd18d064946fe1a891a9a2ae1ff28adc45d0d7e150416986a12d1d1e463c88bc49d8b0b4c19c83268f231c1c0d345d982c61b449b285db0f2217642884ebf9ee617bcaa84b5b90a64504a1e44a1882658e216fc44d2d09069e5e181a706f60b7c2508bc516521aa43478b5b15912ffe2f8826689430b7c0d38bc50d520dbc25086f314c32bfc42a44a1973e0b7c25081a7178a1aa4530885307020ce442c875105a60dbc5278b290d7e1c7cb32822d0c4a1b2c2968b7d177602f42ca860717fe204c0ae840f2ac12ffe5ff883494c30dbc8db838114c12ffe91881ac947b1a14b08841b0a5520fe311860b2a8d1dae42387a908e919e69dd86e0834f12843338679107e069c354876b06ea0ddc5a68a3d0896135c76296628ed72ffc33cc83f034e1aa434786790ed63afc892c37516513b1642388410fae448cb414ebf89ae119c0d384f905be1574872476b969a2d6c57746798a5a0b7c0d384a10ed60ce416986690cf20c14b44963f064a014c0e28ebe8ed70ce416981a709420b7c91f954f064e58fc3b583010082076c75fc55d2b4936beacf95a30a45367e1938c7f83d220a20d3c4a10cce069a634c16b083a14aa0fcc1f92b7d069e0d38b2898c7188c37741a7907e0dd40d38bff907e1aa49a69664834f128441f868f0a5a1aa40d38b5b1651069e56486bf08ba0b4c19c954f247e0c9c0978b29024a0ce4354837517fe275c631815d16fa1bcc42c8751034e06b40d780bd07460ac45274c638a52179c2fd969717764ddc0ed8bbf058256625ffc6a906ca182c96c96910c3a188c0ff8bfe989b18341334c478562099c9ea935e980b0b04306922b04665a62408c597102120fe16f8bc4894312841bd84a105be301416d868f188e113429992fb0a664bfc50a860b06b21b840ae883f1081311e23384f918d2311c26b9145150a15641bb90e4980b128416f86bf0d1e3134226853325f614cc16d92ff0d1e285430586e1108247b48938c04989b0b6c97f8c6914061aa43059137228a0d641138a850c4a0ddc96c91b706ce215c579877306720c9c0f4961504f2312e0b991da97eb473438f93072b852fbe15883a289430b7c250967c96b70dd41b182cb25264e3ca1044ab86e64e62250c2df0d1e12ac250844d02c64becb1e87e910964bdc63e44a198d2317c354837527050b7e5e182df0cce12825a7d14505c20802333c16d23cd128616f83890d721c2c33382db0d1e4bfc987815d09421dac5a78b5b0c061b84423884115fe47b4b1e8c4696b7318c626935315fe1f925a7c4670a6650645798c47228e2a5657f88468ed70ce4a8c466785be0e2416d83410d1e4bfc385937923ce4bac17095bd25ea057425586670ed6180c370884910821edc8f693532ce22fd4b398627141f0a8431d476b960230045088a9706ce02f46478ebe8ccf1ae419c954f064e130cb0a81730746084c10082c701024b32255c46724850bde400912485bf0e0c17b868f08ce12ac50784f905be29f43b58a9916be2c0c62783710da20b2c22584d70d5a36bc333476b94fa1c2c5948a950c061dac57f884728422b2257fc7b522f52a5623384f91602313454b836309ae556a53ec2330c660ac414c829527aa07d40fc81e304c10b7e17b84ab0d1e283c23384f905be284c5af8b03189e300c36882cb0896135c3568a7d15320dc46d7915b287929f635684d7089659ac5a784a885bf1c2c16f93d70c0629f44e38ab7167228f48a38619054246fa53ecaff108e1ed48bd876b95de1e3453e42df8d721c2c3b581ff2b5e4fc480f82df07fe56d42e48325010604c23b5d6750ed6180c54a8affa842320c4d74a958c06) (q (ReplayFast.packedGroup 6 0x364394532f8e16301c63552e586fe59da91fc37f232217c43814015889a14d49e2934523420da43f287990f521d043d2847508e604441f98014980f59dc38086710cde05b48e785fb0a55096e97281a704b6301c3868a9e980f4b940d3870d0702096c97281a723ba1a243348c8d1d8a07a43898c910002518212dca510702294497281a726ba096c9978b2a84b75aac6038baf23ba214c38f8c830ce219a491f825b0a9a23d44ec95b12b4d096e29d825a980f1aa48eb91b70c46301a1a4c53306915aae35492e123b94d76528932f06ea2caa972ca5119122f3c2b086a10e2a47741c0833925ca0aec9ae55f99082448c1ba86f2abb7180c3708841224647e2644c4df23ba14d434495db0e16322430186e110961c842b58431180d577625b84f8a8cf1aac3019466abb71c2c34491dd0a6a19c41c1866906720c9c0f48bc928c3180cb1494610dc1523eaae9614a7830dc4876534b826e1ca2930c789066d470620991c0a3bb1a845e6476985fe1c4c5e442ff8d4219a4000876905fe477430b92611d8a0ce40f481c1053e0dd4a4088570ee62034b148c8b03fe46cc54e52618f4249828eec70d00021f063508be28f43215c42a92570f6a4d2a17fc76900021a8434482ff18861e845e642ff8e1a1a843b480010ce219bcb55898f13162dd430092eb25e6464499b816505c205a45568a250bf600cc30d82a105fe577435586ad0772326462e95cf076d1da600082f58d422f7a000c70d0a5a1a8c33782f5000206ecb3b87690a4614945f0890112062cc4aed959b02ba0dd4867918b08e2277479b81db2bf11da617a852d0a9a096e0dd86691d8a0ce4aa781c12aee0644180825b2c29000617a86030e1a1f0430a86ab000207043b4829f05fd000634480008ed359dc30181c1053e1da23e0c7c10c061c343448bc717ae1e863d08a6d053e0cc40e047c186721f02536c6a92782280a3fdc6190c3629b23e0c2f50e1a180c33481c1053e59dc29687690f4224344878ec503fa56942a68b891756186435682fe8f431aa430b82fe8ed32f3c59586a90c2e0dd4a4742f58a662ed438696450d52185c17a94230d12591430b86a90c061b1419881c1053e18ec40d912318c50bfe31d95dd103e11ac3da954a85eb1c34b2286170d5214cc34482f50d8a1b0c198846b03820a7caee8bf685eb185c30188390f6e18ec14f833903810926539838b168d000619880012b7507060dd83a280031aac2d386350b7e180c30a82e50d1219bc336866b0cd20cc417f82f5073e0e4cb11944d23ba20e441982070a6a1edc38f80010c721b8c0e0824904de036c155872f8ef21da40f640018d56180c30a944d2c4620e43db863901b620cc38f86e3101a16a42cb86cb0f920eacadd8207009647743d085332b6e0f4421c87c50f821e743af872f00021fec0358fd502763c3a3d0c6030c2a165c36586ab2c46513441c880d0f6e1f242d4863907560fbc21080db0f415aae3868c9285cf0b9c501534b8d524d2a972c5350d2a137c35492e4abd30b046265335861e0e8a964c497030212728e2d57b2bd11fe63fc91c5266a47ac3f486530b964b22b54c1032d4f026c0b856a58e16156a8e0c62323815a8e35891f8ad4310c4301856b10861b82b4ec6a90ddd5a6629892f6ad2f47ac422885298931a3c3018533189245ea08ac13f01ea045291cd5a924724bdab4ad24b29995a463db8792ad1f03cc396513d86ea44f28d7c683235d5a1eb4d958aabdb1ac48fb511f8702447a621c6032bd91a6634c8c42ab430b74ad053758c124dd2959c40b256554260e49508a8e31a4ca3852b98d1a4ae2174c69105d14a661589298ad071524b3fc60f224159f609d872caceb19dc29156738a662eca3dfc7bf0f2959c6203843eacb71ad4b2d566f86c22892b35c52d070a3afa3b7c22d0edd1c5e38b85baa613020498456658c02512eaa5944b2569518e30a9462a73b180c1a652b58c3210c431c47f7a56a488a3b7c61b086202f43b7856b03d21fdc2dc87bd27391dbe05e856b04fe1dbc3f85463a8c6488a3a3c7a30e8e0442b04c61908625822b31d2390dc1309661284d9183157e60bc95f8a6e745048e69372acbf185c31c565988622e1ab2ac55b21d158fe30389d8ac7314c44ea4679906620c438f91230cf158d629f9514abfb520442a87b5294e158caa555c188262fb29b9d3730a2156f61e2849e95cb2d6c57255a38da2189411687c88a0f198428395998da208ac30287c896131824584555baaea552c1dc84d3092d552e34686c2aa3310c45bf54378806127aa16c3b9093d4a661198262a27b4a648a1913ca827151422a84ef2631216e90c885b0f2a1fa422791b70baa14429c0d197093904569858114a3ef188c8db4f838c4a3e0a12ed1f721d1095e12b825d0bf93e0e3118a6a8b7718ec31c8f830d850f7e2dd86bb0c520f7c2d952e78ef20aaa8eec6030dc2211c3da86c523ba4f2a630c2a127012fd630a8c6086931c7c5fa83490dc94b663da868f0b2a4b9a949d29325b128362268a0ca2b716648ad534b8d1e59fa0c4c16d03120b8c9a5818d003e01b486980b6a69705b40c4818b05c600849a553d782da06240c682e300da02da9e8c34b24221ba2506c5330b9b28342e685d3285a1b829dfd6552b314eee4e39147156d4ebeae785b8a71f150496b53838d1e) (ReplayFast.packedGroup 6 0x20568ab912306ea20525b1c36f266d03de07b8a1996c60bd4000860709522f1ca0e88412246312450c837523d647a43128a6894332d8c17a80010c0e5074210c8412246108207bcb6305ea00043038bc7283a21048918c4901ee108621084a881ef0bd41b28bc716c60bd40008607283a210489180f7095248243b78a1881ef03dc15d8b6305ea0004303941d1092495c336866b2b1a4fbc0e895a897e318945f84c498d462e5c5b182f50002181c254941d1082448c8f6853526824d9c33391e7151a05749a944a989522f82604c60728392fde26a939a97e30dcc8f54bc78d462e5a5b1cbc10e2603da40ad1eb0de6175c9dc44ada41e12b23a6c22d0941176e2ed851089531c2c07b41a9889606a2171c85726cd06a626a847281ef1a8c5cb86a117be03dc0008bd90c0206a4a0e8bc083530b8c5ec86171082448c8f584a90351177e1ba8b3089530dd43338421a4122cb49b3876f148506a607b82e317b2185c00086010bbe1a8463b8c650352507207bc5df01ee2ed20d4c841224647ac2ef82e326ce0dd4546914516a903de1718bd90c2e000417a80f724d2210489191eb26ce0dd452b9145166103de2108001170a12a40ae853b0c2e1804366859501ee295cb278b3106ea47a442b885324ae1edc8a081a9068e1f24207921d174d06a600083650c2e180417283532b5218e431d820b102a10cc8b140f78ac2185c9b38377017a215c42988590ee645043a884a902ba05b40d681a9026a2cc49d591b1054a03dc0da874d025512a629d963688432e1430b80010c021b342ca86890d624a5c225946d10ae215441687b709522404481958916620d1c3e484210c7112a65c2929710a61c7c00092f710aa1f5c42b92570d121804358844b2c9612a2543c3752315298e35892e08bbf1a8c5cb85df0002181c17194571709177e17180010b2a1a843388c9b182a18049d38b7126822aa420986190d9a0ddc53195e102ba434c8e78a23044e0a842ef4a638d9a1f9c3e4822726f128fe4298a058c2e47aa12bc66d0cd619a419c8ec507460c0412b9614901f10c4a0e884322a519e6359880e85c71a845ef86a305c62e5a1ecc0ed08810b8e5f082e306931c345e042e397b20004303941d10921edc95a8b8483131b2c2ca85330942212497b400180022f2a00ad1ed22ae44b2000c6a3172200540008a50802b005435491dd0312069c29a868905c619e491142e386ee00520c4c0150d520624420912326de062442091230002005435491dd06920dbc1718a3f2cee4b8454343498d5246dc3118a6285c70dd400a4189802a00040c482e3069206248ee8b2b190627621a4c6a914a22dfc05e936710aa1ed41a483d916550d2647a88f72b3a569c2a6917b17410b8e8ee80150d520b8a0c4d1dd002a1aa4338818925ba0b8e9708bae83131a248ee80150d521a8c9708349268a14b45d7816d031223dc47a82e286930d2450247b186de46423b8d60f0de50006000876f86720e042e6476987fe08742e44015802a069c3868bce802b47740008bcf0ed200543b8876f0aa61ec45f88aff0e16211c6048a9b8c0650723b7c53509be2cac2b0862f0ce219a45fb83830aae3e1c3858a8718d60dc43b747b1a3ba1dc426f8bcf0a6a154c5d08aff0fea15ac218870b17911dc65e780010e8f0e0ca00401589be477417286892066005442091ed0e8d00568ee8001179e137c29a88450fe615ac81981af0ee2113417286890cd250748d085cb0c061f943d484750276005438591d1223e0e0c19c8ec515360e8c0f4837123651da68ee8bcf0ed22104a0e8603265e47743b488410a6a1a243f887cb0682137c172844d08ea15b42b5813b00291da68f687688e8f14d42268845234258f428487f3108e105c2b587a908e611d41f980f502760f063a383c08ed3137c8ee853500022f3c31786890ce20dfc1ac870b25e605748e89353108e212c9978aff0e4215ac2188bf71ee62fc22e6c6710cd258322ddc7e70f7a4d42171c2e30aea47221ecc1e910690d263388b6284b70dbcb3b4001978e096c0008713034e32245e786210d561ec4355826f90aa000e3da9222800332243508715191a096c8ee86890cd209bc1a4800319223b1400083d880074774344866900061da41b98b651d8a0f660f4946086933224350871504b618843558c8d23ba1a243348839106620c4406871f22460d248db876906e61b843018b6486933244b308ec484df322412d86210d560dbc1378831224646dc5e7426f87320dbc64486a10e2a1aac1a4825b0d1219bc33480030d8645ec2698c550a9a131c29d85232ae6164a001d1dd05ca1a245e486210d5646dc42b87b7101a180cb1496230d864eb431d863922f607ac27084e304de0a948bb91290f1210840014349975e1a248ee825b191232341a483d90b9a1c4c9e281a687b3188435585970a661134365860328c2519c37093cb1892012c0f584e31092211c137880d0f6e12843e487a90f6a16a431c841708ee0f642dd45cd992217345b24c8d8cd20ce41bd91e71d8a2d3ca47821302e60e8a23cc037007611e263dc1bb27ad2d8e96e89d8941b31eca0e45cd86e628321a4c533089a32345b186a90c4a0dcc2e68349236d46ce14f91b2941b1aac50691d706930d244294c89991256c638681a6a78b1aac422883324454d762b6856b0282))))) (q (q (q (ReplayFast.packedGroup 6 0x6ac17a834716661aa44beca030de60ddc9a08aa48f930bd43508a5910ae0bd40d580f7017605bc0d380010d421a2431287b724ae25f43008a6d0c760a842d18331053e277c0e895e721a51bde17a80f70d52265c37b86ef0d4245147c146f785ea265c8a2866f0a5a0e9c35087c90dee2a3a3e4c2f510ae214c8e68997228a1a8451c8a3b000218240b7844d05ea1b342ca86a10a22057499e82271f061f2251cc16f089a0bd442991cd132e1a8451c86a11477104c5c34a398a22057486989de932f0bd40d586a1166525f65b6897d12fe562463947a18f42280a3c4c6070d52482442b885510a6495c3da871f05ff593497b42f582de03dc35480010c0e1a2417a934f0de6215c42a92570f6a593217ac2ff03560dbc3c4920905ea21523c4cc8d16590bfe07b8001035602ec0b781a70d521dbc17f8667132e1e2437787a10e262cba4cbc76f05fe199c07b800103561aa497b884122461bbc3c4c6230c4a28e217fc16f01ee1aa497080bb034e000417f92f71082448c5018713132d0bfe0b780f70d524b8405d81a70f121c4c17f899783562a2c37b8b528f1305bc07b86a925c206ac1bd8b268ef714b41d3c16d2d164cf21a7c66f0cd250d217ac7b5236a03dc00086710cd220a4b01958083570bd407b86a900020dd40d5934d24d106ae1ba81ab05ea03dc05d816f034e0d3c1c0876f0e2616fc85c434f8d4229620d5c34706e608b417a80f70d5218948db885322820d3c38f88570ee602ec00082e50d1206ac0ca88352756081c06b92690ee2564c1d34771828206d48ff833683570bd407b86a906e618948db8853228202ec0b781a7037608b41a788590ea219c433483390ee220d491881aa8ee33fec0cf8f57063e3f6413983971fc90d1e07b80bb02de1c4c0d342f581ee02ec0b781a70e26000407b816f068e138c25482f5074d0d1e350800101ee0bd41ba83472b222f6a1a3c2f501ee05bc350868905ca00041ba834717b50e9e3508bda868f1aa450186010c2e317cac994a710ae0d1c107917701b656ccaca87890ef60aaa17ac37501ee05bc05d81a70e260bd407b816f0d121aa40008607269e1bcc3d092e1176603dc0b786890d520004303934f0de61e8419c852d0176069c1d3822d14aa0ac41c081c0874f2e0c31186a90de621543da88570c0e1b342ca87c9081e48748bd8ba485eb03dc35486f302de1a240008607269e1e841b280bb034e1c4c4ed416f8d121a8c00080f705ea1dc40b7899705ca0dd45ca86a90de6215c92b86070b2a12a4ac89593294e55d40a2820f01b60fdc7b283a725cd265e05d8713127f1a8c5c7416f82de24ee3518b228ee305bc05d86a312762d0c351816f127603dc17a80010c0e1aa4344893f0ee2188c63188572b661c4c5a3493f82de1a8c59b477181ee000430386a90d461a24338926928da211c420861d0c4a1ed48918b2d0ee228ea49dc0f705ea000435483652bf249a217ac6a30d4205bc5a5837501ee24ec49f86a900020b9434482f5187e12a4ac89593294e05141fb820f01b651f217ac6a10d4602ec3898c3082df05bc35086a326821bdc53b416f85ea55749a086a302de265c37bc3770ded05be9a080f70002181c05d85950d4619c43378bed02de14b461d8c7b14e130ee35486cd0c4a08a437788570f92103c96a4beda682000430386cd0b2a1a8c5f68a4926ce08a442b84a116ed2fb63518b8c84af12845f440bb8176095c5f685610d421a8c296924311ba238496b4bed8176095c17a8a198d421a8c5cc46f781ee1aa4334955d06f6479c19c8ec526f207a4b0a822718961bda17ac0f70d52000435186890c0e4bdc9a7884106ee448c631934114b9095e05d82f501ee1aa412b826f84de1bca12bc36f23224cdc2f885fb02f605dc12b42f581ee1aa400082f50fef1fdc60444a98d52280c9d4954a85eb02ec35082f509521bb450c934101ee137c2b0867106f6479c0ae95ab0ab64aac5e3d0e9033a3ba250cc0bb268212a42b086ed0d422a3c1bd83772ca912a605d85610d421a8c296853524860bd6338816d1216241c88e91ce8177000435186710cd20bd442b8853101a1c7c25480bb24d228645e38a3b06720e043b7832718fe2cb25e3c6a306ca2f1c524911f13a12f1e35186710cd229245c983390702367a50cc2f5017612a442a87b510ae0004303925701ee1aa42ca86a305ca1a2436286c32b5216840a284e5041a2c8c1d3d5a3066e0e9c9578784817712a417a88590ea221543da88570f6e1ef400086a10d462d2c50c8bc7187602ec3148c3f2c122fb205dc22d0c4a0dd435186a1127624fc07b86a905ca1a2436286c3066205142728c4903d21bdc41a820f017651f2624c6a30d4219c433485b906560f340928bed017a10a42b481aa978f0bd442b88550f6a21643a884a90d421a8c5a58a1906ea24ec49f880d01ee1aa400082e50d1219c433488292b024eb436181e903d60cc40a283f10656049419b8789240206cc05d81aa94331a8c350880d01ee0004338866914ee286461d88292b0207a41988381064d286635186a10ede29da254c0f705ea108642a86a900050bd607b86a924121bbc37993670b960dd459680f70d460bd4210876f14751086001884728390bd6350876f148903de50c914501ee12a400082f5084249a2254c2f5000212a407b92691082) (ReplayFast.packedGroup 6 0x211cb2e935318120bde0ae8163266e2d02001c249000603da124c2f7068e1d3c50c824900021a8c17a8c2f168e14c497b884123da4c7217bc34701761a8c17b870b184d0bde05d870b0f920d1c05d86a307060bdc60e8f730aa65a6c3178a730b7e4f0217bc66901760d1c35183830ce20ce41948be90f9203dc1a7874f0d12128c26c84f904ae30e43b782f714e50d1e50c834f0002181c1a3853125ee21243db92b50f890d1e3518b8d10220d3c05d83470c66286400086070d46206c42487b7256a2f94412c3851ee5206e97b966b171520461a780f700021a8c35684d92cca2dda3fbc16326b61994285434f8e9e24fa1a3ca190e9e000435086a30fee20445f386890d461a8400080f714321d3c3fb88110176490c97b8849108e495c40687b52aea16ec524834717261eb41a748118c0e2e3c95a881d0e3e490c97b47f78d46000407b8a190e9e1f243e286070d9602ec5c78a49068e2e4c95a822d0d56207440d88112cca1c7c20784d925ee1fdc5c54807a4ae56a23fbc52d2aa11f26124893a8f8b1a8c5bb47c186ca201c90892688e9f1c3405d474d82c6104c3a687930fce138e9b286650a210e2e0b1841322be1d3c8e691410a2219948d842578d5a0f5c30f944e8493092460380ba849302ec38680bb071600042ca86a10d460bd43e086cf049230fc53b86010c360dfc8c892f3044e27dc150863b103a570440942498f820bd405d838b06821a8c344837f23224bcc1138257049229c49418a5c84af000430386cf0b2a1a8c34484e3185e27cc298934504ae2122271c6a30d12138c4f8928313c5138e35086a30d12138a3e0c2f501760e2c35086a30d1230ac6138a6f06fe4bcc4f784e3a486138a310c0e922e10bd638580bb8d4602ec17a8b9a8b771ab490245ab817a16ec92e434f8d5618842d442ff8c1a4d82168c15d23cd06ce30092b50862207c412879f0f6a1c842d085a30d9215c41de820d036206cc3944017802e0b4217ac00105ea181c05d80f70d1206245eb86ab0a12069c1a787fd1062210417f45098d561fda1a7c7d301ee02ec0c48bd70d561f0400082f50c0e1a8c344866f0f8a2eac28492f7108e1ed436184d3069e0f342d4861f171114262a687d3121e2434365852d0a12569490e8b351712103c30f88110b5608ac0f4959d13c11f1641b8b888f830bd405d80012c8a4bdc42091ed17721ec68938b888e2f071c12246f78c0e4a6a270c53b24390bd605d87c0831302ec07b80010d421a8c337834717362f8c17a8bb903122eac26b86ad0ede296c37b8bdd0672552c2708838831302ec1a382f517721a8c5cd8189166a00043508be30c0e2434487866f06721dbc52d86f717ba13844248c83283a27845e2854d2b4e07f4ace44e18c36181c92b87b72b5218ec0e8829f05424efc4f042f5868e02ec0c48b350d422f8c3518b9b00020bd40b1884123da138237bc689068e02ec3518b9b01ee1a845f1800105ca1c4c23c81a6868f03dc1a395b10d460d1c1acc70d171d0d1e1ac818900021a8435185610dee2c8c38b9243171a4bdc0b1884123da0d1a38bc6a30dee03dc1ac80010c0e1c5c5c586ad09b22ddca25875f8e162e5238bc66f0d461bdc2b086690aa62ddc986870b14922e5421e80bd08623b8463480c48def1a241ac80f700020b9423cc53509be302442387a908f2212c39087b51092495c30392230b4256a4364865d077a083423a935d000e50421d3c70b17490d6607b86a30d422e64334818916661c3407c81a70c5e1dbc38583832a9e3b1452c94012bba07dc1ac8bb71ee60bdc5c3435997b62e64282852f0a96444c2e484092cb244120c4c6a103121bdc5db83a70d462e6405d8be3000219c4385934106fe2f6c52c835925e6180430d815d13be4d4c15094d88def1a840c480bb180e2f8a1d3c66f0a5a0e9c05d86a103122f8c3518716831302ec35086a30cde062428486f70e2f1c3492146f78cde1dea284c52d17360e9cb22418986f60622271c61b05424f2a270c0bb0d462e6caf08b88831302ec0c48b89017606243518b9b000259dc5dc841305ea4cdc420815d2691062600084e303120dfc97b884123da1384b1e418986fe138c0c480f700021a84351940125ee211c57f9677173a154407c854b21c64b3c259870b2599138e35184e325ca2e32271c0010d460dfc97b884123da138a0c4c0010d460dbc0c492f7108247b4b3b8b8d09c70d1c270c15d266d0d1e286825b88262dda0c4c36f01ee000412d818928024bdc423884110962bfc8f6872116c60574b1e8b9d0aa2069c07c8b7b0ad610c43858bb2831302ec5dc87b1017600043038227047a296c0c48b8885eb14cc97b41ab83560cda0dfc3732b2106ae10695a882df47b497140f989be069a05dc34702de1f2422686f705ea06ac07b86a900021a8434480bb11a2233c5b68a030c02185c254930714da215c42a885309c6495c3db87b5239a55d42d193530a120eec10681bf012203e438b40bb85ea03dc35486a112fa05bc3e4844d0dee0bd407b80bb0d521b3400085950d420b94344885710aa214c92b87b70f5220b48e6847726a6142492e809101f2173c2ea84172682265c2548a6d0c7218ec2d184e101b610e410781bf0f8a1d7c38c81d70542224a4cbc6a118211f2617a81ab0d420d1c599899726821f224cbc6a101ee)) (q (ReplayFast.packedGroup 6 0x30cc5128c5986c2355a61dcc3d18753156a728683017617d42f1859d0cda0c0ca158475238631260598266987b16642df4c3b983a1dc433a86830b3216743368c3b163e0c141818c3d03ba312415894d698970e5c1934c498ee217d49bc8b75131636a460e94e50cea1a0c2f185990b3a361413394c51a620d146db838104022ab41958a3b01f6024c8e14c3d8cda307434183030ee22f7433a859d144a46bc0f0832704320e046c282a1155930ee6d48c1d1b2e2f7433a86830bc616742cd866d06d61bac3888c3b060a0c0c8d781e1064e35c4043820304320e6402583c5299236146a88dc51bd2035c0a094f124c130ee2f1836b0b322c3c58989bb163a2c1430086150d1a1aacad98839244a488c5764c1d8ee2166419c94a30b7e359460e8b1f06d626ec6d4824b073a361260ec5990b7e0ce4a518d650ee217d42f1866d26f236a49d18c1d18661bac1c9839d02f636dc6c28d3104960d144e64c33992607545124c1d9b5217d42f1836b04c609a44c78b75071e52146db83451a611dc65ee85f50bc61664301877106620ce4a5185bf183a1a5c9bc8da906c60d9c5968b73139a18543558263053e513260ec5990b7e528c19886030bea178c5878b13163a1a4c30a9623073a20e46d482632b6626ea3b8c771182230746cb8d031b520bb456a4c2b85de504260ec77118225274a618ad498231a0c33683048ee32f3c2cc85bf0ee1301e2968b6317f51f4e29f855a8ee31f4c3b886db1b2e1c540dd85451aa205042b0859d0b36301c1e2808707d60fe420081e31ba2377c6b2804d01b2303e01c820d2491301e340866d092e15e46f84bfb977214c45e247d38ee219d434185990b3a467c19493d317ca0e04100807f0106048c01380fd017e346c698819f19c51dc601f94e517ba180c36d86830b3219b41729369060607442df87152b52365c2b081bb0ffa1e7c6a887d3103e211c97b852d16c659146228c3d0c2a58a431d82090ee12d8e2ce859b16c51686b3185a08ee3035c3b84bf3867219d42fa86830bc616642ce832927a60e048d7918704012f9633a868306524f4c1c08be497db33b42378d7697d3178c33681830dd52f9e03d80730cea1a04341867b0cda06040bb928c97cb085c8e94b6d81f600ca5b1d483240d2d2e2019558968319d43418289050e0c9a59bc0fb250d2bfe10c81e0954b1a042cd866d0806126c1e44a959a7e32d469180d102765a52535d487064d297608194e8947752a46b84a3985da0bbc8294a1d880e11124f9c9f31781286620485ac93e7069c61949ef854228724cbc1a7178100c601881fd07c925f6354852f0d1e03e40b7946e92f358448a84975889e4bea449c6690cde224a4afd10b1dd2108c880495d8d16519a4a7c45d0d7e13424a6c06f00e6140428186b708aa224a49fc6ab0d8524ee311969c91a318bc35a9632919f066481084232051224e028805509a1216e35f82dd0d0d20a602a845d0dae1a1c8ad859b238601ec1f2481b86ea4dbc8a191b0882f105c288481180aa54e23f2d68d0bde3dca3c7c0bd0f1d1f260a593868f8b16ac42b47b382ba28323d5c36504560dcc3b7c6250a191da68f6866124a91d3e00081db2ad51d3605f92b726651d061398fda8e4b065476645d7889e216c9b9835310a6175c8db471ba3ae471c41446f787f60f9a378c2cb0d2e4f42351c6590dc50f6e35983da8d43000436b85f3083a5902295c6d72c8614aa32fd2070dae1494294841b083a1574b0886b90d0d189e0fe91ca8b731c941a845ad8b32171217fc2c105fe0e040bf83a28b57495c9ba450d8de2143432c93ce8a1b46dc32986f088f3180c37144778b7216d41d9952c868f08cc1a34475843a0782239c00128810f6e30f85ac877718748f7434f882614321a3c633242d0bde04a80328493181c8ec41898dae584a07bc0f9190a135462d40bb8002010401f8306800716e43b485b48003000c07b8249017600040c482f717021424ad842f78d422e1a0d9c3832a9d000e00080f70492000c1a382f703650d1e34480f70492000c26b82570d4206245ea405b8e821c6402d811085ef2a5460442f58012075a13dc6d10e99000e07b8249000606ce3a781a6800702ec385800304f60bd407b824900020b943448479049203dc00086a105ca1a244a7894d18b206cc5f942f581ee092426f80bb00021a841a3834f05ea5a6c38582f685eb0d3c1a380bb01ee092426f80010d420b94344866905ea16fc17b85531d8a48fc0f483bb181e30443559629257a552a1ddc4df077625e44ba81b319290eee355966521da2a941b88b6c85ef2fec63882f718e50d3e1a380bb01ee092400086a105ca1a243178f7312be25745fd81b30e1631ca1a3c0f704920004172868908f10bde35596648367137c0d9427b870602ea001c0bb0706092407b84df05ee4a74b2e91ed0fe24a5406c84310fce1dcc22686890a5e0d1c3d484750276000437b847307760ef400186ab08ee1ed43cf82e5069e189c2d580bd009a0f6c3d987ab0f161c6c364820d22ee53d42d185d104f50d3e05d86a10e160ce464a85cd15490bde12480f700020b94344847901ee092426f844d0d1214bc1a387a908ea043c00186ab0cbe02ec35086710cd22fcc17b8c0f26a650043f58f87243229ac19c8ec5291e4d945a04347849214bc00086a10fca) (ReplayFast.packedGroup 6 0x316c0578c7f1ace32246bb820700961d2c01b8cb519222a5262dcc891aee31fc6b38037009607b43ae8c8d040e02bc69f813b03e209cc669826d256107c60f8874b055902be6448d7703da1d7463f8d67191a1cfc91b810f0d0219b40578cb502ea348c5f481831b7e127c9038f7118b6490a057c0af19231674123824d278e356a644c1ed0eba31fc6b38c8d246e32246698d05196a02340548247144a32446ad4d058b3a4e946ad8c7f1ace07b43ae873f1b360bc4a6982472bca025469180f5022204ec63d4c8983da1d7463f8d67191a32546444c9b85e2044264ac04f043e07b491b859d0082528c0f093a505ca091c65a800d299604cc6918a5d1a1932260f6875d18fe359c6ad8c89196a32466cd825129a532269e18c891b3532366dd859d01b6033c06a8d7719a632d49d293c31b36356c644c24729a51d2e1f5874a98ff0c446d583151a1a08548e985eb0bea322463f41ed8bd617d40f68215062a0c4464491d31a1a36ac63fc2990336068469f95551a4531ee1cd8d3e8e971664a8394d483e3166431a85bf1b8907b66b381ed03e10e4619c94a283db16640f6813f1b7a50146e241ed806e0e440f68dc4871f130c1f441ed871e0c4c6d5814b00a2012c3b382230e96356c0de941703da334c1368271017e35dc00c809305fa32d41f58c7f0e4d1d2e111859d0082022450c83eb1b761c9c06a80db196a4e946bb4391840e35dc6428dc4871f02042cc95071b8907c66b3804b0ece1d2c01b86750d0619ec2cc866d1a1a0cbc09980f30256128c1c78d77040e0e4404080c718f64a3c3938cd31b7209cc1e881f0872332341c88cd3033234fa63dc6750d0619ec2cc866d0102031c071928f18f61c9a646c3911a7e064c9518d229913087c18891d3062a0a1c6d58d0d034a334a642c599299d31fe06a80c91b76334c027915c98f736ec1f78db898ef31946dc4c718d0619b418293cc98b7163c6de422187d60884a6a498b9316365a62cc0cb01ae333a61dc03f18752dd65ba8193032a331a62ac24d28a1312e31d91bd08f131262cc87130b7d30f6a758d3c96eb341c0cf8cca966f00fc2ce859b013603f40194b1f8d06167433680bb06060c149d28b36957f2afc5ba966f163d30ce9d98de8980f166ca494bfb8b3614fc1e445a58c0e1a4c2d292f697e716642cd83e497db093c1288d5296db526c6734b1d97da35f23b8c5f50d0630f20eec7710e1e0772587d375235250f257fc40b044308842d64a258b3a2bfa444cd37049634ea0eec1dd144a088c3b885f50b320ce42e28a192946102c5b5937911122afca518d5716d61c4c1cf8d3b297e31f458281d5142922260ee8339163e528c3b885f516d64de44444a2583ba289458e8339161e36a258ec1dd0bea2c7419c8da926f22afa58ec1dd0ee217d42f183390582528c1314a2583ba1dc42fa86831b522c74a518d65144a05e48e78b6b157e30cc58f4abf957e49425b5c5f50bc646b255fc36706ca2afa512c1dd294635946d485f50bc6330c1348251144a26ec9bc924e963b0ce40ee4b0fa9464e8c58f4afb97f6321a576cd1b032634c250bcca71a6e093469949cd9a0a33240cc8d1c8f8334cc69c82eb1a750d7620585ac8433020403f85ac83bb1dc410c87c106ba07742fa86830bc619b4181937904c62c7c444cc5b16e91f0633a86830f820e54193435d84320774a7286750d0217d434185990cda06dc0dc81bb16d60ca4193830326f2222457d8b1d160a2c3c5898abf0a120d945768da9042e17141ae840b259122262f185f504c619b434183031376273450b888929860d8c30380fb02fe355c6c38d750f1a470c658820d011651425b5c39904312beea61836702fe28ee6ab8d75049a32c2507cd7f1ac2093465e498d9ae635541268cae931308341078d528f8316642ce87c0917b0ee424e47c185860aec10042198d0619d43b8821905760b0c8e98c4a843317d49bc866d03ba1a0c18194e50ee2178c2cc826307461c4c1b783810432262458f8b0f163a2c145898abf0a121f04576816315f614fc45e8b62931326245ba8c3318b126268a383671082355c8ab81d5287a2daa10cca17144a26ec4d089cd0c0e56120eed4e50ee218d433a86830b3a166c02081dd279a078c0f2830b293a080c12383270656365c6c2839919ca36a46a88c7102821de43c3833705da02cc5b68d0283bb1dc42ce82190d0619b4182804129ca1dc431a85eb0bea178c62a8d970ca236146d4871317e6083c0a380fb238631246038989131a321c64e8a3b048e099c0ee8c7701260fac6f48ce309ce283a51dc6750d0646345128327049e0e046618aad012628ea603d4e50ee21c4c0e892390082301a624c5f526f2178c6498b6b06ca312450b4c77880e1a0c336830502a60772638c20f01ae0aba0eec0410bea178c13381dd01d202220fac1f5044931962cc859b09760f9a62fc53517352d2e2458b4a8433086416081e097e74f4c5f9830a987b55bc8e742858cea1a0c2cc859d06520a149e94c3b82fe05cc9434c1da97e34ea3b8cc1d0b3a30ec1728c3d1b2e1dc41b581e513151dc660e8c3d1b2e30ec17286750d061dc4193830b131735941758da88ee31dc41bd8b750ee2262c60e8c3d1b2e30ec17294e50cea1a0c2ce859b1b520bb417583611a063594512830b19ca0cac0598b6c98b7))) (q (q (ReplayFast.packedGroup 6 0x10c097928697cf166c20183c49683377c2118dd0966f301c0094ab18b32465c6a0842315611d2e009874b166d0e3e0c0838e966f29746038dde95bf04ccb47439583460e54659464d8b321932558c59b2926350a326c64d24c91d2e009874b152b354452ec59b288d1d2e3a58012937f37842528d14934f0d94374474b8be602e40678047008617d434185e30b3a166c33689a7071e525c0bb8181014a473c1e483c50a9201cc043840517ce00cc078874b19ca2974133474b88ce1a0c2ce81e1279226fc3a58d571abe1684a8094c3062a497a3a5c74b1b5126fe6508cf119d609442d089eb06c626fa52ec39b0609269e0c1817f0af51d2e17885a195622b7c1b289a68af71a042cd866d07920f14201849a871f166c1e483c500e62a9408d8c3a85ef376c2118dcc83e31a4c30385a083af05249c3415580a2040c17b40139b8207c4691801319a6075c0aa857b2a0a34fc0cc8d0c80271d2c686804f002633d459b838e8e97004c67a81d70e9637023aec3fd18c90e3e6918a5d032634fa0ebc1d702aa15f46e041d79b7a297469f81d702aa15840098cf50b32166c6dd859307ee03640f88d2309d605e46698cb52a7e1cec3ce843908461d746dc838f1a1907c652e8d3f03e2057452e81d7031929760dd8154866f2edc0b18b3283af05542b98dc082ab004c67a85991b82297425181551b7a2a542618db9009a0fc45a0817b030206146918d9b1a7e32d40a1803501a2075ca66873524761cac05785691b760cdc6c582fb062a459492f4b41802633d454a80fb028e29740aa8c89007e1a043368dbf092e2d8c63d4a9594ba055464486810bc619b46868a95168236fc24b8c5a991319d43408bf380a20154266415582aa01c403985ad1b89055652e8dc1096e343454a8dbf002633d42f1866d168232240908bf31a7e05fc65a8ce51b361bac0aa8c8d93be58e44eb4bf394ba370425b8bf2991329746e084b71a1a2d0454a8dbf18ff178c3368c5a98f7178c091832d248531de2f1866d0dd529760098cf52aee343454a8c77240e05cc52e4c778aae370262dc6eb24852fce3ae8d0c952b004c54a8cf49683004c67a803f16c62a560c08a5d8eba34fa3ccc04f268d1de632793fa8ec7054c20385008ebb004c67a81930332348c2758cd28e9703ec3ed46f78c9216fa275c04f166d0db62cc859b0ded075e123815584a2093c6ad8a251aed02be27480f909d5004e00980af1b16043c107820d1aee31c46ad401382aa36ec0578d8b027a004c68680f30e9604440eb80db050a35da0ebc0f3009236ec0578d8b027a00dc2cc859b0e7a1d0c3a4920107d60fbc6dc83e7094604aa009c1551b7602bc6c5813d006e01443b187790e861e641b68cd3008e1c9c3ae8a5d1ab60bbca7c81111a4603c400981d705ee316c65a42f78b3a166c01e82f694bb02bc08786830cda0c1463d436d8ef21d0c02880af1b1604f454a8d5b0082297469180f506da044254ac7790e862a546bb81551b761e643b18051015e362c09e803705de53e40888d23000e004c52e8727007a1d7465a824d03ad2a560578d8b021e31c46ad94f91a462d04075479981b603646bb83a11a7d1de60aa8dbb0ec21de406d80cf191a35dc6698d670f0f084c14391d28ef305546dd8763015e362c09e8037240201346dc877907fe37123bcc03702aa36ec3b180af1b1604f4900804d17e636e23b1c3eb07ee0fbc63b8dbc82ab02bc0aa8d2301ea362c3a58337282102a604780d301511d2e057836d1b1505560578d8b06da02bc08786830cda055465a874b1ab60c1c6cd8ce504a226923a5c155015e043c2fa85e30b3a31c43c3826703c905560aa81751a7d05560aa80cb152905560578d8b066e05541b6c2ed1b350cde2cc8203041e37146bb864d0812170a0aac0af1b1604f40aa874b1b5606d419b87350f321de463f8397015e043c341866d060e356c6c5813d0d0235dc6448763196a05f46df849f1b36092c1b6853513511d8e01b824d01520034435800f0ec61c9a644c5f50bc6098a63fc0af021e16746388d770f0e0794185824724ee359c155826d04e64adc6694787815e043c6084337815e0cdc6c54155815e362c0aa8d5b18f60b943c34c7ba93a37123c3c0af1b16043c0aa8d5b18e235dc1078757066f1e1c09e833683db20cc36141558eae1e1c09e820d05de0cda057c0af02aa07b469f83931b561d2e0ce8a9483db1d2c6bb8155015e07b491b81751b3632d412780d30152023454acf7919a51d2e0aa81ed0e7e16743a58cb5007a02549d28d5b1b360bc40ba8d3f0276044407880f323860144686474b83da48dc54a874b19a602340548247144a316c6ad474b952a1d2c0f68c951ab60e6c69f813b001a316e1288d9a952b034463d474b85ca528c54a421f85124ada0aac21f1a7e07b491b8d2302aa32d43a5839b1aed1d2e0698c912995087e691813b18b50556691874b043e35dc0aa8c5b9b3603d40f6873f02220b9417894a31ab505560aa80af01d200f40f6875d027e04cc6de8d0d080e45e49198d670436356c6cd824b29a5087e057803d01ea07b439f821f18b6044409f81331b7a3434203923298b716749d28a959ab60bc46cd474b9a7e348c0f8d3d5032a334a057c1ed0eba00dc63f8d67009632346448d77040e02bc69f813b03e209b41398cd32962) (ReplayFast.packedGroup 6 0x24c0318d371a8a339c06d80f31a861bdc1cd8d4080c707c42f986810d06060c0ba8be90a5204341f480630512336425287308513128c06780cd1af635f41b684a51af1018e03185910e62033c0668d7b0c9a0a22398cccf19aa1d6ca6345918d02018c33a83cd099a0a240668cc501e60e6c66c43e9807a16742cd87988737017c006846f27ed0a26340800d077219b424e8d7d19da2c746bf80f30f5e30842988c1883e3024c02f800d07721a0433681f101a60fa42c8864d06da0e6c6bc8d371a1235f425292c9051206046768b1d01e64fda144c00d051235fa1cdc2850b220c44049839b1aa1193633a86810e6213322c8c59103e10fa60f883e90b2303540498d4301a60e846bd43e9a8f20fa22bfc01901810fa620383e903e2034c04980c71a6e193c22243e983e2024c1f4857f0b1a15de2bb8d4c8aff0354049858f1a850fa60f880d5012619d434083e9099a132c37b85811a850fa60f883e901a6024c2c88d370aeb0c446a843e987d207c406a80931a8634446e38dd5094a15fc2ba8dda8aff375400683b90d0219b46eb8497051311ac5c541f1994607c465b864d197e024c65380c70afe32e40678c9f25460a24652475b86da1cc61fd949e87d316642cd83e88c9b07c465b8093194e00341dc85f30d0219b4326818102e632f42948c7f092e525465f464d83e232dc2cc859b07d21a0400683b90cda07c465b8cbf292a12746518093194e19d434185e30cda0a246528177197a1bac921816702d620a2144c0c70342067c6598c9f0dee32e406180db051232b21cac3fd07c907c60f88ca3072a32e406d8cad194203cc0498ca700c20e6c6388caf298650421caccbf0126329c1ca8c9f0afe55c42048cc2872b033c0668cb90c9a32b20f8c1f11972036c65680930742329a0f8c093194e07c464f80cd195a05cc1ca8ca483e3024c65383cd018e32fc027803f0cea1a042bf8181087e2d8c2038b408127034404981f1297a19361888cc2812707c406c80c713162a9402780930f0e36746b587310eb6349432681971b591d6e2ce93a51aba521467c94d3048e02da398c0d9131616740f893a51aba2a943c38d6b037a024c03080c70e621d6a4c5c0cb27aa07c41888ce28def16642cd93f88c9b0a2405f4311881219320f8c98b27aa31620aac5990ded004e2ce82030416078c6b0400d80262f9c00640df851252c2032c1170e7e546a006c01314ba37a40f8815500ca01841018b1f0026301c06f859d2966340c18894a303c20b941238c1119860034a8d421f81c2087a608c0df163e05540098c0729660c442ce859b274a0f241e294af08ce0fe43ee831513610c4606f925f06220c54576cdb70336346a0f8c155163e07c406f82fb24be05ec18a8aec82ab05546f44b41899a155a248c57b062a343a0aac0130b32465c009859b0792037c0a1801303e2301ca5981551986377c06c8c331ba2013401a87270e7e2c7c23384912336340c25189b12b06052c078813082ab374402680df002607c46038ddf01b252cc0a18c330b3652dc68183c9006e119c0aa4b1f802607c46038c3301be166c5a08b1f182237a46ef8cc329660364a5b8d0307920f1401b846707f237440268155a3361c9c4d8873f02aa4f6c6984c3b81ea1cb258fc2030b3a365c1078209041a36146b88d6500a61e1c0f18c71050a05ec58f4c119822037c0688b41002607c46038c331876119c24895031a0530ee06f80d1006a004ca9595371ba1304606f8013180e52ca59bc4a30aad26fe105820f1aca0bec6cb42f38d360bca0f8c0130b36511c0098c0703e1262e06b80d119590bde0a181351a2507c606f81f105ee338c0cc819d1a360c4c6db457b809a012c6b444eb937e372a0f8c0130b360f2402780df035e004c02186810cda126c08d84eb03e2470a17bc013166e262c17b857a966f021c8c4498b8d0216742cd8b3703c515ee671898b0af52d060a1874b8282363a2bdc57b002617d42f1859b182234c40bc82690e960f141fc8b41158130460ca80de97f7080c8e9925e8af715ec0094aa581b2530217bc01323120bdc5524a959782069c57142f78026166c17b83c8936337a4a778dd085ef13ac06f81af009e166c2ce80130086046c01981f18126063206fc0130b3226c454a82f703e20e7c8cb839901bd2cde98c83c88e971a04341859d0cda4c641819559010e078206fc57b02fe2cdc34085f50bc616741d0826701be07840f280872632556206fc3a1037619d459b866d0bc615ec375817f029e010c0278b6301be17ac5fd84010112080c60887030e961c52608d6a508892fee6198de91b2e36a46e88ddf1b0a330c0a2820f009a036c12791669697083ca084b3781be2d2c0608ab18126026c0c741f19362004c2968a950b3a060c0c09189010e0e841cf8c1103c62ac46c28cc31b2e36a46b2824f03e2340a558c5e30b3648941e442f7952a0bdc6714a9594ba004a4d8ca95002507c62fa86830bc619b40e882ef060e09944dc81f11361037669987871a6a06f4078809301ba339c3988d3b0e7a326a3a5c0c10186022c136870b0ab632fc6b18c551b010bde009874b1562004c17b9559080216648cb859b2a5e2d021c7c6012c0d0bde00980b9166e0e3c2cc919705ee1a043368be7093615d40bb8bfb0306155c2cc91970d0219d42668c890172)) (q (ReplayFast.packedGroup 6 0x2fc00c801d00ee21244209257224648242a1893280af006402b89010d5201dc42091230de60dbc42387b51092495c05f868b0f12165402e82470db61b34b0b86c50d860cc4234846b105a0b24ad680bb0c9902fe480801900ee210489180be80ef015c02e860b12021a2c8a2805900ed017600e82e700ba21ca173c2e700ba006402b89010d520d6c0b692e110e90b9e02b82e700ba21b402c923485cf006402b89010d161aa417386170c0651b2173c86f24c623f202bc90711ea015c02c889a80af007402b890100320b9c38788fc8a870e040ff86bd223e3b1443993751141015e02c88a100ae21cc8a288c706c224c40ea801900820e0429cc375209d01de8a386e306ca225a021c4570a7214a200ec90111ea007400c86a90086134c27780771062552a03bc8e50032448c94b88d6808700fc02184990a5a14e42a188eb120e181c8a688d6803b006447a89010d52007448386430eb5007603c807b11ea19dc2e4926310de23bc480868d00321aa436d869f003a01dc475852d0e6215fc3adc93b11ad1cc6354844908aa05bc47288310b7519de47788f512021a3400c86a9007e010c9f888f92412215432187b5120e1b0c2dd869f09a649cc472464d92ee21ec45781d52471190e346803f0086215442987b50e3e1b0c97b84d30a5a12622bfc85710aa495c3da868d007e010c9ba86c309a61274000869f116d02fe49d8918803302fc00c890c80ef01dc01f804300f615fa2e1cf2305e242922bfc4992862127a00ec457007e010c34f801c8aeb165491e436d849e410a00ec53d093d006e30186e680330db400c870d11dd006636d85750afe00fc021849900ee00f400d8019003a01ec2b0805d261a1c2c28084550aa6127c3368611083e47cc0b8818e8aeb14fc2ba9145007e00f400d80192d3d16c60cb81951d8d15d62a489070a5a14fc02e817706b624042ba884122ae47b447588c10b5e4da491a45afa41a17743fb45758d1615d22c8c19f1ec11636342849e8aff00fc02185778cd219dc24f43e79f624e5c7ac428d8d2a180c94d40df8c06203a05fc90d11ba451406f8577003600640b88077003a01ecaf7838d2d365a1c2a79387017e13fc1f380f911ca235c47c83d71db1037e14680df0aef15dc38389828aef1c2c5ec870d12d22a6c42091ed1242180c407965d12925a6c4ac40df8e16037a2bad34510dd037e47e828d2b620a3406f884715360db21cdc25110d10db6383890681bf0a343da80df05231aac91140df81be0a443838976852301e403d85c927e1037e1c695ef09be1a3c06f85bb0d920cc448e901f03fe0c9426188e4851b24dc38687070e1624b449e89350d16180c14688490f6e4ad4488428d807e00f49af852d031d02fe03a857e813f1afc00082d30311017615895f480b70dd416583632525016600082d32d11015e119860f29a100260258f6f00b6002402c918d1ece015c7038871049a3ddc3218faa80b3012c7b780592805016e004804b1ede500c306805980b23eaa02bc057008e52c47324059842e0ffc2d785c280af3e240258f6f008e39941438f7700ae011c7328247049e4f0c7034057808e39940258f6f050e3ddc136800500ba51449ea8e0680630fe4abc4009808e39940258f6f2806346468b8009010200c414682910bfa53cc9f8927e8063011c732800900fe02040258f6f28063464018804725ea3992018c031040216c4005c09f018900260238e6500963dbca018d1906da02fa003c05700160024003800500b20bc402d93dc817f02fc0158029013a027c2d8962f07c90db60238e6500963dbc68c8d171f020302144d19f08fe123434341f185de3cb206fc5352d41018e30b86070d52018c8fc40dd90ae0bac403406390ae551c536925728b10186879842321dd017e04986810d0607c402f8d0702fe05d408683e9198e346c02f80cf019a34441888d0880bf07c404985f30d0217d434185e30b3a19b402f817f02f2061468e8d490dd614a469d91cf00c24e940318d43019e332c1f4811b02320374599834501be34f206ec0dd073a1f0206ecac70a662b0a031c09303e2017c030817f0ae901860f8805f02f2024c0bf86830bea473c34085f3030a14a42f1866d0dd6352400686751a6e033406d8ccb1a860fa408d811900c611ac6a280610bc619b43758d490bea098c69988890aee5062031cd3b0bea178c03182631a6622244d489f706c62702031c6750d06018617d830b0655017e0f8809300c605d402f8d37019a4f54665405f8126017c030406383e2024c3408683021a0fa414486810d06043403181f10be6060c5f4852901ba033c1cd858d06da067c694436d801a0ee43368681093e490a06ec6830bea473c34085f3030614a400683b90cda127c5f483e90b3a331466d80dd274a333ca63858d2485037600683e90306336c2388cd117d200f4341859d0b3619b48b4864d1999018e0f8803d001a0ee434085f50d0616742cd866d093a018c9d2805f01ba04342c88be922d2473c1b68cd9198a3344666846f0c9b0bc44528ab315d600cc1b280b313a10db60f8806300be0374067839b06220db46f4439b833e34921b6c64d06da0c446818dd101e60e6a2c8c09305132dd468e40dd812605d4030cccb019e15d46a1405f8b3a07c49d2809300be0184340868307d204340ba80dc80c7) (q (ReplayFast.packedGroup 6 0x167442d46798c3e19e2457c68b28c118e61b0863891571a3428e48a581ea5382003c251000d1146102953a882f114420b41b38d7206ca1a3c385068d1fee30b87fa80b30e1402c433b80020cea450c0012621227e00092fc91370004ab54897800250aa184c00106110c1600083048d4b0004352400980920022449c00128e1224600092b88bb30dc42ec488d870a29f2441c6a92bf921be355946290471af4ad7478181a254423b7c0f918491d9e1bb91e48c731a6c3c045718d2e208a250c6cf09411476354959288e300eca85405984664852002cf650e6a02ac002801100b109f638f9141059650842e8834a804700640b6851d25890086501920b2ae9007e48788f311b6008421888ff00e600941e288f7003e01bc02a804f04fa158c387890b0a6a2384011855d0a0243f213ec88d10a61c7c97b870f1215008e437890309a61a3443c402191b6008405e888280430094027807300420f14768402180aa013c76b83ed074a23cc46d8ee10aba335c3b78623003e01bc010888d10ae21643b987bd0f6e1c8421385dd0b9e008c04f87670efe0efc233847102463912011c8f700aa013c76b83ed007611740288e5f00a63a6c66b8045004601c404f86bf03c6227c2668e9109a6074c0ea85712a7618e40d8819b294209f2446d367110521c6029805110e1222e334866f09991dbe02780510edd220e43a888c8edf3e7c76f8055119e015402780511106108c3b78f9a9107015402780511f3e1dbe0d283990edd21fe35f84cc90f31aa4a2a8c6290df117402a805125b619a4266482d87320c9200fc55b121e20b44aa891712ce104c437886910f247a442991cd003e0154028819910f73e742118fa0803f2554010801f009e014473281931ce614440b88449089e2514449939e90f3013c0288873833a066c732486f80aa014c02783a10732435c1498377112120b6437805300a220b40278051122a24942988ee91f5206640d29035073243a2437c70f10de21cc49186a9123e01c4039891b0b9257f488b487580a6013c0288381064a0e74149487386ee0dd44479145118921be0298051105b20b4437886910e30e641cf832490df013c028856710db3b840cc8fa090d30154027902b1d0e108c811484d8ac640aa416c055009e257a414c31b0d0d0c1e000830689270004249919e902f052c08393e090070b4c401480f87ea11ac7b24807849e02a2401c6bf26f51fde35f855b098d1f06040807f0b8d1eee356861907ae10962d487bb08491ebe192932306511e6635486af18dd1e56345869518511e26345869723e91dbe86a8ecb084643723adc4070ef11cc61f990f08c9b180435684d92895190e35684d92a95170e13a827320d9094e7568e9f04e23b2a114c60504520a84129430380020c0a2bfc1350282395a287c3f5077d0e6e3ca92190fd2213428785cf0dcd0b9e307826104ce071c0f14279803201448b941f18d2a14cc95695c280b300ec1f992c28033016400c41bf8bc217c413440bf9cf209dc7eb40619c7e3c4413b8f18808302f41b88ece8033018447e80190082180c483401991ae0064386889b0082241c47792b5103a1c7c8a3954905cd01ee301878c80f306740d28f5280eb1ae41c4925880c31c2c00c40418e0e006201fc1f10b85006600c890c807b01847694019817e006401e860f29a208dc466857f06e625cc3268bd90c0257d414f8625284a215c502401990de15fc3268019007a0a845ec401980b200f445a803d110615fc326803d12e601d400c8079058e00fc02081d51e0e40fc176903d0726190a01ec0bf037e00f43078802807b06fc2bf862500b21aa403c864d00f6172413c807500320b1c39888f5007a01043468601208a5134714908505d60e6a398c0750c9a006403c82c700b215fc0208971116621fc1bd81d50c8509e60df80790c9a01ec2e480590afe00f4020829f2bea09e44b888b310fe0dec0ea83772172093c70c4279853e57d40df80790c9a01ec2e480590afe0a8443c886906f60ddc34686a90082564c85c82eb20b506fe03c864d00f6172435480590afe00fc0208279037e0a7c15095f510f221b4434868d06e619dcac982eb0b6b0bb478742798d5202fc326857f007e00f44b888cb116616543468373059619dc9cc836110a621fc8a09683236224d40ae95b9031e15044ab41bf80f2193403d80bf0b9201642bf8625037e183ca6882270be21cc446483732902215c42a87730f6a5a0c3888279126225940f4829112da1af42da473180f2193403d85c90d5215fc312803f0d1a1804ac8863b289a0dcc40f88970f3e07c42d141bf8c9a15fc00c807500f20b1c3988879037e21b2398c0790c9a01ec2e4857f0e622324455837316b51cc60209591208a0dcc0ea8896817f02fc48346778596110a326c0bf0e1e241a321c377208107c617581f088d30d8c2a140bf8afe0ddc05f8469147d15fe00c888a8a870dcc2a140bf803200f402080bf00b223f4445889b10de190c1b9857e8c8723d43038019111600f402095850aff205c4604543845a1dba05fc059017d14361b2850c817f226c8a388412246006448080bf111511a68a0871f00b20064445889b0176451c173c8c12aba21ba05fc6a926dd02ee1b9936a80ef3c0c79e85691e81017642b87b72cbd015e30b863a803b012456f401980ae) (ReplayFast.packedGroup 6 0x19f4335856107420f24ade8322805f1b5436985610e2a19fc01785610ce60c6c1d083c9073e0e642f685e50ca213140728c2b064d13166608d831b2a34bc6808db5049e0bb409e879a805f0c7c6ee81af0ac200bc1d0831b07920e7c33f8673064e1b542f685e50da613140dc8c2a87931b542f685e50da60f24262c6510e290f2e19e8088879319f4339840b07fe131a191c6d70da615849218dec863f19cc33f8399073e0ca218dc67d0ce605240ab84ca805f0e64017831f1a9a0c8cabb831b07910c7e1cc8d4e8153121c2a5402f87320f2c0c28397005e0e641e5817b06260c7c8188e151fc23fbc7da8ff707ee012c0a280a9049e400a1e5ccb3206900be1cc802e87930a240008828805f00bc01a803b0ac20f2c1e487d3098a38440c2902e898b03ec01d800d007213ec24584bd096257440008ca9030a352c2628fd09953000401d800d006a00e465484c51c111f4e80b81851c190f261e580fb005e00ec3e983c920321f6c80a47d39a9e1f6c6a343c9879603ec0a3803b001a15843e98cb3020e446418d83c90d0d1f4e07d803b001a00e427d848b097a12c425b95d11fa60004262c2f90d0d0f2e017803b006e158477e8eff029a100c78184b70a0100be01b85610ac600bc1cc84c51e0245b47818ce9010a1f4c01d803707963bf2674c03b006e3bf4674800d020e446418d8687091e512478244c58076003401a8147098a384c6548e1509260c6caa144c5828e003488c831b030a40d46a590172a860f262408001233d00be1cc80fb005e00ec00680371e0245b46748efd1e061314a0a848f07911316262855c99d733ac67a820720d133d683e8ceb8412083c8334cd385da0bc48234c0f8282303a3cdd625068a1d143cd8368928b0b6c4a248b7889a22da617c997185d29f62268a7c999f2f642188b84999b1aec26647238e465a72663cf4b1f6206647374cc5998a068c0cb81a11c9d33161f381950326396a414c4b11051164665b85910326399265bcfb50b223a1a466c8cd1d4a37e41288e8a915304f439646a387e600122e9c5d311510d2e1b2822b0c161a8c1a54cb58002166435e943e8a1b08ac2864cb38ac640c23d5c60b0f5532be0e381de995b00dca5d4ca581d2100421f4ca38d6e1c0c31992b099435054a354591832a164264fc083267d326e3b98c60992b39ac7d681991e8d32461eb882b0faa46aa63fce811fba09cc7f444ed87ee13b263dc6ed0ab6435a637c05100a60c92632c7f10ad930ae02982170111107e20f8c2a86a708ac1a94c5b8c36186430a8a6498b338bc1b6c36d04960944713436d86da387a163c081010e0b1a62acb2f18672ca42188b20985741441268e2c919b2334746824d1bf5309601d8039006a386a15bd31303ce0adc14a45838b0659c2610cf51033239ca147c28f250217f24c9c3771325289e1bb8a269833413c84e82ef1e4930461ba91388ff30dd40b187f885af0b5c0f04c07841e4922350c41b0d41210e2b788430dcd125e3438497077200325f4c5e924491286250837b23ce0ce45f4956689431c1c2508ad497d305ec4504b638d1a1e7c3da85a30d8a074419883028943557425087070cce2ee2250c707094211345cd854916c512865f48b630a5a1c1c9bc91e7228a089c0ae8bcf0b2a182452d850b0fce12845c44b6396c62fa638389e097cf1b3cae44b6596ca44825b1cb630e0e2f3a5b2c5e926f12d8e5b191e702ba1c3c3838bdd0c121c1c9ba87fd0f3e47b440f9379228a17a4890871113e625f453c852f26a52d8e30493750f3e207c33387070e1e31d48a2897d15210e1ea19955686b718c411e838703fe0d6cadf809b05392ad64d68365156915d61658574968350dc24d472f8c3a185c9a142abaa4a14a40808122801f09c4068820728a20aac007872e963f03d461545d581e6538213ec36304f9174e2ea85d3261d2b7e9ff9528954b014c0e2893094fb4b7c3294a5d8ca61bcc8f587e9270928fe169830289f7054c24584fa8ca721648f58859140a194c3118b828ca71c3c42c938b0ca647ac3118c148ca721649c5884b0a62194a370cabb13924dd45b24653a3d21bcc8f586530b961b8460a4a3d828a1ca24d3c10f06620c124c5c2112c55260e04c80b6901707dc2de880a88a3012c38e845092fb0a84aec4979906e471c94b497781ce0b1a3b8c53f123902a60698207249602a200cc0190ee125ce00c8b628d4300643504811803220424b8c01912f1197e00c865e92db00649d74969803247224b3c019271d259600c961092b300646d74957803228f24a4c0192c39251600c9646927b0064ad349378032586a49ac0192b9d24ce00c95d692630064ad2492d80325622490c0192b350b6600c82d8923b006496b49198032520a48bc0192851244600c92f0921b0064944490780324a2a480c019250923f600c928c91f3006494348f5803248b2477c019229523ae00c922e899f006426748e58032470a41ec0191079237600c917891af00648c04033803200ca044c0190111233e4b08951124a19e44bd48cd849e092c6fb441f849e092c70e40a38146107a465c681285a0032464c6d52d25231e319862f0401230600c8407243522de2b0897c8de30d8c37845d78d62175a1c5c3710715095e3468256916b1a5494d42f38c120bca459c60b134d11de2f7847690b7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x50042df93690baa0ae49528ee0857318d4a0085bf0e520ae40758eec85730ae49518ac91b863dfc1758e948e53159c874819b1f5113160c8848b0c6a50042df8df3230a309481690051faa3d8c7fc8d7905d601249a5447d80d211f4243818688fb01a40c64319abfe0c648b5437f8ace445a1a3c48b09060642089d50906160cba04bc3fd24dd01a60348851012e02d408988d727aa1c0410acd5b02571754733819b1d9d044e04b80690e021be423e834729620dfc1f340b180e60ff41978685076e259204bc6350e1a01a43808851073a1bf438386d508ce4f0c398821527d6184404b808101620a6c2518f7309664b343948b4f02f205c40788d5b098a04ec089873d0e9204ac2ea8e669ab73d8c74481a5201d1ca63948068812f4f0c05b8983012e348e14c91d28e6301a437c870108fa1ca41bfc17902fa0dfc1974729a7861ca21f7c3ef0e61345649983a2998f42c4106905e90a301a438088510df211f40bc817d0b192576a5883e6919719b44654851a7aa2142436c53112b9214603487298e020f9e66383e680d311f46e2817902fa02542bb930d06fe01a41c994010e0617c42f791351bba148c0b8833d10a101a623e8dc502f205f403486f18aee1636194837f8ce21632034c6351bea01a210fc729048901a631a870d0e0e0e5c10f806910da40aa034cdc502fa11f40bc837f0c6a1c343838397043e0dbc2bb930d26d2119c9da8c430c6a30cc660822d1efe348c6848d0d0546345420585c9042e363c03484310ace2e1c3788ac080d301a46ca867d1c8534563a28e4b1a2a01a2691cf7f276a3c0c8018fef1a460bb41518ac9086a356a6eec45b08ae36626e2cdc5072637726fac0e929f518de31b8c3319820a844ef878d134937769ea8ddc9be718d42df8d8a9bdb04d40a08f7a9bcf1ae43d74dcd841a41726e2cdc51b99043608688e49b8b0e5c6e282b1296237766638cb69b9f18d42df8c331e5a3bec1a28f389b8b18d43838dc51b9b0e0c1d14dc58e1a0e5caf294010056371427886b707ca53f26e2c0e70c2237141638c9f0a01371636a8633261a19d44c14dc38e8a3b0a6cfc6b91a0901a60da87550e7e4f9403481169b1f01246c74d95807603646cf4d0180923652662c0d71a010f9e1f38cc51cd206947a24dc1819a340223ec70d08f901a617680692a0536f60c9819b1f8d11f61dc800d0912100c23e848309161b546de80b303160e0c6e085010d6e3afc9f3939f02e137062018dbd0c6a0e0c041815907460ac4a058031259a08041924dbf8d6e50046df4d09827634226dfd19709a134366868f769b7b0ee4006848908fa120c24586d51b7a01b4058829b0d6e062c9f38dbf1d7e4dfc0b84dbf8d6e0ee400688c90e0213441d689649b7b120c2458900819b036c0664dbb9eca36ec0084dad8416083c6d6904c802300ec3958735015600449614dbb8e6a50226d5cdad1b5536e6abd80329b5f16743434dad861633aa6d5c20d2089367e1f992489b370e34192401da30a00747ad4d95809a012c7b64d8f8096011c7294d839b06362e6bb8ff89b0735e421680a9a30a02a20e9c56715922eec0e9904c9af3035470b4d77841a3f526b8c053042602226b7c20d1ed2066474a4d698c6a359e6678bc0843f087ca584d618862236a6adc01d1aa6011c7274d53806e52e26a3cf4f03363f126a0cfbd210a0d148474d3f80521ca60168170841308243944d23827a04ec0998f549a330bf40b84005826e0012663ccc5198e06740cd8e4c96fb067c7ba4433886e10cc5be4cf999f2034406c8e2499f3382c06a8fe8819333e473c80c91c15345e68b8d1901aa033c6fa4d199c1e03247404d1781a203640658dfc9a2b3b842b38ee89a1b06647574d09828204d477746fb8daa04c437d86b92331341698694b09a034edc9da8ea88bcb179484890988bcb15a42b29092898b17942628e3899f303440658df899eb102c2804c4b8c061a2c6254ce9926a0eda670c9d70862273a27dc4fb1de9330682a8a4e819b033474048d18b8e23440444cb38c22260a654c3ef21fd30ee1a28c548df71b5409886fb282920a67d1819b21c11f4e0238e5c8f1703340698df487c74b441f183b5093d1d160cc8faa8cfb066477b45ed8332381a2f2c199033a3bca2eac199033a3e52032c13b00c90c8e0dc844726b20c8a27dcef903423cc2262c19b1c810f2613882751c790c8e203849c843f0e8c1c2871481cb04f4a07811681533c1400e8f62805f039401786d70da615846ee8d010ad2159c6f380a91bd9039601780e50ac2087c6ee85691bce0c7c1c98d19033636d210fcd95005e03942b08ddd0ad2379c10f831f1a31087e6d382ed027617540cd819903261d146da8ce11a5e1e2c10f91771b0500be0178d4e863f0ff425d831b829a1402072c31b01ca00bc36a86d30ac2353c6ee85671bda0c7c6f9864b0e290c7e6ee8dcf07de013433e86731b060c8c6ca81590a0653242808d0109a204ec18f8207062a35ba191cdcf07de013436b86d3041e05042a5831f81b2119c24384831a02370c61d80051a5e05f4660431b81ca102c6f940e5805e353c6ee85691bcd00be0178ddd07420e641cf8de71b4e158c6f6817703060604262402f805e15849fa86d50bda1794369840b1f321c52017cda7005e0c7c0bb86d70db2040c0b8802b02e6) (ReplayFast.packedGroup 6 0x543424289490aad029602880050b1e1b541cc81b9063e0a0c25e930d0e06030c2f885ef0bd60294242817703a5029636a80050b1e0c7c1cc8283037212f498680c30e0617c42f785eb014a5004028815709e2022431a84450e0e0e842df80e0814b1154028848d091605cc0bf83b7014a25c2070c283097a1c0c2f8820302ae134c9b4846701c219c489a804102563cfc856940d21810106621863506fe315466080410f1a2e1a070cebf0e0617ac101845528021b549b49415093e0c741dc937f044a044c14381d118b642fc186838f0512038457e8af510da2c1a144c69106260d8c1448a9c86272d645a88b3b25062da2186cc4317820c340708b0b03e61692186c30d06c60a24554430d96ce1a6c1c3428986e24382143c4670c6a31546608dcf050e0dc485c940d1a81044e2f885e1035e4da4233815d02ea099c089812b051242fc18685a1062628cc5168a2f10da28aa189c2a113460e2c4d6430d861a26541b3836114890c3615089bd06e2437a144d0c105122c6c4db836515790a26144836705422aa2144ca2306c6272a095cf1b210241ec17680e48227044c31b812a85074fd4a3580870d7217040168105118e0c9a0e9c47b0906060c34383b7014a2592002c0050e1a0a0c0e9800526d21b5418786b9062617042f885ef0bd60a24186818b090a11ec9f0430d861e040c3e4845511921214aa893791b310bf601984cf076d0ae66b28d031a622c7c6cb4287998242a483e82751d71074e00281d30af20a0e25b95052aee155c29f818a83e714c45da41d3870600149b481d30e1a0a0c25e84f1029a014415c81e503e6079a141c14d0a02021c0f1802d0261074e1c18635280216fc00281d3091a11fc243870d050612f41438635087a0bf4682885120550bf631a843d20562144651818c850f1c0c31985eb198218d49cf93c118a90a0e00281d3023657120e9c287000a12140a681d30cea1adc37d41d3850e152462185450a5a4da43818613007e0dfc1d1829f0c7a207438f8ad326be4bdc3458b0a807f00fc0e940a9850602a479382ef20a10a1e002814d00a20a1c2788d15057323d41d14287a9fe062a141c0a905da0bac785403f807e16d482641d3807e415a089c6030c0a277a077c60328be02c2070cb1b071e2c32058c69708f102a68248f1f05e2427a034c04d0096011c74c4005a6d2001403486b90706044a034c38326d20014024c30b064900760f193e31b5d003e1b88cc0800b18d4007884f000a0e7400786fd0df21c0403486d50c6a012400e85490a7e121c24293eb04c2061c30880a92562451457691c481530074241800f0af200140ac86f90dfa01a4243818708f612142a4839d0e0203bc05485012a2e038200ec069000a05641ce800f0af21bf437c8701003a06440c6811b0e0e02c4278855301c24ac48a296a681c30e7437c870101de237419e832f05b60bf415c40b188fe12340ac829b0a024a8c054c0870daa02a418686870bea348a054c0730c6a0984308832f0d060b6cabd89650162106c2624049800a0e7400786f900d21b5423386350092121c242847b09064fac39e80a9061a1a1a024c005073a003c2bc86fd0df21c0403486d50c6a06440c68261091a11fc08d87070e7a1844abd804926fe0ae2024c6d50d0e18d49f5829b061a571c414401d89160642002c00f0e0215e431a8729001e1c04034801d0916121c0a9818d0fa600141d18579012e18d41a380e10e024da423392a5009103861f790fb07da43d2024cc25009203846e690ac81c3331c6b781d2809301242198ded00d61cac3d185d50e6a3b443c08dfc809301242ea857e8093012436492490baa159c7314049809249242ea819b0ace3b2a002c069001e00742458487031a1f4c2bc8153012e119c31a901101c20d1cb2d8df3000903868098e0f1fe63d6c070873082570dfc619847d06c20d8c4ef40e19fe608347e7401d801e1c042bc80690c6a0d1c0c3819109061f4c00e854908ce038425995210321038668483a30daa18d409580e101d649f415882870c22340414182212986497c6a98d02803b18d41a384671b063c147f98d7700391f4e06392a31a2d1b2602687d288fb0dfc6198cc10596186c116863b2d220d42219c04d00923e5a1bfcac908622b021a3c40b0b9213f40418096800b10cc80d8e171ec600147fc42b98aa605c2007c06926d20ae41a3847d0e0e1c341ce837f2c4211ec24284870c6a500495983310daa134c23386b92bde17042f5843d0d0e0c34054800f188609846198cc10d9210c462c89ce815345f4054437fa6d20644b10837e90a33b840ce90de8e8b1d14776437f88fe1234130863528024acc19886d509a61ae4af785c10bd61a1c21e830d10520dfc007d0e1212e38cc83a841f001d0dfe621837f18663304364cbc115921a44364883910661edc38f897d2a92284a414c635087a40b4660900f1fe209c47f1447d87260ae2054c47d01510ae638682b88e9336b46d5473d8c6a16642df8d508e6304dc6dd447d99f2036c0698e0e857301a42338635070650042df847d0572121c24183a30eb61cc41d18635280216fc2ea8829254a03646848f7f1daa38046b786a28e63119c6c1902a857318d41c182b90e53536c1d14035806e00e401a8e0285730e0c15c83a2898b00acaf542b9870611f403484c50c6a)) (q (ReplayFast.packedGroup 6 0x15942b390ba96d308d40194b67a21615a48884b5188ae2cee2ae8524909b2cec4269030967715942b391068c8b191407489829673104c3f191f688b73ffc2b18ffc88b3400c2b290c486274c64090914f0d0a116c22c8191061202541894b1b9d0e06947b04a8f8c7e2a3a58bc56721d12c366968d4d032a337a585d30112752c1e56489d7287a2ca2576d09520e609c486f495786ea255a1e4c3c91e2609cc7204a9d85de09344d245d38a5e11342e94a8f8c8a17f2542cd3f098a040c6dc4a7d949a14c452c4a719e9239b40cc8fae94df058c6334a23990e2c145118a14939b182c4e6483f96be271c41f8b3894831bcc42991410e3e2904537827d069626ba537cb03287a284a520d3bb16bd28b620584070ca116f631485bd0b65288e345860b0596273611585b893972c5c2988af6936f26dc0cd81991d9526de7c8819d1cc5268e203957092fb00341f68dd08ae30dc42b84971932e30c24b6d2192ac51f8629787e08f2f1e5c54c495786ee29022d5c5ab109125265b78371154d24de2978c7291bb14c4613428b8516469246bcbc508622e22463c60323f522a65e081a7171d224e2c88c21196d21b663489568e931d246a748519806321c3b38a988f2f321c5af8b030f2e3202427c96506511a8e06a86a2905b4ec480145d58d3e1752415c52f14f916460ae85908ff314c43fc48298c0a25f23e9c60325690a2635c8288819b035c066475b8b161d6a0e2c21103891e8e30d9424822b00dc08a479f8f3e4b6230fc6ab1125109630f842480b71a5c02d40638d22018a3c5c001126d1e0635d896c8ed736cc69681971a991d266da81971a5d01e675380791caa066c73c4731978e40d231ec63d14e229dc2988a6e8e531b9c34a876a8df74bb4a9584d08d9319a4b3c469b8d1611e232fc39509a118f631e852f0a6a2a3a31eca850a662a6231bd4330b45184e8dc91bb00ad184606c80cb1dc11766774903503323ea22ead3032785170e1b38361166516d67948f2105d63c322d2c6010c0a276223ec47d2069168607192b689171d1481c428f851e446a1f7cd0d1fdd032624580c885070a0c7f7432386460fba2c6c00d249236541f68dc68aff2eec5878b2889f755dc1f3432386463c541758f06893f2dd44e6448b81ae1e2a228ccc51b8106f60de845084a7094c7a68e71034a3f0a129c48b04a6397a245c1a3033e3e32241c44f0bb1107e64a841f032a064c72a441f9cf2067c7a9425383423b1a0fac1f504a6107c845447d9f92064c7d4447b8d0a0caa238cf5f034a3a121a3c005068d111604a80b68867145c2a54301860a0b5e16b8300883f09dc831410d8d061a0408643af85b20c121a3c70d09f10c8e1f782f105da40f2189c1db0065020e0438082853301cc03784fe850f020403e84fe8107020c27f41c5838a231a141cf7703263eea134c7491b5a41f212fc08727f909660068cf719de05042384225a04a34e44548ce683eb170c12941eda322078a095c27104ea39da089c5e30bea09a2070d519177502962f39320813b17845ff40498d2220ac0f64041845652aa01fc1c703c90016002839f000a163c0ab8635014a0c4c22a80410a9214fc243848503060c8c1d0839903720964024822509e2134c9b4825f08ce04ac01f837e80934da40244041800a0e64002831309e202940ab804103720a0a020c313000a01040b9817f0236122c052858f02ae4da431a822502260e8438381b9143a479c12f86b709e21b5431a861101c207d4319930d09660a1c060927d013a377c2fe428785260a6402985fb047608fc17e41f581860a1c20f899521c209d477140e186fe0384637863703ea0222089c88d0225010618984f1014a00140ab839903720104141cc2b064909661a395f2808300142c7831309e2055c05281b907323afc38383a126d2010411282590506063c9ea825f0c6a06e42228467015210ca141c635088a055c269936908ce05d4095825fa6260c92095c0a9064a014c04482030256107c4dc89b3135e26b443689b684b30014052804126d20964989882c84b30c4c00281570b1e0294278804104b2479c189800502ae163c05284f10732010412c818f27aa06e438383a111961b5412f863328f6260a12cc1b907321c1c1d086b705123afc1418258844b0894b2d428383ea097e9b4837f186618dc66083ef06e2334c78c4259aa1e3462020c0050b1e029418983a10732010423d8ebf11961adc22a8283031e02cc12f82590b1a1b546df83af0dfa17f2141c1b90d6e05d495195650506163223dc63509e206e4222815708ce0984054817527aa10ce27d832500a6022410180e51ef63acc0cf8fbe80831c1c9b48433031e44bc9ea8059008110ce0dc870726d205d495195652c4e0102141c45509120a0c08943efa07e41e41778f16863b0d944d94313800a163c1cc93f5259e021c03980a506260604246847f02e6379caf7865f0aad0c4e9fa92cf010e0c4c29f83198aae57bc6f34313a7ea100c378404980920982186cad3158e14c4564428987124e52143cfb916fa3aa2141d65b06320896259940083a7097ca9e41139bce0c94109821104c10386822908505d641f2052c00502ae163c05284b719ea1f6c08286d52a62596c37c8701064e009c01686fd05364fd404383a10402030425b950500a20a64a3d85f50bf6) (ReplayFast.packedGroup 6 0x3f0423e818a862703f41898101135e453c55d431381fa062c2ae83130bae3f04801847daaee064c7c443138aba03f4189818b229e490c23e45d781fa062c2ae85d708fb55dc23e45d78202157407e831316520c341b18a6f14c90c4e0c6818b2a2a24c43a7919f0cfd03f618980fd107e1574080849b24862aec863449b8002048424d404185960102189c10101fa20fc2ae89af218e2bec594830d05962ca40ae83752272175a07ec83f0aba040407e8313248644445e089f3132e25c43b78975183503f641f855d020227b492190c72222291451180fd1b323d0c081846f1f5243e4252952b220127b641f89ed0e2903f607e96a70d4d299657d8b29061a0b2c1ba83630bad27b669f84c5058227b48d1809d03c605e4043931694830ce4182483f907e1c52511cc4f169a0d8c57749f198aa2b241b18bc2907f05742ae8101107e288c5e089f3034e30c45a18a8713e1288e511874f1261288e5e089f3034e30c45328b42907f05742ae810116ce509c5e089af144626bc520883e96cf4a842f785e72b3e0b0405281791816126250acbc116c21a7c24d92db021e0ee431c8a151406215c92b8b672aea2bf44ec8bc786ea2d6a31ccb5d1602284431c8c7896eb1a3430b8a0314da215c19887b728760e8a5b0cbc1034e2d0c4f9837516c12d9e4e38ab722762d625b0cbc1034e2d0c4f98c2f13e22d6c5714b5f9782069cb3f8b8e88e326dc23896669677076c51f4b058672476c51f4abf8c8e0e8a50acb61142a2c1431c8c7c9447288c5b04a4186ea29022ebcc670bae313a4d7c9af157e0d9c92949af96062adc1b289ae957f284c1b08b5e9577265c4b88b4306ca27c2520c6a914812a9634b82cb0b712a3e79990ca94cb3044522cc3116860d8c5714101948a2134080870f087927f609c89fc8edf1dbc61449fd828a3d524e4c141026a3df231fc27504e23a72080c63f020255dc0c545e59a9617946ec467fa7aa224a31fc101031a4f5431f46739f6a06847b0463f8202291444945e58ad2378a2b1c6730cfe0ca222cc5e51392159c2b18e8304e63f7a135c10306f63662080c63f148a2134322819108b204040b4826b0d4d0406522863f109a19140c880fd02025a9c522863f109a191422c81910d4f55dc2ec44598c7e29144268645032211640809243191a04844fe81692aee29941278a8f04d61a9a547c39706fa16841f74a659c2a159471a49fd98ae2ccc1b08ad28c7f040431f89fc8d4f2f1c3538b1a8c7f10f4080863f13f9291608085548c7f04042ac86490c7e490c88b463f820218fc4fe4a2786e646c231fc43d020218fc4fec555109918fe08082c10c1a18fc11b826702f227f224dcddd093518fe160863f13d927f6610819093db18342628c0b093205e407e8267047205c24abd31b2a4917962f28fed12ae3fa24e4cc7f0bca159483882731db9255e2b18fea80bb0174502452391ae2f72080c1010a4525264e48367157524860ff832491df255c4a4416782ce31742b18565200d1c5e000943e8d4f26dc2b286a6870f18541c346a7833606747304101820210f2350c2a114f11a6662f8be28c8b03a42224521826e3d72200c1790931040648e810087f71c5c12281cd060507f620083fb076d07661b28367156504060808522838f182cb1f416798ba436c2b39008820307f40b3818d0dae1914a7b860d058218fc477810125de2482080c18b0246040459d41678a4607640b381fd0dae071c2ae864f0c9219140c8940718b227b488a41c7885a07640b5816703fa1c3c36b855d29ee567c498864f0c7e19140c8812305b20c0c55281c7151e148494086a1052e1a9c65a869916ce291451388590e42214c38f941d22a627f2513cb91172e187c5c94699982e2f3434c8b7483b3148c0ec82c10c1a05ac0b381fd0e1e1b5c2ae845912620e4c31f92ef046a30148c1826304ce14840e8821b234e1a9400e83fb0c4e1a9c5138abf16ce291637792090c4618945324a27982e289c5e643cb867e0f2a0ecc523148a0b0431f83a306de18340b5816703fa1c3c36b86a50aba116449892ef046a460c131852103a2076400e86a7157e1bcc5b3c0f718be444255fc85724ae56a45b34a45858218fc216860d02d6059c0fe870f0dae157449892ef046a460c131840f0a424a0455281d927c61a9414b86870d7a305c5ff8a27a77a2dd20fec1fd0c9e148e2ae884c83fb2d440b58167284e308c22b870f0aba148c42689310bf64a04a7b813103fa0e0491441fd88ae148c4268459157e4a042ec8c57148a07f41c9900d0aca43920fec459157e213462b959f12ca115c29193df085a103cacf949325b619a4195918d03fa31646218a01288a27aa4c9ca4506ea289c1b3899298bb438c86e8569201529161ba8a4498b71a2c9be4a4586ee291262bcc53155e0d9c4de4c5386c60d944d24c43965a286c588912b192d309e35494230d89308e160855d08ae148c292884d014a05e4610cca50931305e64e8c5d1926326460b84d904ad302ea2394930ca12dd662b8f830dde21543da8b7497ff302c629944519152dd65d485bb17bd2d9e5658363165521364268b668aeb1b442ba445b88b62dd222cc459218d2f1e80690e50aca43a207bc0f71846136426a8c4496fb450438f834a96eb430c800856921792d9e5b390348c8b18fc322445b88b6))) (q (q (ReplayFast.packedGroup 6 0x31742f18187072617d4a51826311424f0c62f88a881eb1ce44508c5d001a0ee434181551822306c2198195060a5274a6182f7022a2a5408894bf18620c1ca73824b01ea2c74451872c832b0ce40c38c5d00320e4c0aa85f50bc6527413193c30bea178c1318195135e317e61e874f8e9e065c0ce8cc8860f52b467341158d060c1ca44811498bb15cc6248df091731e6c69e48b1983e0c120cacd3b1a3e065466844eb9216491c47642819912015402888e911e60a0427548ad8d060c146728d7519e2355c6588a9d1b0d09ce6bf8d6d04e6336a124c599117222b412488b098af003401d80930f0e59f49108cec989f04c424f4c438496093c6554c17801a0fb41f98dc696db003401d8d4d1b0252843c3c13b028233ba1a2d4e718620d1412889bc8ec3305c3c3857a85eb34442b48d1282233044006803b012652b4a738c3101ea04443a1873f0ec20bd410694e285eb0bd43934115914235146738d1d16da228c08a4c3f832e539a605c051181530c66af85691ab930be039806d087d30b60498d3701a6329a614d4cb29ba3492611d4ed194d30866658cd70ad2336260fc59d278d306e0498d4301b634da605c04f093d2bce579800c97ff003401d8727249248dc6a18d1d2a66329a4c4cd3b0286368217bcbff1312082c6aa413985ee04e23a5cc0b0e96351260bc04d008e3352608c00d07e60fd46ea473999f61ce25b6c00d07722db2605c145028634e25ffc9891ae504e66a281391a0d111e039806d088d2d9e27c80d096cb409c51f83250d7a5a025b0d1a507cd0c6e2f585e306352d7e03980710b5904de5af8d39026e341a5afc1350282342a25fc6bf0e2e12fc8134a278d16289a5a6c48709f12d0e0a08b42863712dc18d4b4b8dae45d2005c00b0bf92d0e09b81451eb90c6e516831a94e329c45a18e7b033e3d525a1c1950326395a498c93106512c1e19290830401116622c81f4820b05240824afb8e020e8a579c3ed07ea3722578d317080a12624fec3f719512726279815a8a4327f44e485211fe918ae315855a95771afc1954105826200b4082945294cb2aec53244cd88aa133255dc271157519ae835907f04e63aea24ec6bf0f5d0266450849d0cd60262511ca23218908167e58fd7040a3f32577c6690cde132a574c02b07c92b8e5748ae3221110e621c8ae987ee2ba24fec14313f904f609e81411dfd2ba61f990f695c70fd487a4ae199a63c241758f1c957709d474b4a8788aa4e04b2b4a6f87ee466a532d0611d4918261bf8ace84ab0754304825493db27b492e4a4582de3192520cb7908622e92513d35f237a1f4a511d0bf0ad2400a4fcc6a90d16576a350cc410d4227e231bc6010c6d2856345935e93e7182c8bf43db87ae21241ed884693db1fa442c893a92eb1af4a2d4937a57a588a256d01f126e4e22024c2cb00910ece225857481470ecc05143db901a1f5c25683da92e3187c94b49578d3e14f496d4937824a4e82498d5cd065d125e33a849691bb1b5c22b8cb4917b450c513427784ea09dc83246738a7a255a135c67304d64032427cc6f109d229601b930b114922863368681117a00323aac7550a6a24da428c21b0649125e33686830d02125a41fc78923a11dbe10d81de843f0c4c3b740a18142087a3b7cb8b09be2e9a3aac8dd187d1d3e68e87338346332a104c20909be1354578420995c2136457441a785da08220d0c1a71f6640240d08f5c8e4b08cca4646a781a6083c33fc24f0e66201a2eac0f50ba919f62f385ef0ca119ce135867285030a044854639880a30aa2f6c2d306090a0629a88e08397072c14082448bab0bb45a544ed89da065c39244ed9f8e0674739426b84d613b2293c2bb01d513b66de8f50893702747b5437d8bd217c4328431389b213545cb426b832e064c7c941a7a652351a080c67d1c91034608080d10d0619b4340867b0cea125c2f186eb0ab2490c6f5410192e6034608080d1178209ac0d38b65171d09ae068855d020209ac0c6818b1782069cabb8b8f0baa224a135c1011782069c5c7826b020203445af8313021e05745e0870f2242126c2ff8bc50c72280c429914109da0df45ba44ed96b227643c88afc86fb0dbc58343138e1e3664085810923c229045b0426b820203445af870f0aba09ac4ab852716c2179c196426b8aba24c4014959f020203445af8bc1034e1c3c0ae8a15065a509c16c85ff168627cc60f8c2f185a0dd407ec617112246da068c0fd23ce03f448e855d02020c4c8889035028605a413581791c6e03440da8755246e55dc7d48e37206a431c353819b21d20df4075957f2136442c12794dc866708dcaf4426ba28a0644a5885d904d61cc2189c0fd123a0ccc189812124850c4e07e83332aee24742ae8101062613b22ebce150bda37fa276cafb061a275c5e1836720063e240cd90b706fa1dd4527447d9d9a3e4c0cc900c866703f42ae81010322175c23e90c520063cac236955d0666191485f4333828603641fb8065036a540c3aa87570e7e48ec9f284ed1f120ccc3e490a28baf03f419c88a088fb03f448e831308fa451408094190bae30c46438c4f0d62319c0ae863d25f24dba2ebc36715e614cc571447d820203f418981910aba47c497594b102d21264abe891d15f60c34527837700620dec63d885106ce279a189d55d01fb1574189900301fa) (ReplayFast.packedGroup 6 0x13400e80732992017c328839d0361017e03780730a061c5400288fe803b001c62e801d00be1c2c223405f98ba001c0268c8900be145c2aa405f9816001a00ec5e30bd6001c5af801d0ca20e74a72401d800e3174026804f00a2007402f839d036205ec24f405f80a204e45af805500be014c022804f001a00eca57873d0b1a0bd40cc8c20809b2d7c6f8401d99122d7c02a80511362251a003c599009a001ca678df0800f01346f88111000e06040268df1003a17d42f1826702aa1a0c3368681009a19d4003817b0a56006462e854b090e04846f289af1b4900760c28007803a0e84003401d809a37c42fa85e3003a099c003804d0d06167423a8309073e33fc6c08d631b262a7465f401d8306001e0268007190a37c2003c5f50bc602dc00e8267185a04dc6a88d851b52310c4ec8c43001a35946818cc32746082c003813b195a0ef4778401d816e013462e86750d021a0c33d866d01ea0c1413480e9026e0074185824706d6021c0be80b30a56152c472810d114203c43ae897d0af6044c31a8b6c822725f44508467001a0ee438a89ff000a306c62b822481d302dc33680f50d06013462e86750bd61a042f1817d0a56044c32880e90e1e152c2c188a08227530c2fa85e304c61a0c182800d07724a446c28da91aca0454125886a81eb01340be83930ed502de0268c5d0a5a16642df8155003203d438786830b3a17d42f1826708ea0c242cc85bf0c6a003401d80b7115a530c17b870b074607741b78d4d1b02376c1b682490f0e0fcca5040f5809a317433a86810d0616642ce866d02fa14ac07a8475043a0dac2e2854b0816228207ac5f50bc6098c026817d27862c3205bc5f50bc6098c60d800d00761664a0295070e7222846f2820907fe265c497858d1a9901360268c5d29be01341d0804d18ba1a0c2cc811306d6152451294cf016e0c0c07a919f050903d600683b9044203d46a88da91b2e35946818cc301261e1c1068251000e459a089c04d18ba02dc0d8818502f6044c9e68a25112e0afc15880c311f1044e62e804d003202dc0d8817b030a32143418303072e044c5a694c902a6121c25b80810246009c060849e8227044c6a88683060636a44d78c23068a30f20d8cc8501ea061c21988a12a0a0a1207acc71072e00341dc822102fa03d4a4a87610229065601395e4822b36a46a88d971aca340c69880930f0e083445240f581ea30f461f8d5081eb1a0c63883052986228454a40b7873a013662e80f5016e060405b8c5d0bd617cc2f1817b009a2d34a648487145a152cb468714809b02dc0c28c2d0bea178c133817b00323174296859d0362065437b8af304b21d2c08a8635009a07940f08119010e55c447c404d801a00ec6c282f71b52310c910804d1ba109662968c5d016e061400c817b0362065437b8af3185a003401d82fb092235446c289bf1b52310c12c8635055e48843bb8143246e349c4038cba84b3317421e41958bd6178c32881150bc617ac32885f504ce0bec6a88d851b5226fc62187150e0209640ca81431a4e375461d8db084b316640258881110e21f44578884836316642df86490bea178c0c282670b3a11d42cc85bf02f614b434181b10e960c0c17b819500960e8c385836f03ba1c6c1248b2d10fa2c3c4b741b18bd616642df85e30bea0614133859d08ea05eca8383ff09220e4c38581dd0412065409c8989062a0a5419c8993135e06c469e42098b3a11d419c82091a6e082c69942098412082c6ba8d7d1af615a44d742099aae30c44d74195982230b4006803b0e4e2ffc91b8c1d18462fb461440b798ba02dc07ac541057102de07a8c5d0cea17ac34086830cf6178c2cc866d016e05dc0c18195063623f44d18651280a2f920cac5f50bc6060c13386830b3216fc09b83091b0a36a4621839f2986269209bc6830b3a22c40f240b781ea317405b85e30bd604dc3288a2d234e06540c340b798ba04541c88c5d01ea04dc2fa85e304c602dc0c38d851b52310c38a8433000a276a05bc17d0bea178c13180f518ba04540ac8209096e0a6c9e180b7004e313a104c17d2786127a09bc0f5292a31742cc840b0b7e16b4a83831b04064c9410e805f026e343c23394c302aa305c6a9825919cd03d662e85f50d06178c2ce88a1003203d40bb818304ce08241cf830503ca530c54a81111b0a36a41cc8de91a0635946988ad11b6e139c125879a841317d42f18267035e228429686830b3216741cf830503ca530c54a83071b520e64104842d0ade1fcc3f8871f2246142438581dd24122cb418e8b108a132284006883f1bd2340c2378aea84132a542f585e30ca21c542a58f73041237a2183c59d0bea178c1338683060a079417b94c3114216642df8ad307321c2c0ee830706ea2cb45598abd0a122ae2183ccf31ab2348458f8d8881eb03d42a08c5d05731c1c2ad41118b32496a07acc5d0222045407a81958a2e5a9207ac0f502221a0c18282690b3a06540f282b8832b31740888115030e178c2f580f50ca21a0c182859d16d6078c04391a6822b2bec38a41119142317421980f50e7231740c3839302221bdc5798491087a065460f94a3048e02cc17294b527aa52bc08a8d3b19ce22e468e41958bea178c13193c324522fec08a8d1d0e6634f208ac739001a00ec1dc80930e4e1d3c39f8cf31a4252949ed41118672)) (q (ReplayFast.packedGroup 6 0x10c45bd42df86722d9215bc0cd2ba90abe2d59146825708e45b440bf825602fa14dc671064d07663038bae822307644e083631351043638685470a7604345db810d0a762ecc14d810d0ae614ec2a2852d0f2a4d7c4209123055e14b43ca935f1082448cb5188470f6a45149bc91e70482090c0b28033056e0ddc53d86bf02222434ae542b7a6be2104891948123d22fe2157ca03140a0dd45aa429b821a14ec5dc410d8a8e1514296810d05360adc157844d2d0a0ab697d8b30853704342a285470a5a0a6c1568b98853704342a2829b089a14b442292fb10a64d9c8a28a56853714b45ca89f9172d04362a38be30a8a14b40868b9b05362f72157c2af17290ade59982df17310abe5918163118d07c60b1869505960d8c37481f110821774a9142ad97be27b45c3429ba6be21048f687b0852f185cb4b429586720a02147c4552cad0a1634a8693186d001e0038b4a8503001c25f400b800e002a139c0070e2d09a60038a8484cf001ca8f4265800e0a3a0e9c00703a509660038cb28493001c6504225800e260a110c007102d087600388028433001c9f0420d800e232204fc007013d062600381888413001cabd4203800e12020f0c0072ad90776003889e837b001c9f341b1800e550a0abc00726f50556003937e8283001c239413d800e4fa207fc00701fd04e60039198826f001c2fe4135800e1a1a08ac60b13c1044e116929e82231e649b7872f15162a3454491b72c4622bc1b7833103d21afc92c410d8d161a5462240d981b229ba080c007258e547a07bc207041640ea07ac37506ee290a049c6f326ce4e2c04940f1926e02de35580b681d3040478140b78c2a16a2056cfa5206102ae555837116e5024e3588a80811f023c2768fb503463a1a047c4ed2019022e19c85ec80cf0d8c552405f8ac203da026c68510d900760a2813c803300fc15b401394fa293a008c60b0a19003601c81bc800f19b42f1800700220034039806f003a004c28188cb003205cc375804c8033001c0068b5f1bdd004e00385e30cda1bac006867b000e125c00e8280801b001c63b800712e6004c006801d0022490c465812102fe339400c8c8d061a170c6d44013800e178c00e80130022055c8b788cb02fe006433686eb024233944b9835d043a2bfc006830d191a170c51d4013800e31dc006800712e619ec24b801d2485003600e8007001a37bc0088157000e16642df8aff081645bc31a8d7f2a0e232c6c8817302fe368c69486a7197900360038973003a37bc0038de10cf6125c00885f50bc6166433685bf0c6a00340b9817f0dd6368c6948cbd011e004c6eb80d52a521cd439d87a50f3a533c02f8d7f04ce03e412789dc8027001c6d185990b7e18d41888a191afe080c069867e801b001c6f0867b092e00342f1859919fa11bc09f8067197a0554a678dd71afe1a8c5c8801304160cb491c8b9880cf001c67e8599002205d46948da3299e35fc1cf85d51b21017e00683f517222e5c5c68b990a1e10ec3468607075251a200ec1bb002300445af801d1aa1013690384ea803b00445af8051009e346c0cc8ce28023013400e8007001a16742cd80e908ce232c02f84070ec602b46a88093023600cc04591a7198602ac39a87a500ce37c43ad9495096e36144be8d0f137e0042033c00d00ce04d41df8d1b074a1d746e840ad803a017c10c8a9280bf013400380e91196054c233805f003a00342fa85e30b3216742cd80b71aa2350c57f821908160d7461583f31836541c101821d1a6a34e4699804b12e6046c019808b01e2329c50b8265002202b419a89dc81e3007400385e30cda02cc3758889191902de00388cb08ce00341dc85990b3a166c07894d51bbe159c08d81210066022c05b8cc315be0e941ca8dd0816f001c2f1866d01661bac05b8da881e3024c00388cb02a6119c006859915fe16fc10c840b06ba30aca838203043a046c09080f5021a159c6ed8d6b1b1a32e4a4a804b028203c2086c5f50bc609940068bc111e22eec4eb8ac9131a0cd40ea8d951ab903d62ce859b0066001c4b985eb0bc617d433683e901661bac00c82970e1603d42b38c8d1af635741258d9c81eb077433680070bc61bac0068599135e2eec5948a4f0f2e355c2cf854281e3305c00840e980be013400e9309264a0d746a880e92ce2377a074c567115102de00c89ae80bf001c026805f1196054c6f780071a92024c006803b0b322bfc2df821908160d746bf86352a0e30ac101821d1b2235b40a0804b016e48841568a0f04da52c413940b7800e00341f683f31b961bdc6eb405f809a0074992800706ba37ba026c04d0cf6001c24b801d1bde25cc921800718ed01360aa801d0cf6001c24b9491115100763888c491be215e4389801d0afa16642df8df0803b00742cc85bf0cf6001c24b8561001a0ee4a6a804d079a35446f4809308d62e645c88b93172a237c5cb868b0d5618542d48809101a1f6441c95a9181e588a026c00d003a16642df85611aa237a46e8804d08d6050c1d284a30fbd013600683b929aa001c33d84970b3235446f48ddf1ba2024c23583a517262e2c1df83d70efe1f0c21c401d800e16642df8dee800f001c00e839f29c90076003806f00e6317400e804d0a92140a026c00716be01540288c89136223a200ec00718ba01b4039843f0bc617ac0038b5f18ba) (q (ReplayFast.packedGroup 6 0x223a01ec02500aa013c01e894d21f900f6012803d00aa014426984c906b900f64798055009e253487e84d91205009646d8025007a064c14c890e8327243c01e84a5004a064c46d8309033e06bc00f83e909a614b44798b0b1205067e01288db033e14b402780510c46104c48185910e45067e00f803d894a00940c988db00aa013c01e819f07d213dc269858512be14cc4a1850f1271067e1848952807b009446d8055009e014424f803d121d064e46d8055009e01444c7849f04fa250422683c7033e013c02a8051093e104c1f4858f130a21a449d81930fc50f1e26a896a84fb013c02a805111b6263c24f827d078e254435f94fc878f263c14cd1c10a5a007a13ec4f7033f254401ec41300aa013c0289297089e214c8e685110b22067c2c7955e804b129446d805500a6013c028803d12c209f4284853f254200942f7858f09de21a44a8849f03323b6c8e583d712f509f646d83c712a225040378055009e01cc4c284ff09ae43f201ec05500a200f413e8299129e24aa14cc3e909de0a6213ec03d0a1a238413e850912a909f646d803d0a1a23842a2827d12c606ec2c984d312b6143e345887884fb1514a8a816d1186236c13e8853121e129e1ba91e884fb236c48785452a2a05b401288c30b1e4a84207815d00aa013c4af8375094e21a413e8611114e01940908f3a804b1514a8a802500e6164c0b99316894f4a5c42a86b1009e0154028849f0c461b2c2c788c310d20dd489c81990dba1b7c66e8edb1026129caf8450d8ac2238414cc50911d900f646d8467007a158426a403d91e6236c476853b078e119c14c803c878f0154028894e807b0154027895f08ce009403990fd08d60f1c01e45098a7e007a252c7110e1e1c1c284892700aa248c48f805100e201cc48d85c91f5612a4010910301f212943d6450980e201cc2e48055009e440c7768423221d135602a805100de01cc28184c9009e43f426a893909b224a226ac0f909aa252a27dc60116e913de27783e889d727d4275849889c71aa4a2a948085b3000416c8134875f000411c812b01fe0eba171c62527250ace31180bd05c50aae9ea84e30566480c952927d156206340a782aa89eb03143b344ed89f6062a15cc20f0c7508fe33982b883f7154c1a3412fab1e07fc80f863103f608fc1f0878112ca04bc9c44493831a124c0c344b182a655dc07d919f223212c4139447f88fe04d2275c031098d138e130809d0e4912fe1d693d8896f04b435f84f30995127e43d8e64892f15a4857449185421e8a240c11f13910f6616383d888eb13dc27a88ea88e7058c20984e2888f1a2c941443b88762ad41b38363138910ee5ab8a0b06c22be221cc6cb13e50fce000894526f10fa6028927885c7109c3de82e2877b55dc04543b3838a226a1d4c3610ced0e9e98189d88723185462542f78a920ba417b83458e0e2e6a17bc3070a92151c45483130c6a150417b8bb51ace1f845c242f7860e1ab42a4854711521504174834505ee455441d864316fd0d163838bb885d30c1c358839105d2151c2a089970e1e0d148fc885510b21ed417b8bb50c862eba1a2c4d50d622f645d9868f074d0ba61c884670dda1c3c1de88ff05d20ecc56742e98e1e0ef45e4859511fe0e4418383a909ae112c23386b10dda1b34388899716ce06bc1f4834505d214bc1b643e98fea21542b6938b0a5e0dd41b643bd87220c1c1d484d70d62280c42a87b52a9623dc38884d70d621ed4aa584670dda265c5b381af2a3245221d4c30707221c3c23386ed12062f645e583b307522cc4333914523ce2ed452b815d0e220ddc41589968767022c38893ed16ce0e64abb8b048753112c3588ad10aea21541ba91b8874f0bdc41d86c287230e441d3968326d21c4491289d7159217a49bc91250afd0e9e3888b8e87230c1c1c883a707525a0c9b492250e1e276c56785e926f244ac59743a9860e0e9c3878b94874f0e4426c86b109522e448fc88550f6a12a49b48acb0d221b0a1c8c6b1172e5a0c9b4870f13ba2b445ec8bcb0f8a47e21b6cb2f11fe259c5d942f789aa14bc17b436b94c24e2a1a2cb9507662f22183c307068a1c445d4435d8e1a0c1a1a2c30706121c345d5430986120d145d286170c06551c5d3430986ba2c94aae89d3174e0d9c354830915890d761a28ba50c060dd41b18ac505a62e845d380fd8d5203f21a2c713060d0c2618388e926d224b45c592e1173904360868592860f0c243838309060e1c3c5d2430797422eac1a28b2506ea0c245d38b9f1406214c8a088550f6a215c3db86a911ce238c010954b24265644a53830707e6139c10780db0efa1e4451e434597560c245d38b9f140621543da86a91742552c10f830d97d24de2183c26f10520c1a184c309158a2ea41868bab063a2c94aae89d3228a1dd4525431d86ea0c6e1b1881504fa2104429913e861b0c245628ba9173e1c2c5d2830d164a552442487b70fa62de2188c5310b5d0c3633385572c410c261848bab074e2e9c5cf9369043e2ea45cf8b8b0a6a1a2cb508b7886132ea45cf830914964d9c429871f061a4da45c5430d98122e82184d341164a0dd4169833901160e04abb892117462e9c8eb861f17410c1e18389d280174bd40054307ad062e2a17fc33905fe022a17dc455026909be354826e85ef1fa439087d1293215b40c991fc85eb) (ReplayFast.packedGroup 6 0x3ba088c0e304c903be0e98b9b070604ac59180ef14920dc40e98b9b0e0e2e645cb868b0e1a2e3c088835d036618d45bb843d08624a0c86f8553171904ae0e98b9b0e0e2e645cb870d171e06cc0958a2716ed04460d984a302222e640ee8b8f172e087c345820d164604acb508b76841b04445cc81d31736128c0d9860301de29243c6849f158507760e9870d173504460e9834481df04440778b8a8223074c5cd8b97070a06cca32870d0e0e2ddc5c68b8f088e2e62077c1d317361c1c0e98b9b06b206cc5bb861903a62e6c5cb8b990d16128c1c285610862087c95f96a1172604ac411911f05a604440778ac283a7074c5248b9703ba4d04591838103660dd4a408857101a022c0f581e903fe58a45c941eb86723b1419286bf2aed07760e98a4903ba451459141dd95862e5c35481d3149206cc30b805b06ea2e645ad89d10466183c9bb8b9080230dd400841d383a60b4c0ee8b2306e606cc31a8b970d52520442a8b912b0e2d8a0eec1d304da04020e9cb9703662b0c1bb81d3164618d435494810d22147433b885705d6495c5c895870b45074e0d9955d13a2181415086130d522e5a0e2c6af06e64e6442b87b7101a180c234868b016e58a4b1884e30a3a07ac15283f1147906ce5ca870f172a1c4c066cb8f1732074c3af8b9b019a2c8c18e87f9036503360668b9317322e5c0e9875f17364824429871f0d161aac0e28b8d24860b4489841c58d1611740e29147268a1dec56141d3971e2e5c5ca8b8b03a61a2c06684c9172503365ca80cd09aa1c2c5cd8ac3041a29240ee8b90841b1c3c5cc831d06b62c8a0eec70b17362e5c561870f06ee18942b086a91732016c3038c5b164604ae29681c3248503365ca80cd0e1e2e62066c12b019a2c8c0ee8b9b013e2e343fc84d483bb0334591800102561aec5c8870905a62e3c36d820d031211245c6924302c6510cb4c40cd82562e5c06681d38e162e6a066c6bb00020b540c48b8d03ba112406686a9267a46440ae836f0de6214c8e6825b0a2104ae5c5870b17362e5c26b86d70d5a18a465a8339094a11942318b2306ea1bcc42991410e3e0d2c4e8889b058204ac626828d03a5135e5c58b8d0db62e5c26b8b9b0e122e3c27c92430aae152c10f911089af1a2c97484d58e262e3a0e2d55d13a106ce561809f17190506b42866506ea4cc208ec08b113606cc0a08497023a041c0e28702899f180426744358c0a1aa41ba8a6d0c26017427182a7055210d451e44cf8d520b4c4488a0285bf4514080c0010db24de48f3837b07e60cec120810105bd13262dd93a9241112961bd83f30672022cabb9082893f0ef40d944978d723b12248c103006511e63c4847888eb0fdc87d44418ae6161c2c4858502190b6627c884c81ff03fcb284017802e0b621d7c017075d04be00b812e8847005c23a4421802e1dc21f9c01707e5043600b810c8257005c09543e9802e2d9a068c01701a10f2e00b83ca84d3005c134404d802e013217ec01705f9008e00b802287ab005c46043d1802e259a1e7c01712d10f1e00b89648613005c4ac42b7802e251214cc01712790a3600b878a84fb005c49641c3802e24720cfc0171231064e00b891682c3005c488415f802e2432066c017120d022600b88f480e7005c4754071802e133a037c017107901b600b918e8067005c0194055802e0222029c49721550146872856921bd013e3028490807b10c44214025a8be491200bc0170e26009200bc01700da01cc2204025985e005a00fcc9b10ad005e01e8017004a007c47f86db0e2a23cc380806f00da01c403988d11ac2013c02890e11dc606947d1401f802e0094385801f00de015402880730ab6157429f85130d7e48aa022c421140500f64858025002e1c1c00f85410ab5005e06680170e221c4c4bf4017819a00940cf81930af200f400b87112412215c406805300a2249445d88370d222544536833115761afc3428bf2802f482442b880d2c52208442991cd008a0b949b4871110ca250449295b707aa25442a689612c3e5784b00816102be070c00b40cd804a067c0c9828d019a180c90488550f6a215c3db880d0b0215e42b08045009e0144481868b106e2084b11963110be0f445a192a7056e597a066c025033e064c14685810af20a64038819f0b4e00940c98073051a18d42e38603241221543da88570f6e203435785810af21584022804f00a209f434588212c4658c45a186c32cbe03341e383f10a9a244c4308308878f01140278863122a0f3c184cc0708463a2214cc603241221543da88570f6e203442986af0ac201140278051108a240c46d885d0d162084b119631079e2d0c95386c3019a466a146c71311fd09f64ad854d1295064e012819f032609f42d387050a9e154446741938e1a1b6c01287130af20154028828d12a61534493819308aa21fa146c19f130e1c4c4c0829912864da41464299ab6e249a146c025033e1c4c4c3868b13021aac301861510ce01c42d380730b8e16042bc8561008a013c02888bf051a0cc41c9839d2b7603c4a268fa71ab6114410383d109ba4922146c87518de22541b7837b2b0a234a13ec711131d067e47d871300aa014c03880730b9216da0c9c981131e258c1468942807b1c444c24025804a1c34012803d10e2064cb1088c4832701440278193070611f20c9c3712bde))))) (q (q (q (ReplayFast.packedGroup 6 0x116095804500ba0a343878acf060b089c055912b13b50bce57b912b140d0a363878b2f008b089c055804504a904ae12a822701564da4095828d099e2ebc07780f902dd0a3609593690156089c12a86a9051a0ba618b80ee851b1c3c5d9412b82564da444d83390bda089c376809f0a8246341f4839903d50956454936904aa0a343878b5c851b095411388a901561aa402e92250e1e17849c68b0114220b2c1b08443152e0e0400c853884ab22a42a48227115259fc34f80ab26d2095414683a7178e2bf2146cac9014e275a12ac6170c6a2adc5ac89c70d22075462a863684672d142318ae482df14bc34786a907da113445b82c902de0cc418287cb2c31029e11582cb06c24dd417482f3100a0574087876d031e029c12a42278e0e2f3c25082270e0e2cd2113c12b044e1c1c4f08bb90e2202ac5e2868d02c60ba456a936901de022c226852f01f2043c91342278e0e1c44387812b0156089c119828c85d30b2c9ba822b06c246fa146c68d13c22f7456a81d51712235c1464233813e0c1a113c5410256128c113832d0bce4da41f483992aa62c12113c12b015627845e28ad526ea50bc32140ab899212d4113870f17b21c445e0870704660e94174809f15a2181430b80ab0556281451b8b3f10ae0a84aef4233a28a0e04123870f17b2185c11386d316620aac568833b160a027c1194227899212dc11385de89931c1c5f044b78e0e2f845da812b096e1c445e086530fd259745c244b78e1e2f6450289dd01de4da45e587c515a112d609589dc871b022c56842ef9d6e39241778e9283ff113c52241398d6a1b541c6901f03fe4fc4ada8d9b01ea582c09c9540896305cc0bb849884ef09dc75082711d5d1236090854a848317ec121824105f9054e0a980d0847f14f411f9514890f28e482582f1214111feae8848d08fd0f56360863682a30544afd401782a601cc2058713002e1294385855d074255dc2454017890e1c4c0a9807305860aec1ce83970e1613e41ef88a9002e17dc258401787be054c1ea8017005e12c6258849c895f00bc258401782a612d4257855b24e21b5cab0816b002e57ea243c70f0e26121c0bd83a10a961b5c258839707cd129627984f100e50146028900c86d34c9c1b4449f84560d940b1916106220d443f48659109622ca24bc163272211d68b0884123da0c420a0ca5d10a6450432987e902810a96345945485470a8c152920088d324ec8dd960888cb55dc9c3818688c70dd45a242678dae099a22cc68d127d008e011919c88930fc423a44478706125a1edc455096d069e35983da8097012c0d340498da201221f6c6cf0ba506c60a481b087a3061c2198190877f157444943af95a62ccc33b8a58874b0f44113436d85c24514583435d86ea0ddc51b435993c22b541b08b34869728d4556836713410a6e5708c1881eb19a414d40ab81ea02aa1a2c3830b810cbe3bf832e83bb55dc0ee919e865f0e941f683be861b115427542298452209c41442f78c2a513213dc3710826058c13d86610caa196c33185da85ab17e41d741f18a6607c2168c32504cb4b1c1934227861a03bc1138711132d089e13284a1008a12841328617044e1bbc42991cd176a14bc1689352844f12841328227228a0b54aae8a8d10ae013c5044227a28a14bc250865b0cba185caae91e726f216940ae822710562f9c209837714d10996387826505ee12845ec86a917660c5e226852f02de20c49114265861a099217bc30d01dd0b9e121816923c505569bc86bd02c2055216aca0326ce451454642ab8f220dd44b64293916a4a0c0e98b4884cf1174634801683a71a5c345936915a1067e2a291d4832722f45f841858896165c3598c90830319a4aa6412b8256074c307832d032606140cf818102f61b4c19c82f703ba057c05982b1072e0a048d2808e833f08d4af14193811604aa059c02b004e02cc0c9412baaba0172054d35301dd017602e870704ce2ee40e9805d0e0e099cb418317260619c43378711025618d4291843d15aa067c1b7839307320e5c1f480a906162aec092919f0316057459a8b89045a0b2c3c740a9ab2e02a20cfc1d300ba1c1c133860f2d0609940958711062e4c0c33486710c6a2b54136843d0a4619bc14982ab05aa0b9c1ce826104c64fbc05a94b1046a14a41e5819f07ba49c4445831508b10b9e33886690652467c05442d580ba1c1c133812b0e22074c18b93030cd219bc3388635055610f4291830b05aa0e7419342d586164c0c33886692d06099413683a30436522c173802d2962116457687db065d0aae1cf83a105560c2c19342ab84c24fbc0ba852885270fa42ae839f2b3e31a429281d7109d04ae02e870717c25a0c132805d0e0e074c31a85610a46074c383805d04ce04ac18b860f05aa31b454f82b125320e0418582ab05250b56300886f05a90c5e2a08bb885ab296c88f8bd6851b186431b4267ad0603bc133870700ba2f82133c70700ba074cb41826522aa2e2202ed68303a6099c1328635179618045988375199e0172133c12b03a65a0c022826483a75a0c0e982658e2222a212dd0df162e4032108c21110a108ce16980012aee099c18b830480a7014c7fb420da39617120e9c70f03a5077635f827283a75a0c077870717b2074c5ee836d06ea09ba0e9c70702565574297844d17ba5a14597412bad06) (ReplayFast.packedGroup 6 0x2cbc1b782b506b906b61d28b3104a62cd462d8607165504be2ad807e80c704bc0778253166a0e945989369155e018c595412f874a1a541298b35025e0c1c590929710a61c7c20d935e825f094c59a83a50c2e04bc29685350a662ca4593921d16420fe442b88590f7a1d440d6412f96420e9434a8253025e2cd2129c2530e1a2ca2129cb211662094c183870b165e193459542539662094c3858b2e84a71c341d2868b04a62c9c59492831641094e1d2870b165e094caa8852d09c214fc59480ef0d2a2cc407c96a11641106e29a8b290e1a2cc459a87a1165506b6207854d23260ba40ae81cf146e0d7405e842b035a0f3409286c8839f0e040e743f9a6ce281494b8a3706de073c183412f8c32180c9af884910821edc8919367140a4a5c9048a3706de0c1c0978b2c84a71c34594825301de1c341d2863518aa14d454d884b0e4215ac07c8b3084a71c3431a85ef07f228dc590882504a50fe6590841d04da031431a843d18aa094c05e85531dc1094e1838c550836103c1298a3716621eecac58b2c84a70d1c21e8c55083a09b4062841b0bde02f477085150a3e1be43808e7104a616c4abb8e81262e2bc424c839f010e0fe42d981048937133cb2a425f895e22a20a7c1bb029d095e2758bc482ff2efc5d98531077d053e0bf817307420e640a7850104be544c67a84f90242095c2ae84a906fa126c8f181e718b243244de832106c6269212bc4d3068e4b3c183870b17062f645e4825717a108e65038a110a6208e209dc531093d03662a28190806f04ec01b80d889fb08f497a43e187c23332246ce7f1d8e15a47644021804212321a5c02106950ebe01083ae87a300841e840cd8042033221dc021087513de010875489db00844c944eb80421a62271c021135d137601089ca89af008431e44d580423232009c021002510ce010843284b3008412c433780420cda267c021248513260109418896f008493a44b5804249ea254c0210e2912860108908892700845514487804228ca241c021150511be0108bde88d7008460a446980422dc2231c02114ed110e0108b0288730084554443780422f0a21ac0211805107e0108a98883300845564409804232621f7c02117c50fb601089b8878f00845c343bf80422f6a1dac02114b10eae0108bb6874f008456943a580422cca1cdc02117a90e460108904864300844ef430f8042267a17fc02114010b7601089ea85ab0084509428b8042286a11cc021143d07ae0108bcc83b700844fb415380421a92069c0d32499052e0a58153219a11b4797415388de11ac79a414b951e438a091c02113e1044622d8517144503ee2aa90c880ff0324a008749011e09ac2e095ef1b3e0a2c06180c5030e01fc03e8029040207ac99a80fa8193023c9ea874904d6032408883a302960ce418780fb830e124c23280fb05e6048a088c2bb23490326010808f27aa1c54220818c80df022c037862d0e1617c42ae80c9058255dc04e94b102f2224a064c17f07423132037c1db077a0ce417f8b6507320b04045870b05ba313405280c906fa01bc0a98cf501a101be010823903b605ec246855d00dd032616082dd189a17e419c81db077a0bfc5b2808b0e161834123864902221d8c06480d102f60e44190898b05aa09cc1da85b287231d8c29082e50c6a33ac20f924114e10b7617f808b077a1c2c0bc94b1077d054e0a7815285530b74b1642a790024ac41354145890e16d205bc6410c8e0822048c413267221244208769087101ae3da880d0c1608ac2dc86cb0c2a1aac1c8956926aa02dcb1186c3054e0aa41d580910a0e0fc40a2841900d50cb6196839b1c46092c70c439b84a2093c820432da09e41fc1268e2a862f00842a543098b4a2c244da4305827604fc80442fb93ae273c21889da85b33afc16c42278aa6089a00ac53102c60054420935f0cae19649b1850a85ef05ac1e342f38d7e0bea09cc1392bdd08ee35582f683f308ec0fc40218e220082177c40509f90ba68c9854d02120622141c28325620fba0e7c54d08ba138414c8c69039d007e1bb801f05c5099e356826685730ce416986bd07025832133c6910596120a084c68505ba042418442558066057c674423f8dca1b9c32b86590ba20e6c1a842339dc215a477341898d7e0622113c6b72b3e099a095ca650cd50436afb84ec804b180c01240cf833a0bba055c40b08120432053d08d00bb3abc0ce8fee808b184481580cf1d0d00ee389810c80430e940958021155e0084095805d0e1e00ec5974021825601743878255044e008405580450d3e1524053823306c20e9c4ed837511060502119cacf1596226444e89a50d1a10d2053c021227a089a022c0ab044e1aa412a82e900431c3c022812b04aa089c055805d00422e342a480a715ee2bd42348ad6814f2c9c17980a713b211a44f240a7814e2eba010c12b00ba011401082b9060a1504095805d04aa089c055823f046611a405389e2846708cc4ec423f859602ac11386a90d3e115c11f815d23f2215c42a885324ae1ed48a0955b260a276215cc0ab02560174113803b0dc21ff4891828d92762cf201dc0ab044e1aa48fc885724ae2cac9ba89bc804304ac02e8045155e04ac055822704aa0dd414685a51596185c9c588570f6e12a445594a70042134c27282b9086e0ee401d8a3d12ae228a146c12b159d)) (q (ReplayFast.packedGroup 6 0x100c96780870aee065c3198184832f06ec0b08399029e100c0cb85770aae1c0a0cbc399029e05842018577031e0e7c96780870daa06e4b1a86fd27aa096402c8185820a379a0b0c1bb09f1055617f89c306c626aa09fca7f1542299c0c28a7282670d741ac411d856e44da083c36513990406ad18857095503ce1c186d50672111c14080f281bf14fc5a840dd8fca05dc75f40d3959203bc54d8ace8197048429f800108ae2d04a13833b013e1402058c24d01a5025e1d08b6080df01bc44d4067a706269c363404faaba00f600f89dc806f1f7401b401f807a019c5f0804f060e007c04b87ab0eea2b4416f8b3e809f013c04bc37726ce215c3b98c6108d5013e1bb87ab012e013c5684097813e0fcc5aa9369052e2d22027c04f228d019e01e8aab00ce2104065803d1556025c21c40678872451c5689369020229d46418a36807b181431a83830e1a2f0406e8439020e2b441b380b1109221043de91ed22ae00e451b822b287a019c0ae83110346065c54687e514d20c1c30c8431007a109c06f852d081e549453a41078d720472079c3b30689037635c83830daa18d406e80f30672553c1398ec5147e022c4c58147020e5002079cad106c20d9c07940dd82662b4406e80b1009f013c42440dd82662b4431a80dd01e504ce11481d1113503ce01c846881bb0dc4a1e87930ee6594c23540d783a629d2065d12323da29a451b8c630cba479c333815d28e62a3204bc617002101e63858038807b2f64301803c8073451401c407593fa1124884403987120b6c97f91e706ae0d14170816500f200e41ce8c9f058e0a2403a954104264b34100407987120b6c06e4039a6f2090c8f3816507121c3417080330bf60d5c1a286670daa00e40bb817b02fa0e8c19f80790442041caa083b7091e0f4203cc38905c20b6c35c8931062e055424280ca80734de412191e702ca0e2438682e1006617ec1ab834505b6199c16f92ff0d721b5401c80d700f20a2403a83a3262605240b981b90362041caa08689076e0ee431c85b3169e4fcc04b8013017a03cc304830915962b6426e838715b503ce19182750535025e0a28609221901e601c80d726f2090c8f3816507121c3417080330bf60d5c1a282db0cce0b7c97f86b90daa0cf419f839f00f254143e48315020e55047c583b72266025c2679036812f1dbc1cf8315040a550402384670406240421e80c7203a025c8178f011fa2400409f80af85e2354a04bc315073e02bc00987410fdd01e61cf833f26f2090c8f3816507121c3417080330bf60d5c1a282db0cce1ae4498847100f203cc0998161019649c404b92cc82670a8c45440cb8d720b6c1c482e11262090c0198357068a058406540f38d720b6c1c4870d05c224c49bc824323ce05940198357068a199c97f84c90472058400280ca81af479c0b283890e1a0b841ab834505b6199c16f937925fe1ae41a086d5036a094c19f839f0ede035c73c8e7d1cea11fca82824b1c76090407982f102660da2129c357068a0e24144807507465414989817502e63af47728eab1d6a233472384c908ce50320dad3790486479c0b283890e1a0b8401985fb06ae0d1416d866705be4bfc35c84d301ae0a2403a83a3262605240ba81b9020e550446683b70c7216cc5a793f305f63b8a06bc24307120b840198357068a0b7c16d86b9073e1dbc73f8e791cfa3a1473a824b09920584057893101970f842ab40af862a02fc0094039a6f2090c8f3816507120b8401985fb06ae0d140d783a3067a0cfc129803900f20494a828131062a041caa08f8b076e44cc7588389035e0e8c19e80cb033a02bc844403985b6199c1c4870d25fe0cfc19e91e702ca0d5c1a2937901ae00e40ce8199015e09c40da88a909920a8e26b82a109ed06d6121838905c200cc2fd82db0d7205840da4271812e55047c741b58daa0edc177813d21cd02be1c4870d06ae0d1433381430aca06d43ab923b04e22cdc057427187d60fdc1f883f50b9243847ca90d9097e434201cc0d705b6199c16f83890e1a0b8497f876f067e0d5c1a291e702ca4de41388ebb1d1e00e4125820b099208e40028ec9028615944ec8bc1036a266443b87570eb2186c151880f07ee0e3a138c38905c21ae4376819b04e20904a8283150c7e004a120c2db07121ae436a89311cc24b3c2818097027a0902138c0d705c21dbc121803305b60d0426981430aca2f044548997036a05843a987570eca48ec1bc8271055a24c472c8e5107c200e4125820b13f621dc26d872a855b04c418a954109463a641f884e884a726dc0988315020e55047c583b722663bac0ce90ea835b05b418b40dd89fa4ac41af406384a62cd403183a516621a2c3548b2b0c0e06b2031c253166a0e94598868b0d52018c36582ad060e0ad45968b2b0b2a0fe407788dd155e0d9c4de911f146e18949b780dd184d0fe6354844b22f61e0c1b5883105920dbc1bb87c7095a28da15ac253166a25e459042ad96622c841298b35074a1aa4631885724ae188c031809f155e1a2c61382eb2b522caa031cb2700c603bc22683a50a66094c1568b3480c7094c59a8b31074a0ad434586a900c626f430581ada8da188c5904063964e0e940318b2f0e262ca429881ac856b0ad45938063165e0e94298871316510ad61d29369155e0d9c4de81ad835a4da41298b3500c6) (q (ReplayFast.packedGroup 6 0xbe5678b2f177e0b2c5d981cf2ba629540ae802e808b1c345df403593b616ac5e4403192920d8c1b289b4805f206c3548bd88057113c3568048804f11dc2944023a5760a9a00ed0031d82067485b40178d6e1c0c2f885e100fe500400b801d00460a3c8cb817d0801008e01184f309e20e8c131821b016a015200ed6210e1a009c9848a1d115200ac16c807f002e1adc00e8095280205c426281030cbd00ae03f817d002d009e386807f002e22a400e96570c4205f4426401d812a118401840178d6e1c0c3199401013a06fc1ce898b002e1a141934017a8021adc381809d037e00740158029005e0afc03f870d002e28741ca84d10e1a01fc013816902d6097c18b8d98802f1c3445486b7002e05ac18b402f857a1adc36a802303c600040ab82f9150d007635b8703013a0af40df85ef0be201fc00e802f08aa132c081803505c207b201ad2a902e100be36a807f0d6e1c0c04e81bf057a054c0de8031026a0b4c9f1401d8daa01fc35b8703013a0e7415e81bf0bde008c0a981bd006204d40e4801d029a00ba018c68508ba4bfc0b8402f8d6e1c0c31994011bcd008e27984f1011100760af82bd057e022440892710922134200bc0070742213426380ed22e10026081810b0ac60c940c09438800f0e5c00e864f00121c4c45480070dda0b0415d82c507421d3401789330046005c2ad884c805f007400487130cce0c5a00ec64f00121c4c45480070dda0b0415d82c5072e0e8400e844501d600bc21983d107d2005c0b3845b09da027c2ad402f8576001c1ae801d0c9e002438988a9005e02dc3238641073a0b0415d83970742096c028831709f2146428d8137048a072c07a885a803b0e5c1d0807f0c9e002438988a905820b141d0801d062e133c31589330062063400b864700690076004871305820aec162839707421b5c320864703c208941e8818d0a2607741f3400780120aec1cb83a1003a1c2c38988a909d6001c18b96a502c21cc201ac5e50449001e32382c10c820b1436b822508ba00241cb82bb0742001c01a8186800f191c16282bb0dae030c3208009072e1c2c45484eb0742011409b80070a361cc2022c16b02da191c1608641058a1b5c112864b0c9e0e7400488a90e160aec1d083fb06b2044400b83d1219100d60ee809680630b041d093c30089007638580090e2613e445482bb072e0e841f4805f062e1b5c32786410c8e07842ae80511dce0674818400985760b0c1cb800900620f7c00e839d093900761ce83970e26192c1d0947700620074004870b094a0b0415d82c5006a0634a58808f098610348ca95270ab500d629f812e8063007400484a508aa0b0416182c5072e0e84039803104f2051c55f8641030e579401583c5013100c603982c3058a00c4036801d072e0aec1d0895d030d00c600483a10901007615d82c5256e0e740648713072e002438584a502420b0415d83a128ee00740b6816b0a7e00c4088813302cd00c61cb864b0c820e8455f947705820aec271900500621304003824503960734193403183a60674760401d872e19041d08abf01921c4c004870b02420b0400e855b00620b840b2816900660f741ed80728063138c0f3882c803b1c4c385855b072e192c32083a1157e51dc0648009094a048423382c105862134017805302f605f405b8d17014604dc6578035006201945718aef02060e8400e839714460b0415d80a100ee0b841768117009624d43a194870e6e1e9c839906f1c42035483b40c98e16193c38980c900121294325871308aa047c039840d092a0f0c3fb82f703110326064855b0a2e0b0416283a11201032600484a508aa1afc2634065a59605ec93940458a4e0632004c39702420024385842305820aec1d0804500ca0324075855d105a04cc23e40c9874200241cb870b0846037c0644065829a0652022c2c3072e0e741b694ff23cd002638581b50a7e1514090846705820e5c0048073023e056c1708f850ab206c415d8397074205841ce864f0c96011487680651e060674724406580ca49b46c580e51fed0196067806483630aec1cb83a102c20e74327864b00a6288c03b805105da03940d88d8a82b70024039811f036a14fc2a281210ab2193c15d839707420584160833f157e056c32081d303ce04cc51141e789c6023c6d3826883a7014427190b680130b041d0808500120656098819508c90026325864f073a0b04090926707d606d42a2846705760b0c1cb83a103a60584416800906da138a004c161008a0024290805303ce01dc0bd826a83cf0bb46a987451b1503262aa80c883a706d429f85450aa906d61d0870b0e2603420d8c19d0465048616082c3073a048416b9314832f070c0b68c8f079d063e31a8976830b0bb423680e48163082c05840d581aa1ffa0c1c63509510586958807e82ab28149c58bd8829f10c41e3410583e611ba07dc185037613e40b081bb09520ff420184070816021c0b08399029e06ec1d0839f09a606bc33e837d032e549c8f1855901f6060c9ea85772452551408287ae81f7063caf4852d0602079c62c80fb06b210ec27181550d6207fa0cbc4030732053c1cf819682c306143858160830b06ec9fa416182c20e640a7839f080606140cbc17703ae1bc20c2c161030a121429f81bb07324b3c04386d5073e1ae41248318830b0e7c1cc814f02c2) (ReplayFast.packedGroup 6 0x42e23f8190821343a477481a51f5103d6123817503be316200dc475003503ae34a8a9b0f9e2fda072c3ad0999037e0448c4680e7507c2e786030c0a0b74159830e80cf18d403940398c6a00e2011c63500cd005e31a8016800f001c01140d78c6a0f62037c06f00450356602802281a718d409140ab8c6a02aa068c6350271000e31a8002819f18d422040cd8c6a2902064c37d004502eeaf48022816f18d464f40a38c6a0b1a050c80b0045027631a87c081370f7c01140998e16008a04bc6352265025640c8022812318d42e3408f8c5a008a044c60d004501c631a85be80cb1c4c011404d8d161a5c568403181de27541908533118e278200fc71300460544198808900e20644a58893326f217ec040816502da0b9c1708079050e15e408e86bf0d120244026808f00ca007c01889e88123573418a86fb04a9023e269804d0d524cb4047404d814e0074350834b009a07d2047ca03004502264808071835a1c4c220406da3ce01c401c802300da296c52b84fb14a101c69bc806d000e1c4c1d1870b02ca10842fd835500ee001c38983a302b20b841738071006649c428086d901121afc09e408982b20b841738071006649c428082fd04aa0c7c25c893080ef0b8411b876f011e01dc0bc8088811f0b8411b876f02fa02262ad8c59132901de068855b061901b621082e705c206ec0dc81b700da1c2c8f3815d02ca05dc0b9817500660ccc0f2839f26f20d5403b89f509320eb41e1801300aa05142de8487146a28ac51781c7077501de2fd839f05c21b6407d82f30912060425d82fc80e701cc4209123004600e452b8077140629e203bc0731082448c52b8089007201da044c03915221aa46318a5e80ef59ec52d40738046180c9af941b142a035a036c0390951019600f899c80c310c4213405f89be05ba02dc531092d014e1ba814080a30f24030404dac8a0fba025c45f07c10126084804c806309b427a402380962f7402480310a0a008c386817e804700c40b18023077e08fc42091ed22ae0d3c188870d1801008e01181b3077e01241b19369159d01260248bdd00970efc0329369009655748a28bd90d52016c518899b06ce0144029405b877e012c032955d26d22b3c3ba89da8097018c03293690095014e1df860b162a51b2018c0311766019404f86670a7e00d4029404b877e0c74567403587063afa018cbb300460efc01a8bd90e1a012c3338031188229cc5a3837527160c6c57382d3057230e430f8c348063199c02583bf17b21a2c036936900ee214c38f805b0062017c9ab81bb00e60e0415883a30662309a02dc6a9077e1a2c37185cb077e2b3c02d8b2e80ef2f649c58375051901ce311861d181901b63868bdc80cf0e0480f93f12b6a173449083ff2aee0f8a028c6230c3a0142025c04b00cb008c0d9404b84da1c341df8bd9084223bc9b48bdd0d524e64429914100c602ec5674035977e012c9b48acf060e199c597806507062f6426c83bf06c600d421e8a550ae20dc485990b50ace03ec7fd403580ca22341df933b006a5082032c04b0842014e5678bdd077e0c74597404b80460332017c3650e51008e017802317b900be02583bf005e1fe418e837500a62104891815480bf0efc018911f26ad014e01783bf0a6a1584233941d25ee172c8f588550f52034c1df802f0a6a1a5419c85ed021e2fdc628809f18d5012e0178023077e14d4031955d05be012c58c8a21267221048f6819723ce59a463a404baaba0efc01785350d2a012c1bb805317a24824429871f268a45144cd405380960ddc01783bf2aba0d6c4cd860b032e479c3d98a8a8097012c420912326ce48248f4805180a22f42025c02f077e557429a8695283a4d142e5969723ce05b4503402397b21b5401180490706017c0298295159e0efc0258bb280a7017c011804907061adc1df802f0a6a4c34079806500a64aec0b04065877e58ec0258a3080bf008c0248383077e00bc29a8553013e5a6c3f292b114aa014e1df857106e2479456e402388ce00bc2b084f9007203e435c838300a64c34a0090e500be28dc59e80232cd9017e1df802f0ac203e429a869508ce1b2c1b88a7f14ce2a8409f844b05920d0c0d386e480a7119c017856109f2012418386b900720efc01785350d2a01143e6871f17ee4e44087836301162b3a024c03900c50116356856101f21f543f9883323be15ac2b686c7024a066421681af03360cc40d0848d21c60ca404d851728fd00be029804517ba017c01783bf14c60efc57b8049063a2d4a024c3bf2aba4de4503823d0091014e169804517ba017c358802f077e0b7c5ec92e116a60dd437988550f521ed4b398066805f065c597804517ba017c3588bbf037601145ee8375005e0efc18d86f310a62df44ed8acf14aa0e0419c8bee805f014c02f804517ba0efc1bb82e310a645049b5822d170601145ee837705c6215c3b98625017a09fc0f4802f077e2b3c1de82d306720cac5e48bd90d7a25c45e8405f805e0c1a029cbbf04fa2cba028c35b14cd00be022802f013e2ecc5ec83bf2cf62f72017c045077e00bc299844d00a2014c58c4051889a0efc299804500960144029d2fb17b101461df8b6f2aba45145108aa70122304a025c16303e20d8c16585d10b9e0d4490f95c2805f01145ee83bf005e065caae914515ee281c024c7751515)))) (q (q (ReplayFast.packedGroup 6 0xdecaae800900f2199c9bc817d02f60b84018805d25ea007482c8e311e6e094417889ad07da26ec37a89908027451403c86670ab60dec16f955d05c200c49bc800904b622a497a806d20b23b3405e8bfd15b207544f3400986de00a400480790076007c0098110803f4de412185fb23ce0dbc17082db2aba00a48a2810300821afc0308255003e0e7401e406186de0b849bc824323ce040c01983ad00c1007e1b79145005255748f3804105c2040c9bc824307460c5400f803b001201e40af811d00660b7c2fd83b7063e054c333827700ed010602087c900cd01869bc836f06ae00a4004807900c2060c00380c90746088c20283150419019e00383a280c30dbc17093790486479c0818033076217ec16d802900121b640fe8ca5009208643bc83a280931b64334804880bb01e4009404980b2064424781ac8077479c8a292b080631dbc7c283a28053002400f91e702ee06dc33382df2aba4514a3a82db06de0b841cf83a1005200c426a810880630dbc1cf82db23ce06dc16880790012060c9bc81b907424e1c018805501362d3a018c087042e10fc064402982ea03d462c918d04ca084200fc667001200a2009c6670ab500260dd8065001200c48a2836f00f201fc00f803b0b420444aae82e102d2010416d82df00261afc0af803d0d12131c198839d079a0174027815301e201b41bb89ee803f007c1b78031022245140b0401faaba0dbc018807f00124514a7f82db097a0b7c27782e1003e00f2004c36f05c200240189145073e01fc0b4804902221f24081831506ae1e02024c36f02c100260dd836f00120b6cb24400986de0194aae91450746028c05b80cf00621b640fb8d7105b61af48f3818f001203b416f810b0b2500c68a2836f0db206ec03280cf0af2557416d91e726f20b9c0b282e106ae17ec01980490d7e057c025812d2a820edc02c819100621e04af28315074500c602486bf06de0b8416d81bb228a00c401eca6b074500c61b791450af20b6c17082e723ce059401980490096004c344807900ca1fec958815d019e070c16f955d06620e7418a80610b4a00f40188067047601c41bb812b16260d9c2044071a28a294a033c1c30542309c8a28079083200b403340618af215f48f3816500920dbc8a282db05c20b9c019804b025a55049bc85fb02be0edc032833d012e01d495881bb05be0e7422883150db21afc02c856108ce01b402880bf033a540c75182071d61016610181dc80971afc02589308093019406781c300f2157a020c7c9270e02dc1d1402dac8a03ba014c0790ab500661ba91f71672214c332937080270dec08e40038a9a06ec00986bf013e14ec14c84e12b3e17ec2f780650032067c277945d27f2000cad04019802614ec0a982e8802701940098019053200a4016957f02220dbc449816d0a7617642168041015a1c343fd839707260124141882d1efe083c0c280e902f2175c127805900c2098405296750551018601e807306b101661818b3b03a200f41ea89d88083162c016c53b2b3e164ca8e8019053200a400980c5022201941c98049091602ac016808312ea0242016d2a10bde189c03840198a76006414c80290182038c2c98287254217bc1c081f88033004c1c0811080270a6401681312b8a01f429d80850b263814032400da6d222a2005c0ef043a0e9a002c0a90e1a00e41e3816326d2041425a8005001618cc1c2888d04da186420984b700e200642d28fb7001a4ad422184e300820b52006c81f103a46d48e68813082e1444118822b08a60a2c006962880171c341e381170c32104c00587b900c210da005c163239a45041a7847300250016054800b0e1a00e41e381630c32104c08284c51a7e0164061800502460f342599197006602e4215811b0f7212648e6852d069d016601c84c5001602a41e38163082604140618005070a12cc261919707ca02041ff92a309620852002c0391a7e131408280a9078e104c0b1800b01861adc30c84b50daa04943198385000a1334b54826900b217a42ff947b053a0a7c0f484b72c0a207c40e91b5102658a4115828a824b1adc091803302060014266412382461b5437e8208824717fc13d83b4822f02f41da40c38d6e00e498680c3098a4ac408b8005051d045e35b930d0e1a0f349fc80b91dc210c421b40c388aa1c3435b8005098e0f3405c8e73018603140408ae8817302f408b849308621aac212400b8e1a155c3a383c702c61c342ab86d5024657bc05c837104f602f47e385ff1ce61bfc00541238e1a155caf783c70e1a155c01c86d501724ac41b8827b071602f42ff81af1d9a1bfc13480710915048698f87bf26c902e62418679092502a6386811f020a22a40548121115204148aa84cf086218642098163069e1f9c3f591ed0f7a48643f8931f00c215bc23180b9033a01640ed95990cc60d4a090c8a9078e02a60b18531142a21048f680a8823f0eac3868105171a03e44548b8d0a6a2a6c425872105ea15aa082c34908de00e40828b55167e180c149410588de180c082853102c6283400d836315a24da45f5811f250504165fc810508de180c091846f0c060d8c5689369171a048454d41238dce048642487b72569047e34582848223044423e4117883e02f421a40e58d7e0214279811f025a12640729316822321cc58d40038616000a012c6150049) (ReplayFast.packedGroup 6 0x1ec5de8023149d007623388a90d2a003c04c85351536212c3909153060e1adc22e8553261a31a400e96a12a6a031407c8ee1017a295a00ec00f01322a6c425872122a60c1c35b8553261a180c03180f315821e3452340198c062832008c0090032007c9b480ef003a019430b806306ea5a5c44d81d10022009c001809310ae495c01495a9179500a600f936901de007400c80650c2e018c1ba9697004e000c183801114c2024a013c06306ea006400e801f00ca180c1698bb501fa2eba00fc06300320c7400e81bb0022018c00c8ad11452227444c86a9045a0dcc5f888570ee6009c00f8ac70dae019429d8603038a2b0456680bd26561af441a81e908ee00a40c9815d031614a4021919f0cde1a1407f832a8053198c16682cf020207bc20884150e39007e031801114522fc44299141239a007a013c063002228a45f888532282473400e8003158e007e2398ac08023018c1ba801d00320c740328617140a004442b88550f6e1ed400c8603070200740dd801f0672070414f8056803f180c1c0804d134a2b4488f8bf51599007603183750032018c18d8029003a2b245688acd2716215c42a9257101a1ed400f8467004e139c5658607104256040d592c1065e1e12013c01d0032018c18d8029159a2b449c588550f6a1164565401d803a0c1c0318019013e4da407788a9099e009a014c01f26d21bb40c1801900c60c6c00e830715a24e2c4298b7d134a007c050809b005214b40728055016a028405d8095046a078a014c01900c60c6c9c588530e3e4bdc565401f803a0c1c07788a9003e0064077853500c6027c013c02700a62ed2013c6a918b64b840ec401f8032018c18d826f15a10076358806300321bcc18d88550f520074077869511520c4c29a8bf7054a043c1c6401d8032018c18d801d26d22b0200ec06300320c6c006801900c60c6caf688590e42214c38f88550fae1ea4358801d01de1a5429a8c0923be454c8ac81a917ee049c094842f07a60f0200ed3690032018c18d95ed10aa1ed4568804d0b7500360068ac8803300741d3800900c6007c2378019070244ac06a83208033009c42a87b510ae1dcc92b801d074e007c23786910d52006421b800900c612841c883b5075e0dcc11683a9078e4cac05e88350d8a1b0c0f58207066a0bac27285a32442173c06d82b2804f11bc49d83c6803f00643768182803b4da40778019086e11bc02f83ab013e0c1c16f806306ea0daa00cc06508de00641838a0310aa1ed400f83b5004e00741d3402780320c1c50188532282215c406800900c60dd4358826702260eac0ae853b03760f1c086818b017a20dcabb8835073607a435e839308f6009a00fc46f00320c1c50188550f6a215c40686170012018c00e83a705560c841e38837223e0e6a00ed36922f603ba00cc003078e00641d3856100120eac20984a10722018c19b82cb06ea129c9b68853082e5784288834f2282114c29b882f0fda08bc1188718803300648a2806300060eac19b941301de4db4af083c680330ed416f8063045a000c1d5846f066e1aa400c83c68027053c21b400f8132004c007852d1ad20e0c00e86b9013210c41e38a15108e1ed438f803905222e0431794011ee607ec02280cc803b14fc0774013813222a4009936906fd004e04c8039186610dc30182e50f1a33044468ce1055e0382007c09908620f1c00780ef26d20dfc34b8013013210c41e3860311b2235400780ef007230cc17282cb2a920d8c3c68849108e2104660888d004635a44e7806b1701004e04c8431078e180c00780ef08ae00e46198ebf044e154c1b7837f0a4a01340ae92d2801f026401c8c3308ce0074007845d044e154c1bf85250d3a05740098431078e180c969400f88ce003a00ec36f1d7e003e4548099068e10c406680ef078e2a6c29a8695108e03ac3d4810f03520ee41c1814b07061ae421883c715361c7c29a80391866003caf780451ad1004e1bf82cb171e10dc069869d273900268f3801306f6002417081bb02ca0b9c019937905b64bac3338079003a15e4025855e803b4bd4088400982ca199c1bd800900f2060c003801f02e606dc0bb801d073e03ec2ac90b704ba3cdc846940d214d007e03c801306f64de4333855b09fa0442009c103002605240eb801d85be05ccaae817507420dec00481bb0cce0b9c0dc937902ee0b84019801d007e0cb400f84f10786126200fc2df06f60b6caae800900f20f2c02a82d1053607dc0f489bb0e3626ca00ec37b001201e424d401382060b7c1bd82db2aba1b64009801d25d60b840329379008217ec12186bf02be00cc00f8029233e033c0c84029833e03642618059076d007eaae817902fa240400993790486040c1bd955d05b64bac020817925ea0b8408e84a305be00c41ab8065003a158400480c701ce0e8c18a8781013a054c233819f00da13bc261812b00a201a403a8305003e03dc057926a803f3f9c843803721110076216801305be0dec16d955d001201e497582e100ca00c400e80d7065a276402794a713c10076aae864480275574009864506f60b840819379048600cc004955d002605b42fd91450082057c0fe86bf023a0b7c01885a105b601e40248c2504aa0edc2ad803d063e433c80690591d9a38c487283cb008e02340a183f501da02c40534013802614b48a2815d05be)) (q (ReplayFast.packedGroup 4 0x447c5fa8bd6800f000c00380ef00220c1c165836305ca1b2c5f084790d5a211c3cf8bce800f00445c48003060e14ec1b18be10d3601ec4248a5b101a008c41b8bd68003002400681830022018c000825726d22b5400389e1002a451a003c0110112001c52d808f0702311a003c01104ae4da456a83712b0a181c5e74001802200045dc806300222f840038ad50ae2296c04783810032037c4f0401980221a2c1b186e5002b16ac5e7400780222f1404f80cb01160c1c03780ef043e043c4f08115089600ba000c00700222f14031850502c604ec29889e101122f8402d836315aa000405992ef011601bc169811900421afc0af813502e234aa006c00900c6007c0b1801d0132003409d8531002a006400d80ef06c64da44d2888d145100360b1810511520034345936900f60b2c0838a4f111a275a00fc01d00c602645d682f5023e04149b48ac706c601ec0128a4d01a22ec200ec0630132003c00e80ef26d214fca9a8027060e0d1c00f83830062136486d8371006600a45144033804e0c1c26c8099068e54d49b4800f111a314c85d4031a6d201341838b8515a21864165954900f621244208a570f7a455c446802313ba2f4c083943d07ae068c214402986c642ea013c53f0069007e0318099003a03bc9b48ac906c614fc0078bc1004a) (q (ReplayFast.packedGroup 3 0x441f780990002000c21b801107de0e0c23780050756003c00383071ee603742a980270c5e005c077839b0b4a21ba003c00300020f1c23784370c9a07aa002c01100020fbc03c8063000a0c1c1a38001000610dc23784d90a0a00441f780132a6a02a46e9936900560e9a002c505000200441f7846f00f2018c00184370daa0f1c009915500160b2c090800501a20ed2001c01100021c341f7400180120004386800700222b545f0889b26d207445e780ef002248e4ad4802d24ae000c41c917b060d001e03280630c060b2c34b8363037600440038bb902c62f8434d807b020e0d34424884714b627841b787b70f6a) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32612 : (runProg 6 (evenMask 217) (s32612,get4 s32612 0) p32612).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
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
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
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
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h38 h47 h52 h64 h78 h91 h94 h96 h102 h103 h114 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s32612 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3778,(R Z7449 u94 94),(R u1 Z4 1)⟩,⟨Z966,Z5163,Z966,Z966⟩,⟨(R u68 Z1857 68),(R Z5734 u103 103),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2754 53),(R Z6729 u52 52),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z170 68),Z4175,(R Z7646 u94 94),(R u68 Z170 68)⟩,⟨Z1156,(R Z5282 u124 124),Z1156,Z1156⟩,⟨Z2171,Z5845,Z2171,Z2171⟩,⟨(R u121 Z2942 121),Z6940,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4502 u38 38) u102 102) u124 124),(R Z7827 u47 47),(R u65 Z422 65)⟩,⟨(R Z1335 u94 94),Z5399,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R Z2293 u124 124),(R Z6160 u47 47),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u128 Z3247 128),Z7078,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R u78 Z691 78),Z4720,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u96 (R u91 Z1584 91) 96),(R (R (R Z5658 u38 38) u102 102) u103 103),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨(R u128 Z2490 128),(R Z6482 u47 47),(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3563,(R Z7249 u94 94),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3829,Z7470,(R u65 Z25 65)⟩,⟨(R u68 Z1015 68),Z5189,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1978,Z5759,Z1978,Z1978⟩,⟨(R u53 Z2819 53),(R Z6815 u47 47),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z218 65),Z4274,(R Z7693 u94 94),(R u65 Z218 65)⟩,⟨Z1186,Z5303,Z1186,Z1186⟩,⟨Z2188,Z5958,Z2188,Z2188⟩,⟨(R u121 Z2979 121),(R Z6968 u47 47),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 Z485 78),(R (R Z4542 u103 103) u124 124),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u91 Z1385 91),(R (R (R Z5521 u38 38) u102 102) u103 103),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2339,Z6258,Z2339,Z2339⟩,⟨Z3337,Z7124,Z3337,Z3337⟩⟩,⟨⟨(R u15 Z717 15),Z5072,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R (R Z5674 u38 38) u102 102) u114 114),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R Z2581 u52 52),(R Z6550 u94 94),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3620,(R Z7280 u47 47),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3873,Z7503,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1067 117),Z5231,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R Z2079 u102 102) u103 103),Z5785,(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨(R u128 Z2894 128),Z6892,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R Z4374 u38 38) u102 102),(R (R Z7757 u52 52) u94 94),(R (R Z329 u79 79) u103 103)⟩,⟨(R u96 Z1223 96),(R (R (R Z5352 u38 38) u102 102) u103 103),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2232,(R Z6020 u47 47),Z2232,Z2232⟩,⟨Z3068,(R (R Z6998 u47 47) u94 94),Z3068,Z3068⟩⟩,⟨⟨(R u4 Z563 4),Z4584,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1447,(R Z5540 u103 103),Z1447,Z1447⟩,⟨(R u78 Z2384 78),Z6322,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3415,(R Z7164 u47 47),Z3415,Z3415⟩⟩,⟨⟨(R u1 Z823 1),Z5105,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1735 u38 38),(R (R (R Z5690 u38 38) u102 102) u124 124),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R Z2714 u114 114) u124 124),(R Z6618 u47 47),(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩,⟨Z3689,(R (R Z7359 u47 47) u94 94),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3938,(R Z7568 u94 94),(R u4 Z153 4)⟩,⟨(R Z1123 u94 94),(R Z5261 u103 103),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2125 121),Z5818,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2926 57),Z6912,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4476 u38 38) u102 102),(R Z7785 u52 52),(R u68 Z366 68)⟩,⟨(R u121 Z1279 121),Z5373,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2256,(R Z6092 u47 47),Z2256,Z2256⟩,⟨(R Z3179 u64 64),(R Z7024 u47 47),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u15 Z614 15),Z4644,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1505,Z5571,Z1505,Z1505⟩,⟨Z2454,Z6386,Z2454,Z2454⟩,⟨Z3493,(R Z7199 u47 47),Z3493,Z3493⟩⟩,⟨⟨(R Z913 u114 114),(R (R Z5137 u38 38) u102 102),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1805,(R (R (R Z5706 u38 38) u102 102) u124 124),Z1805,Z1805⟩,⟨(R u117 Z2737 117),Z6674,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3733,(R Z7420 u47 47),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3786,Z7456,(R u1 Z10 1)⟩,⟨(R u4 Z978 4),(R Z5169 u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1863 68),(R (R Z5739 u103 103) u114 114),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2760 53),Z6779,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z174 68),Z4186,Z7655,(R u68 Z174 68)⟩,⟨Z1163,Z5287,Z1163,Z1163⟩,⟨Z2176,(R Z5853 u114 114),Z2176,Z2176⟩,⟨Z2946,(R Z6944 u52 52),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4507 u38 38) u102 102),(R Z7835 u52 52),(R u65 Z430 65)⟩,⟨(R Z1339 u94 94),(R Z5404 u114 114),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2316 u47 47),Z6186,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u128 Z3298 128),Z7086,(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩,⟨⟨(R u78 Z700 78),Z4729,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u91 Z1592 91),(R (R (R Z5662 u38 38) u102 102) u103 103),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u128 Z2496 128),Z6498,(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3585,(R (R Z7254 u47 47) u94 94),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3833,Z7475,(R u65 Z29 65)⟩,⟨(R u53 Z1027 53),(R (R Z5196 u38 38) u102 102),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z2002 u47 47),(R Z5765 u124 124),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u117 Z2833 117),(R Z6827 u52 52),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z249 u14 14),Z4287,(R Z7703 u52 52),(R Z249 u14 14)⟩,⟨Z1198,(R Z5310 u124 124),Z1198,Z1198⟩,⟨(R Z2210 u47 47),Z5972,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z3000 57),Z6976,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u15 Z506 15),Z4556,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R u91 Z1390 91),(R (R Z5525 u38 38) u102 102),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2346,Z6278,Z2346,Z2346⟩,⟨Z3352,(R Z7133 u94 94),Z3352,Z3352⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),Z5078,(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨(R u1 Z1668 1),(R (R Z5678 u38 38) u102 102),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2634 u52 52),(R (R Z6562 u52 52) u94 94),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3641,(R Z7287 u47 47),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3877,Z7516,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1078,(R (R Z5248 u38 38) u102 102),Z1078,Z1078⟩,⟨Z2083,(R Z5796 u114 114),Z2083,Z2083⟩,⟨(R u128 Z2902 128),(R Z6898 u47 47),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4398 u114 114),(R (R (R Z7766 u47 47) u52 52) u94 94),(R u4 Z335 4)⟩,⟨Z1235,(R (R Z5356 u38 38) u102 102),Z1235,Z1235⟩,⟨Z2237,Z6038,Z2237,Z2237⟩,⟨(R (R Z3078 u52 52) u64 64),Z7004,(R (R Z3078 u52 52) u64 64),(R (R Z3078 u52 52) u64 64)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4610 u124 124),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1453,(R Z5548 u124 124),Z1453,Z1453⟩,⟨(R u78 Z2393 78),Z6334,(R u78 Z2393 78),(R u78 Z2393 78)⟩,⟨Z3422,Z7177,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z845 65),Z5111,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1763 u102 102) u114 114),(R (R (R Z5694 u38 38) u102 102) u114 114),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R (R Z2718 u114 114) u124 124),Z6634,(R (R Z2718 u114 114) u124 124),(R (R Z2718 u114 114) u124 124)⟩,⟨Z3696,(R Z7392 u47 47),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4126,(R Z7586 u52 52),(R u4 Z157 4)⟩,⟨(R Z1127 u94 94),(R (R Z5265 u103 103) u124 124),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2138,Z5822,Z2138,Z2138⟩,⟨(R u121 Z2930 121),Z6917,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4480 u38 38) u102 102),(R Z7791 u47 47),(R u68 Z373 68)⟩,⟨Z1291,(R Z5379 u124 124),Z1291,Z1291⟩,⟨Z2264,Z6112,Z2264,Z2264⟩,⟨Z3183,(R Z7031 u47 47),Z3183,Z3183⟩⟩,⟨⟨(R u78 Z633 78),(R Z4662 u124 124),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5575 u114 114),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2472,Z6422,Z2472,Z2472⟩,⟨Z3501,(R Z7213 u52 52),Z3501,Z3501⟩⟩,⟨⟨Z917,(R (R Z5145 u103 103) u124 124),Z917,Z917⟩,⟨(R Z1817 u103 103),(R Z5713 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2741 117),(R Z6682 u52 52),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3739,Z7428,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3801,Z7461,(R u1 Z14 1)⟩,⟨(R u68 Z999 68),Z5174,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1883 53),(R Z5748 u103 103),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R (R Z2805 u102 102) u114 114),Z6788,(R (R Z2805 u102 102) u114 114),(R (R Z2805 u102 102) u114 114)⟩⟩,⟨⟨(R u1 Z193 1),Z4228,Z7673,(R u1 Z193 1)⟩,⟨Z1174,Z5291,Z1174,Z1174⟩,⟨Z2180,(R Z5859 u114 114),Z2180,Z2180⟩,⟨(R u57 Z2950 57),Z6953,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4514 u103 103),(R Z7843 u47 47),(R Z461 u14 14)⟩,⟨(R u91 Z1372 91),Z5410,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2321 u47 47),Z6210,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u128 (R u96 Z3306 96) 128),Z7095,(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z5057,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u96 Z1638 96),(R (R (R Z5666 u38 38) u102 102) u114 114),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u128 Z2500 128),Z6518,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3593,Z7261,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3858,(R Z7480 u47 47),(R u65 Z33 65)⟩,⟨(R u53 Z1043 53),Z5204,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2038,Z5772,Z2038,Z2038⟩,⟨(R u117 Z2845 117),(R Z6853 u47 47),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u78 Z256 78),Z4295,(R Z7728 u52 52),(R u78 Z256 78)⟩,⟨(R u96 Z1210 96),(R Z5329 u103 103),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2219,(R Z5990 u94 94),Z2219,Z2219⟩,⟨(R u57 Z3011 57),(R Z6980 u52 52),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4566 u114 114),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1394,(R (R (R Z5529 u38 38) u102 102) u124 124),Z1394,Z1394⟩,⟨Z2351,(R Z6286 u52 52),Z2351,Z2351⟩,⟨Z3359,Z7139,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z765 15),(R Z5082 u114 114),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u65 Z1694 65),(R (R Z5682 u38 38) u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2658,Z6582,Z2658,Z2658⟩,⟨Z3647,Z7298,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3881,(R Z7525 u94 94),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1093,(R (R (R Z5252 u38 38) u102 102) u114 114),Z1093,Z1093⟩,⟨(R u57 Z2100 57),(R Z5803 u114 114),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2908,Z6903,Z2908,Z2908⟩⟩,⟨⟨(R u4 Z345 4),Z4415,(R Z7774 u52 52),(R u4 Z345 4)⟩,⟨(R Z1256 u27 27),(R (R (R Z5360 u38 38) u102 102) u124 124),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2241,(R Z6062 u94 94),Z2241,Z2241⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7010,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4616,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1472,(R Z5560 u114 114),Z1472,Z1472⟩,⟨Z2433,(R Z6342 u52 52),Z2433,Z2433⟩,⟨Z3465,(R Z7185 u47 47),Z3465,Z3465⟩⟩,⟨⟨Z864,(R (R Z5128 u38 38) u102 102),Z864,Z864⟩,⟨Z1773,(R (R Z5698 u38 38) u102 102),Z1773,Z1773⟩,⟨(R u53 Z2725 53),(R Z6646 u52 52),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3713,Z7407,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4143 u38 38) u102 102),Z7618,(R u68 Z162 68)⟩,⟨Z1134,Z5270,Z1134,Z1134⟩,⟨Z2154,Z5830,Z2154,Z2154⟩,⟨(R u121 Z2934 121),Z6926,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z387,(R (R Z4487 u38 38) u102 102),(R Z7801 u52 52),Z387⟩,⟨Z1305,(R Z5387 u124 124),Z1305,Z1305⟩,⟨Z2270,(R Z6130 u94 94),Z2270,Z2270⟩,⟨(R Z3233 u64 64),(R Z7043 u94 94),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4678 u114 114),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u15 Z1567 15),(R Z5584 u124 124),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z6442 u52 52),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3538,(R Z7228 u94 94),Z3538,Z3538⟩⟩,⟨⟨(R Z942 u27 27),Z5150,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u4 Z1827 4),(R (R Z5719 u103 103) u114 114),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2745 117),(R (R Z6702 u47 47) u52 52),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3758,(R Z7432 u52 52),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,(R Z7465 u47 47),(R u65 Z20 65)⟩,⟨(R u68 Z1008 68),(R Z5184 u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1893 u38 38),Z5753,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u53 Z2809 53),Z6797,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4265 u38 38) u102 102),Z7678,(R u65 Z208 65)⟩,⟨Z1179,Z5296,Z1179,Z1179⟩,⟨Z2184,Z5868,Z2184,Z2184⟩,⟨(R u57 Z2954 57),Z6964,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4530 u103 103) u114 114),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u91 Z1378 91),Z5414,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2328,(R Z6224 u47 47),Z2328,Z2328⟩,⟨Z3321,Z7109,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z710 15),Z5066,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R (R Z5670 u38 38) u102 102),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6533 u94 94),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3601,Z7273,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3862,(R (R Z7486 u47 47) u52 52),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1059 117),(R Z5224 u103 103),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z2052 u38 38),Z5779,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R (R Z2880 u52 52) u64 64),Z6884,(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨Z281,Z4307,(R (R Z7739 u52 52) u94 94),Z281⟩,⟨(R u96 Z1216 96),(R Z5334 u114 114),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2223,Z6006,Z2223,Z2223⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6990 u52 52),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4580 u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z5535 u103 103),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2375,Z6306,Z2375,Z2375⟩,⟨Z3378,(R Z7143 u52 52),Z3378,Z3378⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z5086,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1712,(R (R Z5686 u38 38) u102 102),Z1712,Z1712⟩,⟨Z2665,Z6602,Z2665,Z2665⟩,⟨Z3682,Z7337,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3885,(R Z7536 u47 47),(R u4 Z144 4)⟩,⟨Z1108,(R (R Z5256 u38 38) u102 102),Z1108,Z1108⟩,⟨(R u121 Z2117 121),Z5812,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2918 57),(R Z6907 u94 94),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z352 4),(R (R (R Z4471 u38 38) u102 102) u103 103),(R Z7780 u52 52),(R u4 Z352 4)⟩,⟨(R u121 Z1271 121),(R Z5366 u103 103),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2248,Z6082,Z2248,Z2248⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7017,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4638 u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1496 u94 94),(R Z5566 u114 114),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2450 u79 79),Z6366,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3472,Z7193,Z3472,Z3472⟩⟩,⟨⟨Z891,(R (R (R Z5132 u38 38) u102 102) u114 114),Z891,Z891⟩,⟨Z1787,(R (R (R Z5702 u38 38) u102 102) u124 124),Z1787,Z1787⟩,⟨(R u53 Z2731 53),Z6660,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3722,(R Z7413 u94 94),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4166 u114 114),(R Z7633 u94 94),(R u68 Z166 68)⟩,⟨Z1151,Z5276,Z1151,Z1151⟩,⟨Z2162,(R Z5839 u114 114),Z2162,Z2162⟩,⟨(R u121 Z2938 121),Z6934,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4494 u38 38) u102 102),(R Z7812 u47 47),(R u1 Z404 1)⟩,⟨Z1322,Z5395,Z1322,Z1322⟩,⟨(R Z2289 u124 124),Z6146,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R u128 Z3243 128),Z7062,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R u78 Z683 78),Z4703,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R Z1575 u27 27) u32 32),(R (R (R Z5654 u38 38) u102 102) u103 103),(R (R Z1575 u27 27) u32 32),(R (R Z1575 u27 27) u32 32)⟩,⟨(R u128 Z2486 128),Z6466,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3547,(R Z7238 u94 94),Z3547,Z3547⟩⟩,⟨⟨(R u91 Z954 91),Z5156,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u68 Z1848 68),(R (R Z5729 u103 103) u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2750 117),Z6719,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3762,(R Z7442 u52 52),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3780,(R (R Z7450 u47 47) u94 94),(R u1 Z7 1)⟩,⟨Z970,Z5165,Z970,Z970⟩,⟨(R u68 Z1859 68),(R Z5736 u103 103),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2755 53),Z6734,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z171 68),(R Z4178 u124 124),(R (R Z7649 u47 47) u94 94),(R u68 Z171 68)⟩,⟨Z1158,Z5283,Z1158,Z1158⟩,⟨Z2173,Z5848,Z2173,Z2173⟩,⟨(R u121 Z2943 121),Z6941,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4504 u38 38) u102 102) u124 124),(R (R Z7830 u47 47) u52 52),(R u65 Z424 65)⟩,⟨(R Z1336 u94 94),Z5401,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2294 u124 124),(R Z6162 u52 52),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3263,(R Z7079 u47 47),Z3263,Z3263⟩⟩,⟨⟨(R u78 Z693 78),(R Z4722 u124 124),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u96 (R u91 Z1586 91) 96),(R (R (R Z5659 u38 38) u102 102) u103 103),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨Z2491,(R Z6484 u47 47),Z2491,Z2491⟩,⟨Z3568,(R Z7250 u94 94),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3830,(R Z7471 u47 47),(R u65 Z26 65)⟩,⟨(R u68 Z1016 68),(R Z5190 u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1984,Z5760,Z1984,Z1984⟩,⟨(R u53 Z2820 53),Z6820,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z219 65),Z4275,(R (R Z7694 u47 47) u94 94),(R u65 Z219 65)⟩,⟨Z1189,Z5305,Z1189,Z1189⟩,⟨Z2189,Z5962,Z2189,Z2189⟩,⟨(R u121 Z2982 121),(R Z6969 u52 52),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z490,(R (R Z4544 u103 103) u124 124),Z490,Z490⟩,⟨(R u91 Z1386 91),(R (R Z5522 u38 38) u102 102),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2342,Z6262,Z2342,Z2342⟩,⟨Z3339,(R Z7126 u52 52),Z3339,Z3339⟩⟩,⟨⟨(R u15 Z719 15),Z5074,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R (R Z5675 u38 38) u102 102),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R Z2582 u52 52),(R Z6554 u94 94),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3633,(R Z7281 u52 52),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3874,(R Z7509 u47 47),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1069 117),(R Z5232 u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R Z2080 u102 102) u103 103),(R Z5786 u124 124),(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,⟨Z2898,Z6893,Z2898,Z2898⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R (R Z4376 u38 38) u102 102),(R Z7759 u94 94),(R (R Z332 u79 79) u103 103)⟩,⟨(R u96 Z1226 96),(R (R Z5353 u38 38) u102 102),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2233,(R Z6022 u52 52),Z2233,Z2233⟩,⟨(R (R Z3073 u52 52) u64 64),(R (R Z6999 u52 52) u94 94),(R (R Z3073 u52 52) u64 64),(R (R Z3073 u52 52) u64 64)⟩⟩,⟨⟨(R u4 Z564 4),Z4588,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1448,Z5544,Z1448,Z1448⟩,⟨Z2386,Z6326,Z2386,Z2386⟩,⟨Z3417,(R Z7167 u47 47),Z3417,Z3417⟩⟩,⟨⟨(R u1 Z825 1),Z5106,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1740,(R (R Z5691 u38 38) u102 102),Z1740,Z1740⟩,⟨(R Z2715 u114 114),(R Z6620 u47 47),(R Z2715 u114 114),(R Z2715 u114 114)⟩,⟨Z3690,Z7364,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3942,Z7574,(R u4 Z154 4)⟩,⟨(R Z1124 u94 94),(R (R Z5262 u103 103) u114 114),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2126 121),Z5819,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2927 57),Z6913,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4477 u38 38) u102 102),Z7787,(R u68 Z367 68)⟩,⟨(R u121 Z1280 121),Z5375,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2258,(R Z6094 u52 52),Z2258,Z2258⟩,⟨(R Z3180 u64 64),(R Z7025 u52 52),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u15 Z615 15),Z4648,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1507,(R Z5572 u114 114),Z1507,Z1507⟩,⟨Z2465,(R Z6390 u47 47),Z2465,Z2465⟩,⟨Z3495,(R Z7200 u52 52),Z3495,Z3495⟩⟩,⟨⟨(R Z914 u114 114),(R Z5138 u103 103),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R Z1813 u103 103),(R (R Z5707 u38 38) u102 102),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2738 117),Z6676,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3735,(R Z7421 u52 52),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3787,Z7457,(R u1 Z11 1)⟩,⟨(R u4 Z982 4),Z5170,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1864 68),(R (R Z5741 u103 103) u114 114),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2762 53),Z6781,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z175,(R (R Z4206 u38 38) u102 102),Z7656,Z175⟩,⟨Z1165,Z5288,Z1165,Z1165⟩,⟨Z2177,(R Z5855 u114 114),Z2177,Z2177⟩,⟨(R u57 Z2947 57),Z6947,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4508 u38 38) u102 102),(R Z7837 u47 47),(R u65 Z431 65)⟩,⟨(R Z1340 u94 94),(R (R Z5405 u114 114) u124 124),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2318 u47 47),Z6190,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u128 (R u96 Z3299 96) 128),Z7089,(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4730,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1594,(R (R Z5663 u38 38) u102 102),Z1594,Z1594⟩,⟨(R u128 Z2497 128),Z6502,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3586,(R (R Z7255 u52 52) u94 94),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3835,(R Z7476 u47 47),(R u65 Z30 65)⟩,⟨(R u53 Z1032 53),Z5200,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z2003 u47 47),Z5766,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2834 117),(R Z6839 u94 94),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),(R Z4290 u114 114),(R Z7720 u47 47),(R (R Z250 u14 14) u38 38)⟩,⟨(R Z1203 u32 32),(R Z5311 u124 124),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2212 u47 47),Z5974,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z3001 57),Z6977,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z517 u27 27),Z4560,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1391 91),(R (R (R Z5526 u38 38) u102 102) u114 114),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2347,Z6280,Z2347,Z2347⟩,⟨Z3353,(R (R Z7134 u47 47) u94 94),Z3353,Z3353⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),Z5079,(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨(R u1 Z1672 1),(R (R Z5679 u38 38) u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2635 u52 52),Z6570,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3642,(R (R Z7290 u47 47) u52 52),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3878,Z7518,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1087,(R (R Z5249 u38 38) u102 102),Z1087,Z1087⟩,⟨(R u57 Z2086 57),Z5797,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u128 Z2903 128),(R Z6899 u52 52),(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u4 Z339 4),Z4406,Z7771,(R u4 Z339 4)⟩,⟨(R u57 Z1242 57),(R (R (R Z5357 u38 38) u102 102) u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2238,Z6042,Z2238,Z2238⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7005,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4612 u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1469,Z5549,Z1469,Z1469⟩,⟨(R Z2395 u102 102),Z6336,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3424,Z7179,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z849 65),(R Z5112 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1764 u102 102) u114 114),(R (R (R (R Z5695 u38 38) u102 102) u114 114) u124 124),(R (R Z1764 u102 102) u114 114),(R (R Z1764 u102 102) u114 114)⟩,⟨(R u53 Z2721 53),Z6638,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3707,Z7398,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4127,(R Z7588 u94 94),(R u4 Z158 4)⟩,⟨(R Z1128 u94 94),(R Z5266 u103 103),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2147,(R Z5824 u114 114),Z2147,Z2147⟩,⟨(R u121 Z2931 121),Z6920,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4482 u38 38) u102 102),(R Z7792 u52 52),(R u68 Z378 68)⟩,⟨Z1299,Z5380,Z1299,Z1299⟩,⟨Z2267,Z6114,Z2267,Z2267⟩,⟨(R Z3209 u94 94),(R Z7032 u52 52),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u78 Z634 78),Z4668,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R (R Z1524 u14 14) u32 32),(R Z5576 u114 114),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨(R (R Z2475 u47 47) u64 64),Z6426,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3505,(R Z7217 u94 94),Z3505,Z3505⟩⟩,⟨⟨Z924,(R Z5146 u103 103),Z924,Z924⟩,⟨Z1818,(R (R Z5714 u103 103) u124 124),Z1818,Z1818⟩,⟨(R u117 Z2742 117),(R Z6690 u47 47),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3741,Z7429,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3803,Z7462,(R u1 Z15 1)⟩,⟨(R u68 Z1002 68),Z5176,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1885 53),(R Z5749 u103 103),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2806,Z6789,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z202 65),Z4247,Z7674,(R u65 Z202 65)⟩,⟨Z1176,(R Z5292 u114 114),Z1176,Z1176⟩,⟨Z2181,(R Z5862 u114 114),Z2181,Z2181⟩,⟨(R u57 Z2951 57),(R Z6956 u47 47),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4520 u103 103),(R Z7844 u52 52),(R Z462 u14 14)⟩,⟨(R u91 Z1373 91),Z5411,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2322,Z6214,Z2322,Z2322⟩,⟨(R u128 (R u96 Z3310 96) 128),Z7098,(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩,⟨⟨(R u15 Z706 15),Z5059,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R (R Z5667 u38 38) u102 102),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2502,(R Z6522 u47 47),Z2502,Z2502⟩,⟨Z3594,(R Z7262 u47 47),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3859,(R Z7481 u52 52),(R u65 Z34 65)⟩,⟨(R u117 Z1053 117),Z5206,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2040,Z5773,Z2040,Z2040⟩,⟨(R u117 Z2847 117),(R Z6872 u52 52),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u78 Z262 78),Z4298,(R Z7735 u94 94),(R u78 Z262 78)⟩,⟨Z1211,Z5330,Z1211,Z1211⟩,⟨Z2220,Z5994,Z2220,Z2220⟩,⟨(R u57 Z3013 57),Z6986,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4570,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1409,(R (R Z5530 u38 38) u102 102),Z1409,Z1409⟩,⟨Z2354,Z6294,Z2354,Z2354⟩,⟨Z3373,Z7140,Z3373,Z3373⟩⟩,⟨⟨(R u15 Z767 15),Z5083,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u65 Z1698 65),(R (R Z5683 u38 38) u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2660,(R Z6590 u47 47),Z2660,Z2660⟩,⟨Z3649,Z7302,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3882,(R Z7527 u94 94),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1098,(R (R Z5253 u38 38) u102 102),Z1098,Z1098⟩,⟨(R u57 Z2102 57),(R Z5805 u114 114),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2914 57),Z6904,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4420,Z7777,(R u4 Z346 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z5361 u38 38) u102 102),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2242,Z6070,Z2242,Z2242⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7013 u47 47),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4620,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1473,Z5562,Z1473,Z1473⟩,⟨Z2439,Z6354,Z2439,Z2439⟩,⟨Z3469,Z7190,Z3469,Z3469⟩⟩,⟨⟨Z879,(R (R Z5129 u38 38) u102 102),Z879,Z879⟩,⟨Z1776,(R (R (R Z5699 u38 38) u102 102) u124 124),Z1776,Z1776⟩,⟨(R u53 Z2726 53),Z6653,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3716,(R Z7408 u47 47),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4150,(R Z7620 u47 47),(R u68 Z163 68)⟩,⟨Z1135,Z5273,Z1135,Z1135⟩,⟨Z2157,Z5833,Z2157,Z2157⟩,⟨(R u121 Z2935 121),(R Z6929 u47 47),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4488 u38 38) u102 102),(R Z7805 u47 47),(R u1 Z389 1)⟩,⟨Z1313,Z5390,Z1313,Z1313⟩,⟨Z2272,Z6134,Z2272,Z2272⟩,⟨(R (R Z3234 u47 47) u64 64),Z7044,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4682 u114 114) u124 124),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1568,(R Z5585 u124 124),Z1568,Z1568⟩,⟨(R u128 Z2483 128),Z6450,(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3540,Z7229,Z3540,Z3540⟩⟩,⟨⟨(R u91 Z945 91),Z5153,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u4 Z1831 4),(R Z5723 u103 103),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2747 117),(R (R Z6704 u47 47) u52 52),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3759,Z7438,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3826,(R Z7466 u52 52),(R u65 Z21 65)⟩,⟨(R u68 Z1010 68),Z5185,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1914 117),Z5754,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2810 53),Z6798,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4266 u38 38) u102 102),(R Z7682 u47 47),(R u65 Z212 65)⟩,⟨Z1180,(R Z5299 u114 114),Z1180,Z1180⟩,⟨Z2185,(R Z5869 u124 124),Z2185,Z2185⟩,⟨(R u57 Z2955 57),Z6965,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z473 78),(R (R Z4532 u103 103) u114 114),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u91 Z1379 91),(R Z5415 u124 124),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2330,(R Z6226 u52 52),Z2330,Z2330⟩,⟨Z3323,Z7112,Z3323,Z3323⟩⟩,⟨⟨(R u15 Z711 15),Z5069,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u96 Z1649 96),(R (R Z5671 u38 38) u102 102),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6538 u94 94),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3603,Z7274,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3863,Z7492,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1062 117),Z5225,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2053 u38 38),Z5781,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R (R Z2881 u52 52) u64 64),Z6886,(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨(R u15 Z289 15),Z4308,(R Z7754 u94 94),(R u15 Z289 15)⟩,⟨(R u96 Z1217 96),Z5336,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2224,Z6010,Z2224,Z2224⟩,⟨(R u121 Z3039 121),(R Z6992 u94 94),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4581,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1423 91),(R (R Z5536 u103 103) u114 114),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u78 Z2378 78),(R Z6310 u94 94),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3380,(R Z7155 u47 47),Z3380,Z3380⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z5087,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨Z1720,(R (R (R Z5687 u38 38) u102 102) u114 114),Z1720,Z1720⟩,⟨Z2698,Z6606,Z2698,Z2698⟩,⟨Z3683,(R Z7340 u47 47),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3886,(R Z7537 u52 52),(R u4 Z145 4)⟩,⟨Z1114,(R (R Z5257 u38 38) u102 102),Z1114,Z1114⟩,⟨(R u121 Z2119 121),(R Z5815 u124 124),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2920 57),Z6908,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4472 u38 38) u102 102) u103 103),Z7782,(R u4 Z353 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5368 u103 103),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2250,Z6086,Z2250,Z2250⟩,⟨Z3158,(R Z7019 u47 47),Z3158,Z3158⟩⟩,⟨⟨Z595,(R Z4640 u124 124),Z595,Z595⟩,⟨(R Z1497 u94 94),Z5567,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2451 u79 79) u103 103),Z6370,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3488,Z7196,Z3488,Z3488⟩⟩,⟨⟨Z895,(R (R Z5134 u38 38) u102 102),Z895,Z895⟩,⟨Z1789,(R (R Z5703 u38 38) u102 102),Z1789,Z1789⟩,⟨(R u53 Z2732 53),(R Z6662 u47 47),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3726,Z7414,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4170,Z7637,(R u68 Z167 68)⟩,⟨Z1152,Z5277,Z1152,Z1152⟩,⟨Z2163,(R Z5841 u114 114),Z2163,Z2163⟩,⟨(R u121 Z2939 121),Z6935,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4496 u38 38) u102 102),(R Z7821 u52 52),(R u65 Z415 65)⟩,⟨Z1328,Z5396,Z1328,Z1328⟩,⟨Z2290,Z6150,Z2290,Z2290⟩,⟨(R u128 Z3244 128),(R Z7066 u52 52),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R u78 Z685 78),Z4704,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u96 (R u91 Z1580 91) 96),(R (R (R Z5655 u38 38) u102 102) u103 103),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2487,Z6470,Z2487,Z2487⟩,⟨Z3548,Z7242,Z3548,Z3548⟩⟩,⟨⟨Z956,Z5158,Z956,Z956⟩,⟨(R u68 Z1851 68),(R Z5730 u103 103),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2751 117),(R Z6721 u94 94),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3763,(R Z7444 u94 94),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3783,(R (R Z7451 u52 52) u94 94),(R u1 Z8 1)⟩,⟨(R u4 Z973 4),(R Z5166 u114 114),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1860 68),(R Z5737 u103 103),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2757 53),(R Z6754 u94 94),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4179 u124 124),(R (R Z7650 u52 52) u94 94),(R u68 Z172 68)⟩,⟨Z1160,Z5285,Z1160,Z1160⟩,⟨Z2174,(R Z5851 u124 124),Z2174,Z2174⟩,⟨(R u121 Z2944 121),Z6942,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4505 u38 38) u102 102),Z7833,(R u65 Z427 65)⟩,⟨(R Z1337 u94 94),Z5402,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2295,Z6170,Z2295,Z2295⟩,⟨(R u128 Z3293 128),(R Z7080 u52 52),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4724 u124 124),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u96 Z1588 96),(R (R (R (R Z5660 u38 38) u102 102) u103 103) u124 124),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u128 Z2492 128),(R Z6486 u52 52),(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3582,(R Z7251 u94 94),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3831,(R Z7472 u52 52),(R u65 Z27 65)⟩,⟨Z1018,Z5192,Z1018,Z1018⟩,⟨(R Z1998 u47 47),Z5761,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2821 53),Z6823,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z225,Z4276,(R (R Z7695 u52 52) u94 94),Z225⟩,⟨Z1192,Z5308,Z1192,Z1192⟩,⟨Z2198,Z5966,Z2198,Z2198⟩,⟨(R (R Z2998 u114 114) u124 124),(R Z6972 u94 94),(R (R Z2998 u114 114) u124 124),(R (R Z2998 u114 114) u124 124)⟩⟩,⟨⟨Z493,(R Z4548 u103 103),Z493,Z493⟩,⟨(R u91 Z1388 91),(R (R Z5523 u38 38) u102 102),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2344,Z6270,Z2344,Z2344⟩,⟨Z3341,(R Z7128 u94 94),Z3341,Z3341⟩⟩,⟨⟨(R u15 Z722 15),(R (R Z5076 u38 38) u102 102),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u1 Z1663 1),(R (R Z5676 u38 38) u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2585,(R (R Z6558 u47 47) u94 94),Z2585,Z2585⟩,⟨Z3635,(R Z7284 u47 47),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z88,Z3875,(R Z7510 u52 52),Z88⟩,⟨Z1070,Z5233,Z1070,Z1070⟩,⟨(R Z2081 u103 103),(R Z5787 u124 124),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u128 Z2899 128),Z6895,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R Z4380 u103 103),(R (R Z7760 u47 47) u94 94),(R (R Z333 u79 79) u103 103)⟩,⟨(R u96 Z1228 96),(R (R Z5354 u38 38) u102 102),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2234,Z6030,Z2234,Z2234⟩,⟨(R (R Z3074 u52 52) u64 64),Z7001,(R (R Z3074 u52 52) u64 64),(R (R Z3074 u52 52) u64 64)⟩⟩,⟨⟨(R u4 Z566 4),Z4596,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1450,(R Z5545 u114 114),Z1450,Z1450⟩,⟨(R u78 Z2387 78),Z6330,(R u78 Z2387 78),(R u78 Z2387 78)⟩,⟨Z3418,Z7173,Z3418,Z3418⟩⟩,⟨⟨(R u65 Z840 65),Z5107,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1761 u102 102) u114 114),(R (R Z5692 u38 38) u102 102),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨(R (R Z2716 u114 114) u124 124),(R Z6622 u52 52),(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩,⟨Z3691,Z7365,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3966,(R Z7575 u47 47),(R u4 Z155 4)⟩,⟨Z1125,(R Z5263 u103 103),Z1125,Z1125⟩,⟨(R u121 Z2128 121),(R Z5820 u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2928 57),(R Z6914 u47 47),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4478 u38 38) u102 102),(R Z7788 u47 47),(R u68 Z371 68)⟩,⟨Z1288,(R Z5376 u114 114),Z1288,Z1288⟩,⟨Z2259,Z6102,Z2259,Z2259⟩,⟨(R Z3181 u64 64),Z7027,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4650 u114 114),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1509,(R Z5573 u114 114),Z1509,Z1509⟩,⟨Z2467,(R Z6394 u52 52),Z2467,Z2467⟩,⟨Z3498,(R Z7205 u94 94),Z3498,Z3498⟩⟩,⟨⟨(R Z915 u114 114),(R Z5140 u103 103),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R Z1814 u103 103),(R Z5708 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2739 117),(R Z6678 u47 47),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3737,(R Z7424 u94 94),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3789,(R Z7458 u47 47),(R u1 Z12 1)⟩,⟨(R u4 Z984 4),(R Z5172 u114 114),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1865,(R Z5743 u103 103),Z1865,Z1865⟩,⟨(R u117 Z2783 117),Z6785,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4208 u38 38) u102 102),(R Z7657 u47 47),(R u1 Z176 1)⟩,⟨Z1167,(R Z5289 u124 124),Z1167,Z1167⟩,⟨Z2178,(R Z5856 u114 114),Z2178,Z2178⟩,⟨(R u57 Z2948 57),(R Z6949 u94 94),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z436,(R (R Z4510 u38 38) u102 102),(R Z7838 u52 52),Z436⟩,⟨(R u91 Z1369 91),(R Z5406 u114 114),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2319 u47 47),Z6202,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u128 (R u96 Z3300 96) 128),Z7091,(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4731,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u91 Z1597 91),(R (R Z5664 u38 38) u102 102),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2498,Z6510,Z2498,Z2498⟩,⟨Z3589,Z7259,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3837,(R Z7477 u52 52),(R u65 Z31 65)⟩,⟨(R u53 Z1038 53),Z5201,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2030,(R Z5768 u114 114),Z2030,Z2030⟩,⟨(R u117 Z2836 117),(R Z6842 u94 94),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R (R Z253 u14 14) u38 38),(R Z4291 u114 114),(R Z7721 u52 52),(R (R Z253 u14 14) u38 38)⟩,⟨(R Z1207 u32 32),Z5312,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2215 u47 47),Z5982,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z3002 57),Z6978,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u91 Z529 91),Z4562,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1392 91),(R (R Z5527 u38 38) u102 102),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2348,(R Z6282 u47 47),Z2348,Z2348⟩,⟨Z3355,(R (R Z7135 u52 52) u94 94),Z3355,Z3355⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),Z5080,(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨(R u65 Z1689 65),(R (R Z5680 u38 38) u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2639,Z6578,Z2639,Z2639⟩,⟨Z3644,Z7295,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3879,(R Z7520 u52 52),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1088,(R (R Z5250 u38 38) u102 102),Z1088,Z1088⟩,⟨(R u57 Z2089 57),Z5798,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2904,Z6901,Z2904,Z2904⟩⟩,⟨⟨(R u4 Z340 4),(R Z4410 u124 124),Z7772,(R u4 Z340 4)⟩,⟨(R u57 Z1253 57),(R (R Z5358 u38 38) u102 102),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2239,Z6046,Z2239,Z2239⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7006 u47 47),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4613,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1470,Z5552,Z1470,Z1470⟩,⟨Z2428,(R Z6338 u47 47),Z2428,Z2428⟩,⟨Z3425,Z7182,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z854 65),Z5114,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1765,(R (R (R Z5696 u38 38) u102 102) u114 114),Z1765,Z1765⟩,⟨(R u53 Z2722 53),(R Z6642 u47 47),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3708,Z7399,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4134,Z7601,(R u68 Z160 68)⟩,⟨Z1129,(R Z5267 u103 103),Z1129,Z1129⟩,⟨Z2149,(R Z5827 u114 114),Z2149,Z2149⟩,⟨(R u121 Z2932 121),Z6921,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4484 u38 38) u102 102),(R (R Z7794 u47 47) u52 52),(R u68 Z379 68)⟩,⟨Z1300,Z5381,Z1300,Z1300⟩,⟨Z2268,Z6122,Z2268,Z2268⟩,⟨Z3211,(R (R Z7034 u47 47) u52 52),Z3211,Z3211⟩⟩,⟨⟨(R u78 Z635 78),(R Z4674 u114 114),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R Z1526 u14 14) u32 32),Z5582,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R (R Z2477 u47 47) u64 64),Z6434,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3534,Z7220,Z3534,Z3534⟩⟩,⟨⟨(R Z938 u27 27),Z5148,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1822 4),(R Z5715 u103 103),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2743 117),(R Z6692 u47 47),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3745,Z7430,Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3806,Z7463,(R u1 Z16 1)⟩,⟨(R u68 Z1004 68),Z5177,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1887 53),(R (R Z5750 u103 103) u124 124),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2807 53),(R Z6790 u47 47),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z206 65),Z4252,(R Z7675 u47 47),(R u65 Z206 65)⟩,⟨Z1177,Z5293,Z1177,Z1177⟩,⟨Z2182,Z5864,Z2182,Z2182⟩,⟨(R u57 Z2952 57),(R Z6957 u52 52),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z464,(R Z4524 u103 103),(R (R Z7846 u47 47) u52 52),Z464⟩,⟨(R u91 Z1375 91),(R Z5412 u124 124),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2323,Z6218,Z2323,Z2323⟩,⟨(R u128 (R Z3311 u124 124) 128),Z7107,(R u128 (R Z3311 u124 124) 128),(R u128 (R Z3311 u124 124) 128)⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z5061 u38 38) u102 102),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u96 Z1640 96),(R (R Z5668 u38 38) u102 102),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6524 u47 47),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3595,(R Z7263 u52 52),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3860,(R Z7483 u47 47),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1056 117),Z5207,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2047,(R Z5775 u114 114),Z2047,Z2047⟩,⟨Z2859,(R Z6875 u47 47),Z2859,Z2859⟩⟩,⟨⟨(R u78 Z268 78),(R Z4302 u124 124),(R Z7736 u94 94),(R u78 Z268 78)⟩,⟨Z1212,Z5332,Z1212,Z1212⟩,⟨Z2221,Z5998,Z2221,Z2221⟩,⟨(R u121 Z3036 121),Z6987,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4574,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1410,(R (R Z5531 u38 38) u102 102),Z1410,Z1410⟩,⟨Z2360,Z6298,Z2360,Z2360⟩,⟨Z3375,Z7141,Z3375,Z3375⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z5084,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u65 Z1700 65),(R (R (R Z5684 u38 38) u102 102) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2661,(R Z6592 u47 47),Z2661,Z2661⟩,⟨Z3661,(R Z7304 u47 47),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3883,(R (R Z7528 u47 47) u94 94),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1101,(R (R Z5254 u38 38) u102 102),Z1101,Z1101⟩,⟨(R u121 Z2112 121),(R Z5806 u114 114),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2916 57),Z6905,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z347 4),(R (R (R Z4469 u38 38) u102 102) u103 103),Z7778,(R u4 Z347 4)⟩,⟨(R u121 Z1268 121),(R (R Z5362 u38 38) u102 102),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2243,Z6074,Z2243,Z2243⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7014 u52 52),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4624,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1490,(R Z5563 u124 124),Z1490,Z1490⟩,⟨(R Z2448 u103 103),Z6358,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3470,Z7191,Z3470,Z3470⟩⟩,⟨⟨Z882,(R (R Z5130 u38 38) u102 102),Z882,Z882⟩,⟨Z1777,(R (R Z5700 u38 38) u102 102),Z1777,Z1777⟩,⟨(R u53 Z2728 53),Z6654,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3718,(R Z7409 u52 52),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4158,(R Z7621 u52 52),(R u68 Z164 68)⟩,⟨Z1137,(R Z5274 u124 124),Z1137,Z1137⟩,⟨Z2159,Z5834,Z2159,Z2159⟩,⟨(R u121 Z2936 121),Z6932,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4490 u38 38) u102 102) u114 114),(R Z7806 u52 52),(R u1 Z392 1)⟩,⟨Z1316,(R Z5391 u114 114),Z1316,Z1316⟩,⟨Z2279,Z6138,Z2279,Z2279⟩,⟨(R (R Z3235 u47 47) u64 64),Z7047,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u78 Z680 78),Z4701,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u15 Z1569 15),Z5586,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2484,(R Z6454 u94 94),Z2484,Z2484⟩,⟨Z3543,Z7232,Z3543,Z3543⟩⟩,⟨⟨(R u91 Z948 91),(R Z5154 u124 124),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u4 Z1833 4),(R Z5725 u103 103),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2748 117),Z6716,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3760,Z7439,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3827,Z7468,(R u65 Z23 65)⟩,⟨(R u68 Z1012 68),Z5186,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1917 117),Z5757,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2817 53),Z6800,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4267 u38 38) u102 102),(R Z7688 u94 94),(R u65 Z213 65)⟩,⟨Z1181,(R Z5301 u114 114),Z1181,Z1181⟩,⟨Z2186,(R Z5872 u124 124),Z2186,Z2186⟩,⟨(R u57 Z2956 57),Z6966,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4534 u103 103),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u91 Z1381 91),(R Z5416 u124 124),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2334,Z6234,Z2334,Z2334⟩,⟨Z3325,Z7119,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z713 15),(R Z5070 u124 124),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R Z5672 u38 38) u102 102),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6546 u94 94),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3606,(R Z7275 u47 47),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3866,Z7501,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1064 117),Z5228,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R (R Z2077 u102 102) u103 103),Z5782,(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨(R Z2883 u64 64),Z6888,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u15 Z301 15),Z4310,(R Z7755 u94 94),(R u15 Z301 15)⟩,⟨(R u96 Z1219 96),(R Z5337 u124 124),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2225,Z6014,Z2225,Z2225⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6996 u94 94),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4582,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z5538 u103 103),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2380,Z6314,Z2380,Z2380⟩,⟨Z3412,(R Z7160 u47 47),Z3412,Z3412⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5103 u38 38) u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1726,(R (R Z5688 u38 38) u102 102),Z1726,Z1726⟩,⟨Z2699,Z6610,Z2699,Z2699⟩,⟨Z3684,(R Z7341 u52 52),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z3926 u38 38) u102 102),(R Z7555 u52 52),(R u4 Z146 4)⟩,⟨Z1115,(R Z5258 u103 103),Z1115,Z1115⟩,⟨(R u121 Z2121 121),Z5816,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2921 57),Z6910,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4474 u38 38) u102 102),Z7783,(R u68 Z361 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5369 u103 103),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2252,(R Z6089 u47 47),Z2252,Z2252⟩,⟨Z3177,Z7022,Z3177,Z3177⟩⟩,⟨⟨Z599,Z4641,Z599,Z599⟩,⟨(R Z1498 u94 94),Z5568,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2452 u79 79) u103 103),Z6378,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3489,Z7197,Z3489,Z3489⟩⟩,⟨⟨Z901,(R (R (R Z5135 u38 38) u102 102) u124 124),Z901,Z901⟩,⟨Z1793,(R (R Z5704 u38 38) u102 102),Z1793,Z1793⟩,⟨(R u53 Z2735 53),(R Z6664 u47 47),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3727,Z7417,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4171,(R Z7641 u52 52),(R u68 Z168 68)⟩,⟨Z1153,Z5278,Z1153,Z1153⟩,⟨Z2164,(R Z5842 u114 114),Z2164,Z2164⟩,⟨(R u121 Z2940 121),(R Z6936 u94 94),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4498 u38 38) u102 102),(R Z7824 u47 47),(R u65 Z418 65)⟩,⟨Z1329,(R Z5397 u114 114),Z1329,Z1329⟩,⟨(R Z2291 u124 124),Z6154,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R u128 Z3245 128),Z7074,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u78 Z687 78),Z4714,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u96 Z1581 96),(R (R (R Z5656 u38 38) u102 102) u103 103),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u128 Z2488 128),Z6474,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3550,Z7243,Z3550,Z3550⟩⟩,⟨⟨(R u91 Z958 91),(R Z5159 u114 114),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1853 68),(R (R Z5732 u103 103) u114 114),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2752 117),Z6725,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3775,(R Z7447 u94 94),Z3775,Z3775⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3784,Z7455,(R u1 Z9 1)⟩,⟨(R u4 Z976 4),Z5168,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1862 68),(R (R Z5738 u103 103) u114 114),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2758 53),(R Z6761 u47 47),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z173 68),Z4183,Z7654,(R u68 Z173 68)⟩,⟨Z1161,(R Z5286 u114 114),Z1161,Z1161⟩,⟨Z2175,Z5852,Z2175,Z2175⟩,⟨(R u121 Z2945 121),(R Z6943 u47 47),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4506 u38 38) u102 102),(R Z7834 u47 47),(R u65 Z428 65)⟩,⟨Z1338,(R Z5403 u114 114),Z1338,Z1338⟩,⟨Z2313,Z6174,Z2313,Z2313⟩,⟨(R u128 (R u96 Z3294 96) 128),Z7083,(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z4728 u124 124),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u91 Z1590 91),(R (R (R Z5661 u38 38) u102 102) u103 103),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u128 Z2494 128),(R Z6494 u94 94),(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3583,(R Z7252 u94 94),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3832,Z7474,(R u65 Z28 65)⟩,⟨Z1023,Z5194,Z1023,Z1023⟩,⟨(R Z2001 u47 47),Z5764,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2822 53),(R Z6826 u47 47),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z228,Z4280,(R Z7702 u47 47),Z228⟩,⟨Z1195,Z5309,Z1195,Z1195⟩,⟨Z2204,Z5970,Z2204,Z2204⟩,⟨Z2999,Z6973,Z2999,Z2999⟩⟩,⟨⟨(R u15 Z500 15),(R Z4552 u103 103),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u91 Z1389 91),(R (R Z5524 u38 38) u102 102),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2345,Z6274,Z2345,Z2345⟩,⟨Z3351,(R Z7131 u94 94),Z3351,Z3351⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),(R Z5077 u103 103),(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨(R u1 Z1666 1),(R (R (R Z5677 u38 38) u102 102) u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2613,(R (R Z6560 u47 47) u94 94),Z2613,Z2613⟩,⟨Z3637,(R Z7285 u52 52),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3876,Z7513,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1076,(R (R (R Z5247 u38 38) u102 102) u103 103),Z1076,Z1076⟩,⟨(R Z2082 u102 102),Z5789,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u128 Z2900 128),Z6896,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨Z334,Z4382,(R (R Z7763 u47 47) u94 94),Z334⟩,⟨Z1231,(R (R Z5355 u38 38) u102 102),Z1231,Z1231⟩,⟨Z2236,Z6034,Z2236,Z2236⟩,⟨(R Z3075 u64 64),Z7003,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),Z4608,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1452,Z5547,Z1452,Z1452⟩,⟨(R u78 Z2390 78),Z6332,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3420,Z7176,Z3420,Z3420⟩⟩,⟨⟨(R u65 Z843 65),Z5108,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1762 u114 114),(R (R (R Z5693 u38 38) u102 102) u114 114),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R Z2717 u124 124),Z6630,(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3692,(R Z7367 u47 47),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3970,(R Z7576 u52 52),(R u4 Z156 4)⟩,⟨(R Z1126 u94 94),(R Z5264 u103 103),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2136,Z5821,Z2136,Z2136⟩,⟨(R u57 Z2929 57),(R Z6915 u52 52),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4479 u38 38) u102 102),(R Z7789 u52 52),(R u68 Z372 68)⟩,⟨Z1290,Z5378,Z1290,Z1290⟩,⟨Z2261,Z6110,Z2261,Z2261⟩,⟨(R Z3182 u64 64),(R Z7028 u47 47),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u78 Z632 78),Z4656,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1518,(R (R Z5574 u114 114) u124 124),Z1518,Z1518⟩,⟨Z2469,Z6418,Z2469,Z2469⟩,⟨Z3500,(R Z7212 u47 47),Z3500,Z3500⟩⟩,⟨⟨(R Z916 u114 114),(R Z5141 u103 103),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1815,(R Z5710 u103 103),Z1815,Z1815⟩,⟨(R u117 Z2740 117),(R Z6680 u47 47),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3738,Z7425,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3791,(R Z7459 u52 52),(R u1 Z13 1)⟩,⟨(R u4 Z987 4),Z5173,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1871,(R Z5745 u103 103),Z1871,Z1871⟩,⟨(R u117 Z2788 117),Z6787,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4212 u103 103),(R Z7658 u52 52),(R u1 Z180 1)⟩,⟨Z1169,Z5290,Z1169,Z1169⟩,⟨Z2179,(R (R Z5857 u114 114) u124 124),Z2179,Z2179⟩,⟨(R u57 Z2949 57),Z6950,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z440,(R (R Z4512 u38 38) u102 102),(R (R Z7840 u47 47) u52 52),Z440⟩,⟨(R u91 Z1370 91),(R Z5407 u114 114),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2320,Z6206,Z2320,Z2320⟩,⟨(R u128 (R u96 Z3305 96) 128),(R Z7093 u52 52),(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4732,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u96 Z1637 96),(R (R Z5665 u38 38) u102 102),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u128 Z2499 128),Z6514,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3591,Z7260,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3854,Z7479,(R u65 Z32 65)⟩,⟨(R u53 Z1041 53),Z5203,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2035,Z5770,Z2035,Z2035⟩,⟨(R u117 Z2843 117),(R (R Z6845 u47 47) u94 94),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),Z4294,(R Z7724 u47 47),(R (R Z254 u14 14) u38 38)⟩,⟨(R Z1208 u32 32),(R (R Z5328 u38 38) u102 102),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2216,Z5986,Z2216,Z2216⟩,⟨(R u57 Z3010 57),(R Z6979 u47 47),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u91 Z535 91),Z4563,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1393 91),(R (R Z5528 u38 38) u102 102),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2349,(R Z6284 u47 47),Z2349,Z2349⟩,⟨Z3357,Z7137,Z3357,Z3357⟩⟩,⟨⟨Z758,Z5081,Z758,Z758⟩,⟨(R u65 Z1692 65),(R (R (R Z5681 u38 38) u102 102) u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2649,Z6581,Z2649,Z2649⟩,⟨Z3645,Z7296,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3880,(R Z7522 u94 94),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1090,(R (R Z5251 u38 38) u102 102),Z1090,Z1090⟩,⟨(R u57 Z2095 57),Z5800,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u128 Z2905 128),Z6902,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u4 Z341 4),Z4413,(R Z7773 u47 47),(R u4 Z341 4)⟩,⟨(R u57 Z1254 57),(R (R Z5359 u38 38) u102 102),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2240,Z6054,Z2240,Z2240⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7007 u52 52),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4615,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1471,Z5559,Z1471,Z1471⟩,⟨Z2430,(R Z6340 u47 47),Z2430,Z2430⟩,⟨Z3462,Z7183,Z3462,Z3462⟩⟩,⟨⟨Z859,(R (R (R Z5127 u38 38) u102 102) u103 103),Z859,Z859⟩,⟨Z1771,(R (R (R Z5697 u38 38) u102 102) u114 114),Z1771,Z1771⟩,⟨(R u53 Z2724 53),(R Z6644 u47 47),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3710,Z7405,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4142 u38 38) u102 102),(R Z7609 u47 47),(R u68 Z161 68)⟩,⟨Z1130,Z5269,Z1130,Z1130⟩,⟨Z2151,(R Z5829 u124 124),Z2151,Z2151⟩,⟨(R u121 Z2933 121),Z6923,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z384,(R (R Z4486 u38 38) u102 102),(R Z7800 u47 47),Z384⟩,⟨Z1302,Z5383,Z1302,Z1302⟩,⟨Z2269,Z6126,Z2269,Z2269⟩,⟨(R (R Z3232 u47 47) u64 64),Z7042,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z645,(R Z4675 u114 114),Z645,Z645⟩,⟨Z1553,Z5583,Z1553,Z1553⟩,⟨(R (R Z2478 u47 47) u64 64),(R Z6440 u47 47),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3536,(R Z7224 u47 47),Z3536,Z3536⟩⟩,⟨⟨(R Z941 u27 27),Z5149,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1825 4),(R Z5718 u103 103),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2744 117),(R Z6694 u52 52),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3756,(R Z7431 u47 47),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3809,Z7464,(R u1 Z18 1)⟩,⟨(R u68 Z1006 68),(R Z5182 u114 114),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1888 53),(R Z5752 u103 103),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2808 53),(R Z6791 u52 52),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z207 65),Z4258,(R Z7676 u52 52),(R u65 Z207 65)⟩,⟨Z1178,Z5294,Z1178,Z1178⟩,⟨Z2183,(R Z5866 u124 124),Z2183,Z2183⟩,⟨(R u57 Z2953 57),(R Z6961 u94 94),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4528 u103 103),(R (R Z7849 u47 47) u52 52),(R Z466 u14 14)⟩,⟨(R u91 Z1377 91),Z5413,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2325,(R Z6222 u47 47),Z2325,Z2325⟩,⟨Z3317,(R Z7108 u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z708 15),Z5063,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R (R (R Z5669 u38 38) u102 102) u124 124),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6526 u52 52),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3596,Z7272,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3861,(R Z7484 u52 52),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1058 117),(R (R Z5223 u38 38) u102 102),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2050,(R (R Z5776 u114 114) u124 124),Z2050,Z2050⟩,⟨Z2875,(R Z6878 u47 47),Z2875,Z2875⟩⟩,⟨⟨(R Z277 u102 102),Z4306,(R (R Z7738 u47 47) u94 94),(R Z277 u102 102)⟩,⟨(R u96 Z1213 96),Z5333,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2222,Z6002,Z2222,Z2222⟩,⟨(R u121 Z3037 121),(R Z6989 u47 47),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4578 u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z5532 u103 103),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R (R Z2374 u14 14) u38 38),Z6302,(R (R Z2374 u14 14) u38 38),(R (R Z2374 u14 14) u38 38)⟩,⟨Z3376,(R Z7142 u47 47),Z3376,Z3376⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z5085 u124 124),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1706,(R (R Z5685 u38 38) u102 102),Z1706,Z1706⟩,⟨Z2663,(R Z6594 u52 52),Z2663,Z2663⟩,⟨Z3670,(R Z7318 u52 52),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3884,(R (R Z7529 u52 52) u94 94),(R u4 Z143 4)⟩,⟨Z1103,(R (R (R Z5255 u38 38) u102 102) u124 124),Z1103,Z1103⟩,⟨(R u121 Z2115 121),Z5809,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2917 57),Z6906,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z351 4),(R (R (R Z4470 u38 38) u102 102) u103 103),(R Z7779 u47 47),(R u4 Z351 4)⟩,⟨(R u121 Z1270 121),(R Z5365 u103 103),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2245,Z6078,Z2245,Z2245⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7016,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4634,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1495 u94 94),Z5564,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2449 u79 79) u103 103),(R Z6362 u94 94),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3471,(R Z7192 u94 94),Z3471,Z3471⟩⟩,⟨⟨Z885,(R (R Z5131 u38 38) u102 102),Z885,Z885⟩,⟨Z1782,(R (R Z5701 u38 38) u102 102),Z1782,Z1782⟩,⟨(R u53 Z2729 53),Z6658,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3719,Z7411,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4163,(R Z7624 u47 47),(R u68 Z165 68)⟩,⟨Z1146,Z5275,Z1146,Z1146⟩,⟨Z2161,(R Z5835 u124 124),Z2161,Z2161⟩,⟨(R u121 Z2937 121),Z6933,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z401 1),(R (R (R Z4492 u38 38) u102 102) u114 114),(R Z7810 u52 52),(R u1 Z401 1)⟩,⟨Z1317,Z5393,Z1317,Z1317⟩,⟨Z2281,Z6142,Z2281,Z2281⟩,⟨(R Z3237 u47 47),(R Z7050 u47 47),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u78 Z682 78),Z4702,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u15 Z1573 15),(R (R (R Z5653 u38 38) u102 102) u103 103),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2485,Z6462,Z2485,Z2485⟩,⟨Z3546,(R Z7235 u47 47),Z3546,Z3546⟩⟩,⟨⟨(R u91 Z952 91),Z5155,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u4 Z1836 4),(R (R Z5726 u103 103) u114 114),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2749 117),Z6717,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3761,(R Z7441 u47 47),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3828,Z7469,(R u65 Z24 65)⟩,⟨(R u68 Z1013 68),Z5188,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R (R Z1919 u102 102) u103 103),(R Z5758 u124 124),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u53 Z2818 53),(R Z6803 u47 47),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4268 u38 38) u102 102),(R Z7691 u94 94),(R u65 Z214 65)⟩,⟨Z1182,(R Z5302 u114 114),Z1182,Z1182⟩,⟨Z2187,Z5954,Z2187,Z2187⟩,⟨(R u121 Z2978 121),Z6967,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u78 Z479 78),(R Z4540 u103 103),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u91 Z1384 91),Z5417,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2336,(R Z6254 u94 94),Z2336,Z2336⟩,⟨Z3331,Z7122,Z3331,Z3331⟩⟩,⟨⟨(R u15 Z716 15),Z5071,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R Z5673 u38 38) u102 102),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2579,(R Z6549 u94 94),Z2579,Z2579⟩,⟨Z3613,Z7279,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3868,(R Z7502 u94 94),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1065 117),(R Z5229 u114 114),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R (R Z2078 u102 102) u103 103),Z5784,(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨(R u128 Z2893 128),Z6889,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R Z328 u79 79),Z4312,(R (R Z7756 u47 47) u94 94),(R Z328 u79 79)⟩,⟨(R u96 Z1222 96),Z5339,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2228,(R Z6018 u47 47),Z2228,Z2228⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6997 u94 94),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4583,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R (R Z5539 u103 103) u124 124),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R u78 Z2381 78),Z6318,(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨Z3413,(R Z7161 u52 52),Z3413,Z3413⟩⟩,⟨⟨(R u1 Z819 1),(R Z5104 u103 103),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1734 u38 38),(R (R Z5689 u38 38) u102 102),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R Z2713 u114 114) u124 124),Z6614,(R (R Z2713 u114 114) u124 124),(R (R Z2713 u114 114) u124 124)⟩,⟨Z3686,Z7347,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z3930 u103 103),(R Z7562 u52 52),(R u4 Z152 4)⟩,⟨Z1121,(R Z5260 u103 103),Z1121,Z1121⟩,⟨(R u121 Z2123 121),(R Z5817 u114 114),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2922 57),Z6911,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4475 u38 38) u102 102),(R Z7784 u47 47),(R u68 Z365 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5371 u103 103),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2254,(R Z6090 u47 47),Z2254,Z2254⟩,⟨Z3178,Z7023,Z3178,Z3178⟩⟩,⟨⟨(R u15 Z612 15),Z4643,(R u15 Z612 15),(R u15 Z612 15)⟩,⟨Z1499,Z5570,Z1499,Z1499⟩,⟨(R (R Z2453 u79 79) u103 103),Z6382,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3491,Z7198,Z3491,Z3491⟩⟩,⟨⟨Z911,(R (R Z5136 u38 38) u102 102),Z911,Z911⟩,⟨Z1799,(R (R (R Z5705 u38 38) u102 102) u124 124),Z1799,Z1799⟩,⟨(R u53 Z2736 53),(R Z6666 u52 52),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3729,Z7418,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4174,(R Z7643 u94 94),(R u68 Z169 68)⟩,⟨Z1155,Z5281,Z1155,Z1155⟩,⟨Z2166,Z5843,Z2166,Z2166⟩,⟨(R u121 Z2941 121),Z6937,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4500 u38 38) u102 102),(R Z7825 u52 52),(R u65 Z421 65)⟩,⟨Z1330,Z5398,Z1330,Z1330⟩,⟨(R Z2292 u124 124),(R Z6158 u47 47),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R u128 Z3246 128),Z7077,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u78 Z689 78),Z4716,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u96 Z1583 96),(R (R (R (R Z5657 u38 38) u102 102) u103 103) u114 114),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2489,Z6478,Z2489,Z2489⟩,⟨Z3559,(R Z7245 u47 47),Z3559,Z3559⟩⟩,⟨⟨(R u91 Z961 91),(R Z5162 u124 124),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u68 Z1854 68),(R Z5733 u103 103),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2753,(R Z6728 u47 47),Z2753,Z2753⟩,⟨Z3776,(R Z7448 u94 94),Z3776,Z3776⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32612 ok32612)
