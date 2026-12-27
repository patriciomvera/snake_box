import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s9227 : Store4 := (node (node (node (node (node (lf 155659) (lf 3244303) (lf 155659) (lf 155659)) (node (lf 7046897705) (lf 11543740460) (lf 7046897705) (lf 7046897705)) (node (lf 5302231115) (lf 14362280022) (lf 5302231115) (lf 5302231115)) (lf 892971)) (node (node (lf 3288473615) (lf 3522875) (lf 3288473615) (lf 3288473615)) (node (lf 11215841098488869093392) (lf 14630469684) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 62128917192783) (lf 139653412798566) (lf 62128917192783) (lf 62128917192783)) (lf 7584211023)) (node (node (lf 6107389979) (lf 3457383) (lf 6107389979) (lf 6107389979)) (node (lf 1531963) (lf 786486) (lf 1531963) (lf 1531963)) (node (lf 1558295504352788506) (lf 1035947767908532314) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 679987)) (node (node (lf 10805821584) (lf 3416479) (lf 10805821584) (lf 10805821584)) (node (lf 4094074925) (lf 113263388508236) (lf 4094074925) (lf 4094074925)) (node (lf 14832845004) (lf 103366441533496) (lf 14832845004) (lf 14832845004)) (lf 208915598639164))) (node (node (node (lf 188423) (lf 3293463) (lf 188423) (lf 188423)) (node (lf 3959808043) (lf 117659421818926) (lf 3959808043) (lf 3959808043)) (node (lf 14698520779) (lf 14630649946) (lf 14698520779) (lf 14698520779)) (lf 1630363545496010794)) (node (node (lf 1812127763) (lf 3457359) (lf 1812127763) (lf 1812127763)) (node (lf 3691421747) (lf 1015860) (lf 3691421747) (lf 3691421747)) (node (lf 114912791199944) (lf 1015928) (lf 114912791199944) (lf 114912791199944)) (lf 8523735087)) (node (node (lf 270349) (lf 3457393) (lf 270349) (lf 270349)) (node (lf 105016045559963) (lf 17046683702) (lf 105016045559963) (lf 105016045559963)) (node (lf 1810525) (lf 8322416736) (lf 1810525) (lf 1810525)) (lf 8121147479)) (node (node (lf 11208532131) (lf 3359103) (lf 11208532131) (lf 11208532131)) (node (lf 1548460) (lf 13691191372) (lf 1548460) (lf 1548460)) (node (lf 13208400242012188368966) (lf 1540156) (lf 13208400242012188368966) (lf 13208400242012188368966)) (lf 1720444884563640382))) (node (node (node (lf 1253521) (lf 3309863) (lf 1253521) (lf 1253521)) (node (lf 12550791339) (lf 11677958190) (lf 12550791339) (lf 12550791339)) (node (lf 121510062301325) (lf 15435874400) (lf 121510062301325) (lf 121510062301325)) (lf 8389533805)) (node (node (lf 204823) (lf 3391835) (lf 204823) (lf 204823)) (node (lf 11363464596172608782372) (lf 119853210615860) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 48934106587159) (lf 112157703012428) (lf 48934106587159) (lf 48934106587159)) (lf 16040911023)) (node (node (lf 1302559) (lf 3539315) (lf 1302559) (lf 1302559)) (node (lf 855787295844155546) (lf 7516979254) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 68725718605901) (lf 1261594) (lf 68725718605901) (lf 68725718605901)) (lf 7986798679)) (node (node (lf 88858040197222780681601030) (lf 3473791) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 69823216672815) (lf 119860592590926) (lf 69823216672815) (lf 69823216672815)) (node (lf 1908841) (lf 1900648) (lf 1908841) (lf 1908841)) (lf 17114710206))) (node (node (node (lf 1646745) (lf 3359035) (lf 1646745) (lf 1646745)) (node (lf 26941189316623) (lf 12482723892) (lf 26941189316623) (lf 26941189316623)) (node (lf 12322920480632667160590) (lf 17046683744) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 8389500973)) (node (node (lf 5972959257) (lf 3539291) (lf 5972959257) (lf 5972959257)) (node (lf 93696104730989123407855638) (lf 13690830902) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526963769431) (lf 981902372954128470) (lf 66526963769431) (lf 66526963769431)) (lf 62129722695761)) (node (node (lf 105014166282391) (lf 3424633) (lf 105014166282391) (lf 105014166282391)) (node (lf 4094124085) (lf 12483035194) (lf 4094124085) (lf 4094124085)) (node (lf 6510321741) (lf 1359910) (lf 6510321741) (lf 6510321741)) (lf 1693419988264484920)) (node (node (lf 3288670247) (lf 10603642910) (lf 3288670247) (lf 3288670247)) (node (lf 1630279) (lf 13825441870) (lf 1630279) (lf 1630279)) (lf 66528037642341) (lf 3416479)))) (node (node (node (node (lf 286731) (lf 3293455) (lf 286731) (lf 286731)) (node (lf 11342766245) (lf 139649520484396) (lf 11342766245) (lf 11342766245)) (node (lf 6107537483) (lf 14362312790) (lf 6107537483) (lf 6107537483)) (lf 909387)) (node (node (lf 5436088337) (lf 3547567) (lf 5436088337) (lf 5436088337)) (node (lf 97318457409704) (lf 786484) (lf 97318457409704) (lf 97318457409704)) (node (lf 62127843434513) (lf 983152) (lf 62127843434513) (lf 62127843434513)) (lf 8523735143)) (node (node (lf 120409073901723) (lf 3457387) (lf 120409073901723) (lf 120409073901723)) (node (lf 11584834534455804051498) (lf 917558) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 14765744330) (lf 119854284406874) (lf 14765744330) (lf 14765744330)) (lf 203417570656306)) (node (node (lf 10805772432) (lf 3441021) (lf 10805772432) (lf 10805772432)) (node (lf 8389107765) (lf 117661435084876) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401323098192) (lf 1507384) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 1711436585126035516))) (node (node (node (lf 319495) (lf 3309861) (lf 319495) (lf 319495)) (node (lf 3959775243) (lf 119858445107246) (lf 3959775243) (lf 3959775243)) (node (lf 14698537163) (lf 14630715482) (lf 14698537163) (lf 14698537163)) (lf 1958059)) (node (node (lf 84022336846697872777953286) (lf 3244369) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3959857203) (lf 17046683700) (lf 3959857203) (lf 3959857203)) (node (lf 114912791199888) (lf 17046683768) (lf 114912791199888) (lf 114912791199888)) (lf 7449731119)) (node (node (lf 499745) (lf 3482023) (lf 499745) (lf 499745)) (node (lf 103916399583387) (lf 113256140750902) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332555817037) (lf 1146892) (lf 53332555817037) (lf 53332555817037)) (lf 8121147447)) (node (node (lf 10773132750418941878306) (lf 3383707) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 34638576148527) (lf 13691224140) (lf 34638576148527) (lf 34638576148527)) (node (lf 13208400242012188368934) (lf 1556542) (lf 13208400242012188368934) (lf 13208400242012188368934)) (lf 210015244697662))) (node (node (node (lf 1384593) (lf 3309873) (lf 1384593) (lf 1384593)) (node (lf 12550758563) (lf 139649654702126) (lf 12550758563) (lf 12550758563)) (node (lf 130306960629901) (lf 917600) (lf 130306960629901) (lf 130306960629901)) (lf 7584194605)) (node (node (lf 3825410071) (lf 3440987) (lf 3825410071) (lf 3825410071)) (node (lf 34638441930775) (lf 119855089664052) (lf 34638441930775) (lf 34638441930775)) (node (lf 12618104419557713788998) (lf 112158508318796) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 17114718415)) (node (node (lf 88521357615255) (lf 3252619) (lf 88521357615255) (lf 88521357615255)) (node (lf 103366643761306) (lf 8322285622) (lf 103366643761306) (lf 103366643761306)) (node (lf 6241869901) (lf 103364830920736) (lf 6241869901) (lf 6241869901)) (lf 7986798647)) (node (node (lf 88859811084653856798556166) (lf 3506559) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 105015911243935) (lf 13825212494) (lf 105015911243935) (lf 105015911243935)) (lf 66527500755045) (lf 2089150))) (node (node (node (lf 81604190059559036492267526) (lf 3391803) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 34637904994319) (lf 13690830900) (lf 34637904994319) (lf 34637904994319)) (node (lf 53331750412365) (lf 17046683748) (lf 53331750412365) (lf 53331750412365)) (lf 15906480301)) (node (node (lf 14563942553) (lf 3318163) (lf 14563942553) (lf 14563942553)) (node (lf 66524279136309) (lf 13825065014) (lf 66524279136309) (lf 66524279136309)) (node (lf 1558296054712647754) (lf 1035945568885276758) (lf 1558296054712647754) (lf 1558296054712647754)) (lf 62129454063665)) (node (node (lf 105014166282383) (lf 3449251) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723570860085) (lf 12483231802) (lf 68723570860085) (lf 68723570860085)) (node (lf 8389402717) (lf 103365904662576) (lf 8389402717) (lf 8389402717)) (lf 1693419988264353848)) (node (node (lf 7046766631) (lf 10604183582) (lf 7046766631) (lf 7046766631)) (node (lf 56630687948871) (lf 139651802185806) (lf 56630687948871) (lf 56630687948871)) (lf 128108541313192) (lf 3514795)))) (node (node (node (node (lf 286739) (lf 3227927) (lf 286739) (lf 286739)) (node (lf 15637749927) (lf 11677368366) (lf 15637749927) (lf 15637749927)) (node (lf 6107553867) (lf 139652339056726) (lf 6107553867) (lf 6107553867)) (lf 909355)) (node (node (lf 11879587985) (lf 3457357) (lf 11879587985) (lf 11879587985)) (node (lf 97318457409680) (lf 819252) (lf 97318457409680) (lf 97318457409680)) (node (lf 62128917192781) (lf 1015920) (lf 62128917192781) (lf 62128917192781)) (lf 7449927759)) (node (node (lf 270363) (lf 3285391) (lf 270363) (lf 270363)) (node (lf 11584834534455804051482) (lf 983094) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 120960977551514) (lf 119855089713242) (lf 120960977551514) (lf 120960977551514)) (lf 8523817079)) (node (node (lf 1335331) (lf 3473789) (lf 1335331) (lf 1335331)) (node (lf 8389107757) (lf 13690994764) (lf 8389107757) (lf 8389107757)) (node (lf 1585320401323098144) (lf 114361826410556) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 1711436585126035516))) (node (node (node (lf 1368199) (lf 3227943) (lf 1368199) (lf 1368199)) (node (lf 11745468587) (lf 11677728814) (lf 11745468587) (lf 11745468587)) (node (lf 1679437) (lf 14630748250) (lf 1679437) (lf 1679437)) (lf 1663147)) (node (node (lf 84023517438318590189256710) (lf 3424599) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3959873587) (lf 113256140750900) (lf 3959873587) (lf 3959873587)) (node (lf 6107619411) (lf 17046683772) (lf 6107619411) (lf 6107619411)) (lf 17114718439)) (node (node (lf 4093911053) (lf 3359091) (lf 4093911053) (lf 4093911053)) (node (lf 104466222637226) (lf 117654187327542) (lf 104466222637226) (lf 104466222637226)) (node (lf 68725987057755) (lf 1163278) (lf 68725987057755) (lf 68725987057755)) (lf 8523800663)) (node (node (lf 10773348923201055662114) (lf 3408255) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 69823216705591) (lf 139651667968076) (lf 69823216705591) (lf 69823216705591)) (node (lf 130857454854342) (lf 1704016) (lf 130857454854342) (lf 130857454854342)) (lf 210015244632126))) (node (node (node (lf 1646737) (lf 3424565) (lf 1646737) (lf 1646737)) (node (lf 1417261) (lf 1035923579323858990) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 983136) (lf 1695823) (lf 1695823)) (lf 8389501029)) (node (node (lf 5972893719) (lf 3473755) (lf 5972893719) (lf 5972893719)) (node (lf 31339772698647) (lf 7516979252) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104419007622332438) (lf 981897974907617358) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 17114718383)) (node (node (lf 88521357615247) (lf 3375481) (lf 88521357615247) (lf 88521357615247)) (node (lf 104466155389082) (lf 113262180548666) (lf 104466155389082) (lf 104466155389082)) (node (lf 8389369947) (lf 1310752) (lf 8389369947) (lf 8389369947)) (lf 7986667575)) (node (node (lf 783718705347707014) (lf 1015815) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 140200551866527) (lf 13825343566) (lf 140200551866527) (lf 140200551866527)) (lf 66528037642343) (lf 17114710206))) (node (node (node (lf 81605370723245044590043142) (lf 3440955) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 8781505959783715651726) (lf 13825065012) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62127843434573) (lf 15436021862) (lf 62127843434573) (lf 62127843434573)) (lf 7584211047)) (node (node (lf 1269787) (lf 3375457) (lf 1269787) (lf 1269787)) (node (lf 1515688) (lf 14362001462) (lf 1515688) (lf 1515688)) (node (lf 1558296054712647706) (lf 117655261151318) (lf 1558296054712647706) (lf 1558296054712647706)) (lf 13577312605488510992464)) (node (node (lf 6509830175) (lf 3375485) (lf 6509830175) (lf 6509830175)) (node (lf 4094124077) (lf 12483264570) (lf 4094124077) (lf 4094124077)) (node (lf 8389369933) (lf 1441840) (lf 8389369933) (lf 8389369933)) (lf 208915598770268)) (node (node (lf 3825541157) (lf 11543150636) (lf 3825541157) (lf 3825541157)) (node (lf 127008023109831) (lf 119861129461846) (lf 127008023109831) (lf 127008023109831)) (lf 909421) (lf 3383707)))) (node (node (node (node (lf 122887) (lf 3277079) (lf 122887) (lf 122887)) (node (lf 3959791659) (lf 11677384750) (lf 3959791659) (lf 3959791659)) (node (lf 13893214411) (lf 14630518874) (lf 13893214411) (lf 13893214411)) (lf 614443)) (node (node (lf 188435) (lf 3408207) (lf 188435) (lf 188435)) (node (lf 97318457376912) (lf 917556) (lf 97318457376912) (lf 97318457376912)) (node (lf 101553901283135817486237712) (lf 17046683760) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 8523735119)) (node (node (lf 221197) (lf 3408241) (lf 221197) (lf 221197)) (node (lf 11584825526706189451290) (lf 1015862) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 14698496154) (lf 126452159529056) (lf 14698496154) (lf 14698496154)) (lf 8121147495)) (node (node (lf 2617548835) (lf 3506557) (lf 2617548835) (lf 2617548835)) (node (lf 1548474) (lf 13691125836) (lf 1548474) (lf 1548474)) (node (lf 1585320401323032608) (lf 120958896275516) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 210015244697710))) (node (node (node (lf 9740205152083657228294) (lf 3260711) (lf 9740205152083657228294) (lf 9740205152083657228294)) (node (lf 12550774955) (lf 11677925422) (lf 12550774955) (lf 12550774955)) (node (lf 100344827939109294114947084) (lf 139652607492186) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 130857723052202)) (node (node (lf 118208171548823) (lf 3359067) (lf 118208171548823) (lf 118208171548823)) (node (lf 3825639461) (lf 117654187327540) (lf 3825639461) (lf 3825639461)) (node (lf 1761367) (lf 981896877275037772) (lf 1761367) (lf 1761367)) (lf 16040911055)) (node (node (lf 499725) (lf 3424627) (lf 499725) (lf 499725)) (node (lf 104466222637210) (lf 126450683084854) (lf 104466222637210) (lf 104466222637210)) (node (lf 6510321755) (lf 1228822) (lf 6510321755) (lf 6510321755)) (lf 8523800631)) (node (node (lf 56628540203047) (lf 3441023) (lf 56628540203047) (lf 56628540203047)) (node (lf 69823216705583) (lf 117661569302606) (lf 69823216705583) (lf 69823216705583)) (node (lf 130857387475110) (lf 1802332) (lf 130857387475110) (lf 130857387475110)) (lf 2089198))) (node (node (node (lf 1384601) (lf 3424567) (lf 1384601) (lf 1384601)) (node (lf 103915728511117) (lf 442420) (lf 103915728511117) (lf 103915728511117)) (node (lf 12322920481182758551622) (lf 1015904) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 8389501005)) (node (node (lf 3825475609) (lf 3490139) (lf 3825475609) (lf 3825475609)) (node (lf 93696104730989123407855654) (lf 8322285620) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14497276054) (lf 1035941170838765646) (lf 14497276054) (lf 14497276054)) (lf 16040714415)) (node (node (lf 105014166282395) (lf 3408249) (lf 105014166282395) (lf 105014166282395)) (node (lf 1548349) (lf 117660227125306) (lf 1548349) (lf 1548349)) (node (lf 68725987057741) (lf 1343524) (lf 68725987057741) (lf 68725987057741)) (lf 1693419988264484952)) (node (node (lf 1035920284480454790) (lf 10603626526) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 140200551768223) (lf 13825409102) (lf 140200551768223) (lf 140200551768223)) (lf 62129454243881) (lf 17114710206))) (node (node (node (lf 113811198828687) (lf 3473723) (lf 113811198828687) (lf 113811198828687)) (node (lf 62125695688749) (lf 14362001460) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843434569) (lf 15436054630) (lf 62127843434569) (lf 62127843434569)) (lf 8523751535)) (node (node (lf 3959676955) (lf 3490145) (lf 3959676955) (lf 3959676955)) (node (lf 1515672) (lf 14630469686) (lf 1515672) (lf 1515672)) (node (lf 1558296054712582170) (lf 117656066457686) (lf 1558296054712582170) (lf 1558296054712582170)) (lf 974931)) (node (node (lf 10805821592) (lf 3391869) (lf 10805821592) (lf 10805821592)) (node (lf 8389107771) (lf 139650460008506) (lf 8389107771) (lf 8389107771)) (node (lf 14832853197) (lf 103366441533496) (lf 14832853197) (lf 14832853197)) (lf 208915598770236)) (node (node (lf 3825606697) (lf 117659287601196) (lf 3825606697) (lf 3825606697)) (node (lf 7047094345) (lf 14362214486) (lf 7047094345) (lf 7047094345)) (lf 893003) (lf 3227913)))))
set_option maxRecDepth 524288 in
private def p9227 : Prog := (q (q (ReplayFast.packedGroup 6 0x3941a240af810602bc12a40e5829e050a037c0eb00dd009e0d0802680730394071827c806f00e401b81da811b04b40aa818c80e306440f1400d801a023403a401b80e2006a0a5c155029e054c199414382b2056c19740c98192039a04fc09f064d003e007832a813f0a4c04f8282819f05bc067407d834e01f206ac0e301a90506096814080df074c03741318432031a06ac19103bd024e04980d4817f04b40e680be825705740cb81e482470724122400f801e0b2207ec12b01f904060d481e681ff02240b540ef839e0b12076c19f03d903060cb814b037e096412540b182aa02b203ec1c503cd0016102820d0009003e196800b05be0c9c0c880c101620a0c047819b00fa0774007826505f609041bf832102d2050c149407d82b60c62007c32703220774132823b064e0644007807d063102c607280b08123024407f40b1864e064405881de81830bb40ae825b0163098c10a800f01060aaa056c12d0491002e005832d01be030405880ac8173010405bc14f019902b6030818880df02b40378076816302ec155407d834204840de407b81760a1203bc0ad0455003e18d8179064d002e116800f04da086c03e826f042a085c07681cb015a0aa405d8083017202dc03d800a807f02ec15440278246045a005c26f042a076c136821b0422036401f80ef016201dc00581310412009a033c1970201003e06f800e8017019c00540c38272058a054c0410619003e0e5800e80db05d4043400b8416070c00580a900d9003e05680ed001e077c0c2800f0185061612e818506f20e1206ec263018901f606e807c80df01bc10e8217016d05a60378168833b08bc095838a831f067c1c540ef81de06a404482948317069c179416b820a05aa07ec1a703cd00ee07e81af007501de03b823f044209bc0c7418981ce0d820bec1ad03e905be0b780d482af03d4021815681ef03dc00c40af839602ba0b6c1ad02d905ce0d28105031105be04780e881a3024407980d0820304040c4416b83560622038c071041e081a0b4c19d02ea071c0b5409d839602720a0c1050281055e06a818b03ed030e0ab81e8807f02ac06c803e810702ec0e581d880fb02b4041406b80fa01aa054c1c702e5021e0d28168804f00c40134083810e03b40614035808204fa007c17d03020a52004c009006a003a034c0690105005e0f280a906f5004e00b8012803306cc0fb401580320052031c0bb0581004e0098062819b041409f40858126033201dc16f010a05b2012c025007505360e6812d029906de0ab81e6829b053405f418d83ba0e0c12440a5836602920b8c1710379051e0a38043031a03520c7c1e9030a030a057c0a9049901ae057806a8287041c0db818e81a7024c06940058036001403841098212050a00ac01500c506d60da81f581ee07d20c7c19b031d06ee0dd8370814f0094053801700c5020e0418074852b07a41ba80c284d7023c0684183832e078a09dc1bf030604ea129c1cf05850276054823e811b023404e418f811a063a109c1970661049e0d48294818b038c0f0403f807e031207fc1b7031d020607f80810426049a0cac19503b907be0d681ee817f02fc09d817f030607740d881e682af06c40ef411b82ae09ac08d825304cd0216042807483cb038c0f2425783f2095a0b9c17303b10dce04880cc8207052c081825e8287057c0a1424b8296092a135c15704b7065c0ee402d823600b2128c19702a2094412cc38303b9094e0fd816284a304b40a8824b820604ea124c1050275091609c81d682d307440b4407383220e22016c1a506e5009e004802680570024016401b801200aa003c00700350076003801c8017002c0394071801601c2107c245041d0836129820c840b094c10241898496062211dc24b0491085612d82588423096c10a420b847608420e1c23b041501de12881c2801b003403b401f836e007a127c1a7071501d60068074847b0c94148809f050100ee01d8062845f04b409e4229849608a210cc393043108ae04480eb018507fe117826b047a058a0ccc14d0331003e12981ff001d084e115800e8407084c11d8202804f009c016421784b6085a11fc25b049e070a115c1ff04a608aa0f8c1ad03e108b6076823e8447096c116422184460882120c24b04810e16076838484d30de412e425f825a04ea0b4c0fb02d10516084815f0289090e0cf81e68313090c0c441f983f2097a0fec26903fa09741c3439383fa09740ef439184d608ba11fc1cf03d508c6134826d03fa07e412e8231072107ee0fd823e872304fc0bf81dc833306641c681e6814b03d40fb40a3814a004c05141478086051a1c7c1a9039e03c40f4438d8362078a11bc1fb046d0dde12e81fd045e09a41bb426184c208c2095c12b04610e2e0e681e6844b092c112438984d207f412e815103b9007e00f809101e602720d8c1b104d10e1e0aa81e0870b02b40614383845e06c6135825c80ef01d40d8807687030094031437f835e041c0c7437d845e07f412e81e486f70974126c1fd049a070a1bcc26b043104ae0fc826c825304a400a812a821f046c080810e82cf046c0b34377834e04140f381bf0275042e085814286eb09b410dc261043502fe117823103fa07e412e826d03ba05f40f340bd8216051a030c0bf002e02f202fc26b04d1004602f801100c10dce08080fb022d) (ReplayFast.packedGroup 6 0x1c013809d01360ca401f8008805b012c1b44027813a053c00dc31500c60a8a00cc28700f60a3a00bc1c501dd002e04e800f00de001a004c2c7057e0aec04d82c8800f02fc17b4005800e0a7c00382a9001600140ad80070012005c15080b1046e099c0ca82a4802f055c0da80e705320a5c14280df011201dc0d58367043e057c033829a800b001414e8007800a002400382ef00160c0c0ad80e303c209741c8801705fa02dc05c803d05ae03d40674017800e0c0c18080e30012055c07382bd00c201ca003c019000a002c00b8009004e039c06c82dd01560c94005805103420484016830d00da02a40038105003608e411382470442045c06380f9030205c40b6402d86ca0424094402782ae048c186832901020484192401981c6002c0ad8017014209741c880b1004e002400b800b02b6028412e801901ce0de4071836700c2057c1af802d027202ec08d82b8805b038c16d82c505d201dc016828f02fa0c7200cc0170016028412e8391016200240ab80190611009e185813900810066050825d072202c40ab826703f6056c09080c30615005e00282f901c60014005815b0012028412e8391004e005c16a810900320bc200bc15b02ae0bc4096825f02fe005c15d402785c200d4178815701ce0bd404c812906c90026004829f00120aa4004800b004e0aac0a681090541009e002800b0012056c155829d0536093c0cb827104da09cc11281f903f6043c0c1804d02cd006e0a7801a80130014005800f006e0bbc181830102b6009c0044037801e0014005805f05f20ca4127813904de085401b82c680bf056c062826304ba085402f824f05ee04e401b82ba805b01f4016402381060cb2002c00b00e200140a4810b00450016002807105520a5c05280f705320a1406f807704d20782039c0bb06c101c604680a50009010618682bf01ca0782011c15b029e0aca002c00b000a01cc08480230082028a011c30500e20c3a002c005016a003c039800b004601e406c808b064a0b7418680a90199001605a800f00e6066c083800b022a023c048837f000a008e17e808705fd0016011810d039a079c1378273042a07ec09180bd0272059403c800502c501e615080790551001609181cd01aa09d4002831e817b0ca403c830a816b0424039c00b001e02d405e807281ab0734062825d029a017c080828a81470bfc13f829f01c20bf40cf8303023a0662043c1070336021c048830305ae036c0c88130810f021c1814041807203a4045830d064a033401e80a30082034416e40a3814608f41ad408b82b6050c04540cd829e04ea060c0d90532037c154404f809e0d2a010c35d06b20d8c1a68021069d01ce17e830305c60bfc03980c1048502f60938153031e09b413081f901aa040a05ac0bd008602be073809f811a0a6415480df06d1023607380d906d101c614183270326053c15580e101d20cb4038808d04ba04c41c882df045e00f4068409d85420afc05d830a810f021c14f408d81d2028c04f835a810f05540628079010d022e184807905fd021e12e805f057a0e3c1444083852203c4163407d844e07e4095406f81fa0332013c0e3053d002603e81b103c1001e186831f05f203ec0d281d1025a041405a8235046608a412082230232045c0138087026604d40dc811f02ee002407f81730402022c003406d85f202d4186401980820554098817f027d002e005806f02ae0c5400c833d06920d0c15a8155025a0b4404e80dc803301bc09e8019068e0c540ba800b02ae0d1419f812d056e02bc1694019827a0c54005806f02ae03d400c819101da0354132826304820854046806d02ea020a09ec00b00de03d40f8413183be09741c8804102aa04fc09e8187038204c2046c19102820cec046833680db0b34165806d059d03b615782b1011a0ab2037c00b062a03b40da81ef00dd005e0ea801680170c64005814b024a0c5c1838313028b07f4121400b8016010c0928145017a052c0c5831702a206da0a0c339068201b419a40b580820502037c2d905460b04188806f051901fe02583548043008405a401d80fe0072056c161015a0dba0a9c2ff02a60c92081c2eb061a040c181415385ce094418440db86060b5c06d829e82a30644109414b839a073c1664127824e0a9c11b8273031d04ee0cf819c824f0a84081829a824b0c5c07182a2807300e414080e10551048e0ad814f061904760e782bc8017002c18a40ed862e0b6406d82a280170b0400582d881d70c8c16180bb054d011e1a880470695039612b8036817f0aec05d829c80df02ec03740b381ea07ca050c15b0189026e1bb81e0809301241aa4045808a0d52024c049069501160228350803b026c010801d04060282018c36d03760d72000c34f06c60d341b5835d06b200c40598000813302fc04c40018042000204cc09905c902d601980b50001036606c80e305b902b6072815b015902fe090812505c102b61728151060d026608e82f2800302640004081827207fc056401b84360984020801b027a061c075407982aa02fa01bc0bb0396076a01ac19706fa040a002c139024605d400240238346067c093401b829e00d2002c02303b6075c01b8080800703b40f581ed046e04ea000c079000a080400380010006006a076c27303d609cc0768252828706441c6818e81d7070406340e58296)) (q (ReplayFast.packedGroup 3 0x4440bd8030801304bc028805900b603cc1a78021006600a403a8069005601941ab8209038601aa000c003002601441b480c100720024029805700aa0214006800080130da406080390006004c02880d101a609ac03a805900b60082001c045000607cc05980c9013d000e022800b01ae039c07480cb0086002400f8363001e005c075809d0046000a005c369008a027c021803d06c604940918039011e003c00b80eb013a002c0cf801f03ce013c056836f003209c4118811306fe090401a4023828a008a001c009013a009c007800304e202b40fe824101d600640cd837f006b0ca418f8169058d00261b18007801e) (q (ReplayFast.packedGroup 2 0x4da003c0030002027c05380f306e5000e000800301d2025c024400380fe00b41a94001800202cc057400186c6000407380090086000c02a805701d2025406b8051000e04541ae836b003a0d32004c363000203a404a800501ce035c001801500260d4400481470126001c01380ad008e03ac00f803b06de) (ReplayFast.packedGroup 1 0x6106c6000400d805d00a200441aa4001800209dc13d80bb04f100060308007000203a404b8005000600bc1c08048800700040028003004a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9227 : (runProg 5 (evenMask 217) (s9227,get4 s9227 0) p9227).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6707 := (m.poolC false [46, 63] [60] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h32 h47 h64 h74 h78 h91 h96 h106 h111 h112 h120 h122
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u128 := (R (R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124) u126 126)
  have u49 := (R (R (R (R Z6705 u47 47) u64 64) u111 111) u128 128)
  have u61 := (R (R (R (R Z6707 u47 47) u64 64) u111 111) u128 128)
  have u10 := (R (R (R (R (R Z7171 u47 47) u64 64) u74 74) u111 111) u128 128)
  have u2 := (R u10 (R u4 (R u1 Z37 1) 4) 10)
  have good : Claims4 f s9227 := ⟨⟨⟨⟨⟨(R u1 Z12 1),Z3385,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z990 4),(R (R (R Z5125 u32 32) u96 96) u126 126),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1874 53),(R (R (R Z5622 u32 32) u96 96) u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u53 Z2725 53)⟩,⟨⟨(R u4 Z340 4),Z3596,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1203 u32 32),(R (R (R Z5344 u32 32) u90 90) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2038,(R (R Z5646 u32 32) u96 96),Z2038,Z2038⟩,(R u53 Z2809 53)⟩,⟨⟨(R u14 Z609 14),Z3789,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1447,(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),Z1447,Z1447⟩,⟨(R (R Z2321 u47 47) u61 61),(R Z5818 u112 112),(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,(R u57 Z2928 57)⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),Z3875,(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨(R u14 Z1517 14),(R (R Z5587 u32 32) u96 96),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R (R (R Z2398 u78 78) u112 112) u126 126),(R (R Z7696 u64 64) u128 128),(R (R (R Z2398 u78 78) u112 112) u126 126),(R (R (R Z2398 u78 78) u112 112) u126 126)⟩,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3428,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1038 53),(R (R Z5238 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1905 117),(R (R (R Z5628 u32 32) u96 96) u120 120),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R (R u53 (R Z2736 u49 49) 53) u61 61)⟩,⟨⟨(R u1 Z398 1),Z3684,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1239 57),(R (R (R (R Z5350 u32 32) u90 90) u96 96) u126 126),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2077 u112 112) u120 120),(R (R (R (R Z5650 u32 32) u96 96) u124 124) u126 126),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,(R u53 Z2821 53)⟩,⟨⟨(R u14 (R u10 Z663 10) 14),Z3829,(R u14 (R u10 Z663 10) 14),(R u14 (R u10 Z663 10) 14)⟩,⟨Z1476,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1476,Z1476⟩,⟨Z2348,(R (R (R Z5848 u112 112) u120 120) u126 126),Z2348,Z2348⟩,(R u57 Z3002 57)⟩,⟨⟨(R u65 Z840 65),Z3880,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126),(R (R (R Z5595 u32 32) u96 96) u124 124),(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126),(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126)⟩,⟨(R Z2634 u49 49),(R (R (R (R Z7767 u47 47) u64 64) u111 111) u128 128),(R Z2634 u49 49),(R Z2634 u49 49)⟩,(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3505,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u117 Z1064 117),(R (R (R Z5245 u32 32) u96 96) u126 126),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1965,(R (R (R Z5633 u32 32) u96 96) u112 112),Z1965,Z1965⟩,(R u53 Z2755 53)⟩,⟨⟨(R u10 (R u4 Z548 4) 10),Z3735,(R u10 (R u4 Z548 4) 10),(R u10 (R u4 Z548 4) 10)⟩,⟨(R Z1310 u58 58),(R (R Z5390 u90 90) u112 112),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2193,(R (R Z5689 u112 112) u120 120),Z2193,Z2193⟩,(R u117 Z2845 117)⟩,⟨⟨Z705,Z3841,Z705,Z705⟩,⟨(R Z1497 u125 125),(R (R (R Z5490 u91 91) u112 112) u120 120),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2356,(R (R (R (R Z7396 u47 47) u64 64) u111 111) u128 128),Z2356,Z2356⟩,(R u57 Z3013 57)⟩,⟨⟨Z938,Z3884,Z938,Z938⟩,⟨Z1571,(R (R Z5600 u32 32) u96 96),Z1571,Z1571⟩,⟨Z2666,(R (R (R (R Z7852 u47 47) u64 64) u111 111) u128 128),Z2666,Z2666⟩,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3589,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1135,(R (R (R Z5327 u32 32) u90 90) u96 96),Z1135,Z1135⟩,⟨(R Z2003 u47 47),(R (R (R Z5637 u32 32) u96 96) u112 112),(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R u53 Z2762 53)⟩,⟨⟨(R u4 Z564 4),Z3741,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1364,(R (R (R Z5431 u32 32) u91 91) u96 96),Z1364,Z1364⟩,⟨Z2248,(R Z5789 u112 112),Z2248,Z2248⟩,Z2871⟩,⟨⟨Z737,Z3860,Z737,Z737⟩,⟨(R u14 Z1506 14),(R (R (R Z5514 u32 32) u96 96) u112 112),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u14 Z2363 14),(R (R (R (R Z7631 u47 47) u64 64) u111 111) u128 128),(R u14 Z2363 14),(R u14 Z2363 14)⟩,(R (R Z3074 u58 58) u64 64)⟩,⟨⟨(R u4 Z976 4),(R (R (R Z4953 u32 32) u91 91) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1765,(R (R (R Z5606 u32 32) u96 96) u126 126),Z1765,Z1765⟩,Z2677,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3388,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z999 68),(R (R Z5126 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1879 53),(R (R (R Z5623 u32 32) u96 96) u126 126),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u53 Z2728 53)⟩,⟨⟨(R u4 Z352 4),Z3620,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R (R (R Z5345 u32 32) u90 90) u96 96) u112 112),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2040,(R (R (R (R Z5647 u32 32) u96 96) u120 120) u124 124),Z2040,Z2040⟩,(R u53 Z2817 53)⟩,⟨⟨Z641,Z3806,Z641,Z641⟩,⟨(R Z1469 u61 61),(R (R (R (R Z5439 u32 32) u91 91) u96 96) u120 120),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R (R (R Z2342 u105 105) u111 111) u125 125),(R (R Z5819 u112 112) u120 120),(R (R (R Z2342 u105 105) u111 111) u125 125),(R (R (R Z2342 u105 105) u111 111) u125 125)⟩,(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u61 61)⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),Z3876,(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u14 Z1519 14),(R (R Z5589 u32 32) u96 96),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R (R Z2475 u47 47) u64 64),(R (R (R (R Z7731 u47 47) u64 64) u111 111) u128 128),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3495,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1043 53),(R (R Z5239 u32 32) u96 96),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1911 117),(R (R (R Z5629 u32 32) u96 96) u124 124),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u117 Z2745 117)⟩,⟨⟨Z514,Z3691,Z514,Z514⟩,⟨(R u57 Z1242 57),(R (R (R Z5351 u32 32) u90 90) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2080 u112 112) u120 120),(R (R (R Z5651 u32 32) u96 96) u124 124),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,(R u53 Z2822 53)⟩,⟨⟨(R u14 (R u10 Z664 10) 14),Z3830,(R u14 (R u10 Z664 10) 14),(R u14 (R u10 Z664 10) 14)⟩,⟨Z1481,(R (R Z5457 u91 91) u112 112),Z1481,Z1481⟩,⟨Z2350,(R (R (R (R Z6882 u47 47) u64 64) u111 111) u128 128),Z2350,Z2350⟩,(R u57 Z3003 57)⟩,⟨⟨(R Z885 u2 2),Z3881,(R Z885 u2 2),(R Z885 u2 2)⟩,⟨Z1564,(R (R (R Z5596 u32 32) u96 96) u126 126),Z1564,Z1564⟩,⟨(R Z2635 u49 49),(R (R (R (R Z7795 u47 47) u64 64) u111 111) u128 128),(R Z2635 u49 49),(R Z2635 u49 49)⟩,(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3550,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u117 Z1067 117),(R (R Z5246 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1970,(R (R (R (R Z5634 u32 32) u96 96) u112 112) u120 120),Z1970,Z1970⟩,(R u53 Z2757 53)⟩,⟨⟨(R u4 Z554 4),Z3737,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1347,(R (R Z5395 u90 90) u126 126),Z1347,Z1347⟩,⟨(R Z2210 u47 47),(R (R Z5691 u112 112) u126 126),(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u117 Z2846 117)⟩,⟨⟨Z732,Z3854,Z732,Z732⟩,⟨(R (R Z1498 u89 89) u125 125),(R (R (R Z5492 u91 91) u112 112) u126 126),(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨(R u14 Z2357 14),(R (R Z7452 u64 64) u128 128),(R u14 Z2357 14),(R u14 Z2357 14)⟩,(R u57 Z3014 57)⟩,⟨⟨Z940,Z3885,Z940,Z940⟩,⟨Z1593,(R (R (R Z5601 u32 32) u96 96) u112 112),Z1593,Z1593⟩,Z2668,(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨Z302,Z3591,Z302,Z302⟩,⟨Z1137,(R (R (R Z5340 u32 32) u90 90) u96 96),Z1137,Z1137⟩,⟨Z2032,(R (R (R Z5642 u32 32) u96 96) u114 114),Z2032,Z2032⟩,(R u117 Z2789 117)⟩,⟨⟨(R u68 Z590 68),Z3756,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1398,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1398,Z1398⟩,⟨(R (R Z2316 u47 47) u61 61),(R Z5797 u112 112),(R (R Z2316 u47 47) u61 61),(R (R Z2316 u47 47) u61 61)⟩,Z2878⟩,⟨⟨Z739,Z3861,Z739,Z739⟩,⟨Z1507,(R (R (R Z5518 u32 32) u96 96) u124 124),Z1507,Z1507⟩,⟨(R u14 Z2364 14),(R (R Z7651 u64 64) u128 128),(R u14 Z2364 14),(R u14 Z2364 14)⟩,(R (R Z3075 u58 58) u64 64)⟩,⟨⟨(R u4 Z980 4),(R (R (R Z4988 u32 32) u96 96) u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1782,(R (R Z5607 u32 32) u96 96),Z1782,Z1782⟩,(R (R Z2717 u120 120) u124 124),Z3337⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3425,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1006 68),(R (R (R Z5195 u32 32) u90 90) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1885 53),(R (R Z5624 u32 32) u96 96),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u53 Z2729 53)⟩,⟨⟨(R u68 Z377 68),Z3675,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R (R (R Z5346 u32 32) u90 90) u96 96) u114 114),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2044,(R (R (R (R Z5648 u32 32) u96 96) u120 120) u126 126),Z2044,Z2044⟩,(R u53 Z2818 53)⟩,⟨⟨(R u14 (R u10 Z653 10) 14),Z3823,(R u14 (R u10 Z653 10) 14),(R u14 (R u10 Z653 10) 14)⟩,⟨(R Z1470 u61 61),(R (R (R (R Z5440 u32 32) u91 91) u96 96) u124 124),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R (R Z2346 u105 105) u125 125),(R (R Z5821 u112 112) u126 126),(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,(R u57 Z3000 57)⟩,⟨⟨Z811,Z3877,Z811,Z811⟩,⟨(R u14 Z1520 14),(R (R (R Z5591 u32 32) u96 96) u112 112),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R (R Z2477 u47 47) u64 64),(R (R Z7756 u47 47) u111 111),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3501,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1053 117),(R (R (R Z5240 u32 32) u96 96) u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1924,(R (R (R Z5630 u32 32) u96 96) u126 126),Z1924,Z1924⟩,(R u117 Z2751 117)⟩,⟨⟨Z515,Z3719,Z515,Z515⟩,⟨(R u57 Z1248 57),(R (R Z5366 u90 90) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2095 57),(R (R (R Z5652 u32 32) u96 96) u126 126),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u117 Z2843 117)⟩,⟨⟨(R u14 Z666 14),Z3833,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R (R Z1495 u89 89) u125 125),(R (R Z5474 u91 91) u112 112),(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨Z2351,(R (R (R (R Z7035 u47 47) u64 64) u111 111) u128 128),Z2351,Z2351⟩,(R u57 Z3011 57)⟩,⟨⟨(R Z887 u2 2),Z3882,(R Z887 u2 2),(R Z887 u2 2)⟩,⟨Z1566,(R (R Z5597 u32 32) u96 96),Z1566,Z1566⟩,⟨(R (R Z2660 u113 113) u123 123),(R (R (R (R Z7841 u47 47) u64 64) u111 111) u128 128),(R (R Z2660 u113 113) u123 123),(R (R Z2660 u113 113) u123 123)⟩,(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3566,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1076,(R Z5303 u120 120),Z1076,Z1076⟩,⟨Z1977,(R (R (R (R Z5635 u32 32) u96 96) u112 112) u124 124),Z1977,Z1977⟩,(R u53 Z2758 53)⟩,⟨⟨(R u4 Z555 4),Z3738,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1349,(R (R (R Z5399 u90 90) u112 112) u120 120),Z1349,Z1349⟩,⟨(R Z2215 u47 47),(R Z5725 u112 112),(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R u117 Z2847 117)⟩,⟨⟨Z733,Z3858,Z733,Z733⟩,⟨(R (R Z1499 u89 89) u125 125),(R (R Z5510 u32 32) u96 96),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨(R u14 Z2358 14),(R (R (R (R Z7487 u47 47) u64 64) u111 111) u128 128),(R u14 Z2358 14),(R u14 Z2358 14)⟩,(R u57 Z3015 57)⟩,⟨⟨(R Z964 u91 91),(R (R (R Z4463 u32 32) u96 96) u126 126),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1595,(R (R (R Z5604 u32 32) u96 96) u120 120),Z1595,Z1595⟩,Z2671,(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩,⟨⟨⟨Z306,Z3593,Z306,Z306⟩,⟨Z1179,(R (R (R Z5341 u32 32) u90 90) u96 96),Z1179,Z1179⟩,⟨Z2033,(R (R (R Z5644 u32 32) u96 96) u124 124),Z2033,Z2033⟩,(R u53 Z2807 53)⟩,⟨⟨Z599,Z3758,Z599,Z599⟩,⟨(R (R (R (R Z1442 u90 90) u91 91) u96 96) u124 124),(R (R (R Z5434 u32 32) u91 91) u96 96),(R (R (R (R Z1442 u90 90) u91 91) u96 96) u124 124),(R (R (R (R Z1442 u90 90) u91 91) u96 96) u124 124)⟩,⟨(R (R Z2318 u47 47) u61 61),(R (R Z5798 u112 112) u120 120),(R (R Z2318 u47 47) u61 61),(R (R Z2318 u47 47) u61 61)⟩,(R Z2880 u64 64)⟩,⟨⟨(R u14 Z762 14),Z3873,(R u14 Z762 14),(R u14 Z762 14)⟩,⟨(R u14 Z1508 14),(R (R (R Z5519 u32 32) u96 96) u126 126),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R u14 Z2368 14),(R (R (R (R Z7686 u47 47) u64 64) u111 111) u128 128),(R u14 Z2368 14),(R u14 Z2368 14)⟩,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u4 Z984 4),(R (R (R Z5075 u32 32) u90 90) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1808,(R (R Z5617 u32 32) u96 96),Z1808,Z1808⟩,(R u53 Z2721 53),Z3341⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3427,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1032 53),(R (R (R Z5209 u32 32) u91 91) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1900 117),(R (R (R Z5625 u32 32) u96 96) u112 112),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u53 Z2735 53)⟩,⟨⟨(R u10 (R u1 Z389 1) 10),Z3682,(R u10 (R u1 Z389 1) 10),(R u10 (R u1 Z389 1) 10)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R (R (R Z5348 u32 32) u90 90) u96 96) u120 120),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2053,(R (R (R Z5649 u32 32) u96 96) u120 120),Z2053,Z2053⟩,(R u53 Z2820 53)⟩,⟨⟨(R u14 (R u10 Z657 10) 14),Z3827,(R u14 (R u10 Z657 10) 14),(R u14 (R u10 Z657 10) 14)⟩,⟨(R Z1472 u61 61),(R (R (R (R Z5441 u32 32) u91 91) u96 96) u126 126),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R (R Z2347 u105 105) u111 111) u125 125),(R (R Z5845 u112 112) u126 126),(R (R (R Z2347 u105 105) u111 111) u125 125),(R (R (R Z2347 u105 105) u111 111) u125 125)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u1 Z814 1),Z3878,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126),(R (R (R Z5594 u32 32) u96 96) u120 120),(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126),(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126)⟩,⟨(R (R Z2478 u47 47) u64 64),(R (R Z7763 u47 47) u111 111),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u4 (R Z158 u2 2) 4),Z3503,(R u4 (R Z158 u2 2) 4),(R u4 (R Z158 u2 2) 4)⟩,⟨(R u117 Z1058 117),(R (R (R Z5244 u32 32) u96 96) u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1948,(R (R Z5631 u32 32) u96 96),Z1948,Z1948⟩,(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨Z526,Z3733,Z526,Z526⟩,⟨(R u10 Z1302 10),(R (R Z5383 u90 90) u112 112),(R u10 Z1302 10),(R u10 Z1302 10)⟩,⟨Z2189,(R Z5685 u126 126),Z2189,Z2189⟩,(R u117 Z2844 117)⟩,⟨⟨(R u14 (R u10 Z669 10) 14),Z3837,(R u14 (R u10 Z669 10) 14),(R u14 (R u10 Z669 10) 14)⟩,⟨(R (R Z1496 u89 89) u125 125),(R (R Z5489 u91 91) u112 112),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨(R u14 Z2352 14),(R (R (R (R Z7291 u47 47) u64 64) u111 111) u128 128),(R u14 Z2352 14),(R u14 Z2352 14)⟩,(R u57 Z3012 57)⟩,⟨⟨Z935,Z3883,Z935,Z935⟩,⟨Z1568,(R (R Z5599 u32 32) u96 96),Z1568,Z1568⟩,⟨(R (R Z2665 u113 113) u123 123),(R (R (R (R Z7850 u47 47) u64 64) u111 111) u128 128),(R (R Z2665 u113 113) u123 123),(R (R Z2665 u113 113) u123 123)⟩,(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3575,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1116,(R (R (R (R Z5314 u32 32) u90 90) u91 91) u96 96),Z1116,Z1116⟩,⟨(R Z1998 u47 47),(R (R (R (R Z5636 u32 32) u96 96) u112 112) u126 126),(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u53 Z2761 53)⟩,⟨⟨(R u4 Z563 4),Z3739,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1363,(R (R (R Z5401 u90 90) u112 112) u126 126),Z1363,Z1363⟩,⟨(R (R (R Z2238 u105 105) u111 111) u123 123),(R Z5733 u112 112),(R (R (R Z2238 u105 105) u111 111) u123 123),(R (R (R Z2238 u105 105) u111 111) u123 123)⟩,(R u117 Z2848 117)⟩,⟨⟨Z734,Z3859,Z734,Z734⟩,⟨Z1500,(R (R Z5512 u32 32) u96 96),Z1500,Z1500⟩,⟨Z2362,(R (R (R (R Z7565 u47 47) u64 64) u111 111) u128 128),Z2362,Z2362⟩,(R (R Z3073 u58 58) u64 64)⟩,⟨⟨(R Z967 u91 91),(R (R (R Z4939 u32 32) u90 90) u96 96),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1599,(R (R (R Z5605 u32 32) u96 96) u124 124),Z1599,Z1599⟩,Z2673,(R (R (R Z3263 u111 111) u123 123) u125 125)⟩⟩,⟨⟨⟨Z327,Z3594,Z327,Z327⟩,⟨Z1186,(R (R (R Z5343 u32 32) u90 90) u96 96),Z1186,Z1186⟩,⟨Z2036,(R (R (R Z5645 u32 32) u96 96) u126 126),Z2036,Z2036⟩,(R u53 Z2808 53)⟩,⟨⟨(R u14 Z602 14),Z3762,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R (R (R (R Z1443 u90 90) u91 91) u96 96) u124 124),(R (R (R Z5435 u32 32) u91 91) u96 96),(R (R (R (R Z1443 u90 90) u91 91) u96 96) u124 124),(R (R (R (R Z1443 u90 90) u91 91) u96 96) u124 124)⟩,⟨(R (R Z2319 u47 47) u61 61),(R (R Z5800 u112 112) u126 126),(R (R Z2319 u47 47) u61 61),(R (R Z2319 u47 47) u61 61)⟩,(R u57 Z2921 57)⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),Z3874,(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨(R u14 Z1510 14),(R (R Z5520 u32 32) u96 96),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u106 Z2379 106),(R (R Z7694 u47 47) u111 111),(R u106 Z2379 106),(R u106 Z2379 106)⟩,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u4 Z987 4),(R (R Z5118 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1837 4),(R (R (R Z5621 u32 32) u96 96) u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u53 Z2724 53),Z3353⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9227 ok9227)
