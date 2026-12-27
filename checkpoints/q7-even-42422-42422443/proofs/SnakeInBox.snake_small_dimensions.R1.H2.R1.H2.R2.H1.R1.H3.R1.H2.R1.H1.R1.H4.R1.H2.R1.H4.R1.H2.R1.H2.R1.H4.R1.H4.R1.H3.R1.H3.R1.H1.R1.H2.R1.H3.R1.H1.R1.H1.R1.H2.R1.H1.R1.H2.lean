import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s31017 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 126452763508780) (lf 1044957169407819798) (lf 90117)) (node (lf 3825541157) (lf 810734799580200990) (lf 3825541157) (lf 3825541157)) (node (lf 8117504253868195217548) (lf 102262903668794) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8121147495) (lf 639588114645499916) (lf 8121147495) (lf 8121147495))) (node (node (lf 1384593) (lf 981886982274367546) (lf 936845490254381104) (lf 1384593)) (node (lf 1450129) (lf 119852807667756) (lf 1450129) (lf 1450129)) (node (lf 135804250415255) (lf 126452293746784) (lf 135804250415255) (lf 135804250415255)) (node (lf 3162391) (lf 7969840193544191967244) (lf 3162391) (lf 3162391))) (node (node (lf 1543675923) (lf 126452897923174) (lf 990895283120865316) (lf 1543675923)) (node (lf 1126003273486450858) (lf 837765193437495342) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 134705812644005) (lf 1022424877619511318) (lf 134705812644005) (lf 134705812644005)) (node (lf 3457359) (lf 7305739393590442262542) (lf 3457359) (lf 3457359))) (node (node (lf 33537050976269) (lf 102263037575196) (lf 999907981544439868) (lf 33537050976269)) (node (lf 1630279) (lf 98964503003188) (lf 1630279) (lf 1630279)) (node (lf 1941709) (lf 1044959919260631078) (lf 1941709) (lf 1941709)) (node (lf 86870478536732) (lf 122055723302932) (lf 86870478536732) (lf 86870478536732)))) (node (node (node (lf 1335431) (lf 837765197262700590) (lf 120957419438106) (lf 1335431)) (node (lf 1400875) (lf 8043618172535514284062) (lf 1400875) (lf 1400875)) (node (lf 114912656949392) (lf 963882478765523020) (lf 114912656949392) (lf 114912656949392)) (node (lf 13872496543862660726840) (lf 990873291277369356) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1155085) (lf 112159112527948) (lf 972880884343177276) (lf 1155085)) (node (lf 31339638464533) (lf 963882476215304236) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526963769417) (lf 1022408384273760268) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211559) (lf 7969660050658608447502) (lf 3211559) (lf 3211559))) (node (node (lf 810731505810817156) (lf 3624239132) (lf 7674692302657953431590) (lf 810731505810817156)) (node (lf 11658617006051033448476) (lf 963865984212058158) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 135805189808295) (lf 124809065988122) (lf 135805189808295) (lf 135805189808295)) (node (lf 3539291) (lf 999913476015652878) (lf 3539291) (lf 3539291))) (node (node (lf 122056462221454) (lf 8456355868) (lf 8560181070686570725444) (lf 122056462221454)) (node (lf 5973286983) (lf 117653516173366) (lf 5973286983) (lf 5973286983)) (node (lf 15906709713) (lf 1022424879901212728) (lf 15906709713) (lf 15906709713)) (node (lf 117656804573212) (lf 87970997059606) (lf 117656804573212) (lf 117656804573212)))) (node (node (node (lf 1351813) (lf 1026919680013271092) (lf 972880879511109658) (lf 1351813)) (node (lf 90671650296583557193433100) (lf 981871586628550686) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14564352197) (lf 125351037239374) (lf 14564352197) (lf 14564352197)) (node (lf 1720444884832075838) (lf 738678309214519308) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 43433863553039) (lf 8456355847) (lf 1044942876427747396) (lf 43433863553039)) (node (lf 6936804533563976614036) (lf 117656200593452) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122610245066955) (lf 1022408384407977998) (lf 122610245066955) (lf 122610245066955)) (node (lf 3424567) (lf 828740400520052750) (lf 3424567) (lf 3424567))) (node (node (lf 1253401) (lf 95665833492508) (lf 7231970450385677025328) (lf 1253401)) (node (lf 1548473) (lf 98961281433652) (lf 1548473) (lf 1548473)) (node (lf 909421) (lf 124807724400708) (lf 909421) (lf 909421)) (node (lf 3359083) (lf 846764700808478740) (lf 3359083) (lf 3359083))) (node (node (lf 55528894341157) (lf 8322285596) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638077641) (lf 126450683084854) (lf 15638077641) (lf 15638077641)) (node (lf 974899) (lf 124807723647038) (lf 974899) (lf 974899)) (node (lf 810734803405406238) (lf 999890386807996438) (lf 810734803405406238) (lf 810734803405406238)))) (node (node (node (lf 204817) (lf 119855827861558) (lf 90170691403812) (lf 204817)) (node (lf 131403384938639) (lf 95665565057068) (lf 131403384938639) (lf 131403384938639)) (node (lf 1098999269854691476) (lf 1026938370838528086) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 3244301) (lf 999889286625263628) (lf 3244301) (lf 3244301))) (node (node (lf 5435957263) (lf 8926494816) (lf 6789194542823244169252) (lf 5435957263)) (node (lf 66524279136281) (lf 8456732716) (lf 66524279136281) (lf 66524279136281)) (node (lf 193520556769360) (lf 1022424877485293588) (lf 193520556769360) (lf 193520556769360)) (node (lf 3424579) (lf 6936714440123032567822) (lf 3424579) (lf 3424579))) (node (node (lf 14564139161) (lf 117653515976732) (lf 936849882932035640) (lf 14564139161)) (node (lf 55530505150531) (lf 98962489589812) (lf 55530505150531) (lf 55530505150531)) (node (lf 1958091) (lf 1022435873675477028) (lf 1958091) (lf 1958091)) (node (lf 3391869) (lf 7969786154746709934100) (lf 3391869) (lf 3391869))) (node (node (lf 88859811120682653817520134) (lf 86867861405726) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12249124497688531386436) (lf 918836586887086138) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1859795) (lf 124809469542470) (lf 1859795) (lf 1859795)) (node (lf 95666437472300) (lf 999902481436082198) (lf 95666437472300) (lf 95666437472300))))) (node (node (node (node (lf 548871) (lf 8926494764) (lf 103364830920730) (lf 548871)) (node (lf 7046897705) (lf 810734802801426462) (lf 7046897705) (lf 7046897705)) (node (lf 8707854109071898083468) (lf 1035930176930496570) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523800663) (lf 6493893502061884063756) (lf 8523800663) (lf 8523800663))) (node (node (lf 1646761) (lf 102263642062906) (lf 846777895753318456) (lf 1646761)) (node (lf 3557187619) (lf 8321941548) (lf 3557187619) (lf 3557187619)) (node (lf 135804653068487) (lf 1035953267077333092) (lf 135804653068487) (lf 135804653068487)) (node (lf 3293463) (lf 972854491232059404) (lf 3293463) (lf 3293463))) (node (node (lf 12013707411) (lf 8926511228) (lf 122060555976740) (lf 12013707411)) (node (lf 137451504287914) (lf 8412553062806469427246) (lf 137451504287914) (lf 137451504287914)) (node (lf 8707908163813707907236) (lf 138003474464790) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3424599) (lf 7674692289463813898254) (lf 3424599) (lf 3424599))) (node (node (lf 1302559) (lf 112156629106716) (lf 1044956072446328892) (lf 1302559)) (node (lf 98531217821732469624815622) (lf 98964503199796) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927759) (lf 1130506872374657072) (lf 7449927759) (lf 7449927759)) (node (lf 95666437472284) (lf 792716001010728982) (lf 95666437472284) (lf 95666437472284)))) (node (node (node (lf 1597579) (lf 1026916381478387758) (lf 882802288551657498) (lf 1597579)) (node (lf 11745452195) (lf 837756400565698590) (lf 11745452195) (lf 11745452195)) (node (lf 5839151123) (lf 112158508515404) (lf 5839151123) (lf 5839151123)) (node (lf 1007707) (lf 6493929530858903093260) (lf 1007707) (lf 1007707))) (node (node (lf 42334217805837) (lf 117656670355534) (lf 107762877497406) (lf 42334217805837)) (node (lf 93091568025196665124454420) (lf 112158239719468) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14564384969) (lf 124803965501452) (lf 14564384969) (lf 14564384969)) (node (lf 3375405) (lf 6051207674188580175886) (lf 3375405) (lf 3375405))) (node (node (lf 84023517438318590189256710) (lf 117653515894812) (lf 936839987327385638) (lf 84023517438318590189256710)) (node (lf 34638576148511) (lf 981880384332185646) (lf 34638576148511) (lf 34638576148511)) (node (lf 9076870067985174806694) (lf 127558583386138) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473761) (lf 6936651393026784149524) (lf 3473761) (lf 3473761))) (node (node (lf 2617548835) (lf 117655797940252) (lf 999917877820325958) (lf 2617548835)) (node (lf 7047028805) (lf 8322138166) (lf 7047028805) (lf 7047028805)) (node (lf 15906513073) (lf 124809469427768) (lf 15906513073) (lf 15906513073)) (node (lf 126452897726492) (lf 120957017702422) (lf 126452897726492) (lf 126452897726492)))) (node (node (node (lf 188423) (lf 98964972994612) (lf 114354578505754) (lf 188423)) (node (lf 90673421238059478307602444) (lf 1035914782559698974) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14161584277) (lf 125352379449422) (lf 14161584277) (lf 14161584277)) (node (lf 3326211) (lf 846764700271607820) (lf 3326211) (lf 3326211))) (node (node (lf 81605370723237347941498886) (lf 1026938371845161046) (lf 972891879459455056) (lf 81605370723237347941498886)) (node (lf 9002857884217955877012) (lf 125351037239340) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1126021967331868874) (lf 124804099719182) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3277113) (lf 972855590743392270) (lf 3277113) (lf 3277113))) (node (node (lf 3825410069) (lf 918833285130780700) (lf 990895283926171696) (lf 3825410069)) (node (lf 12416589985) (lf 98964368441396) (lf 12416589985) (lf 12416589985)) (node (lf 909411) (lf 15235514528) (lf 909411) (lf 909411)) (node (lf 3482023) (lf 120957017686036) (lf 3482023) (lf 3482023))) (node (node (lf 99517145063587) (lf 126451891093532) (lf 99517145063587) (lf 99517145063587)) (node (lf 5302231115) (lf 125352379449398) (lf 5302231115) (lf 5302231115)) (node (lf 2023669) (lf 16846127166) (lf 2023669) (lf 2023669)) (node (lf 837756401169678366) (lf 7231916392896497319958) (lf 837756401169678366) (lf 837756401169678366)))) (node (node (node (lf 598041) (lf 9060679734) (lf 1044925284241702948) (lf 598041)) (node (lf 1071953480082866318) (lf 918833285130780716) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 1761367) (lf 117656200872022) (lf 1761367) (lf 1761367)) (node (lf 3162383) (lf 990883186882166796) (lf 3162383) (lf 3162383))) (node (node (lf 9731956877) (lf 8456503303) (lf 990888686051000356) (lf 9731956877)) (node (lf 11511308765289750265880) (lf 810743598760230958) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1876195) (lf 124809469132820) (lf 1876195) (lf 1876195)) (node (lf 3260741) (lf 6936723447322287325198) (lf 3260741) (lf 3260741))) (node (node (lf 32437539397651) (lf 126450682740764) (lf 990910677626060856) (lf 32437539397651)) (node (lf 11953940559313576148996) (lf 963869282746941492) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 2056395) (lf 1044959919126413348) (lf 2056395) (lf 2056395)) (node (lf 3506557) (lf 990893083023835156) (lf 3506557) (lf 3506557))) (node (node (lf 127005338427555) (lf 86869874671646) (lf 127005338427555) (lf 127005338427555)) (node (lf 114912724082829) (lf 1035930175722340410) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007157) (lf 124809469624400) (lf 2007157) (lf 2007157)) (node (lf 98965106622508) (lf 120956345892886) (lf 98965106622508) (lf 98965106622508))))) (node (node (node (node (lf 286739) (lf 8456077319) (lf 118757993938970) (lf 286739)) (node (lf 15637749927) (lf 963857187447685150) (lf 15637749927) (lf 15637749927)) (node (lf 12322785372643846045710) (lf 102263038083130) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 7986667575) (lf 7305550241306580729868) (lf 7986667575) (lf 7986667575))) (node (node (lf 1812045835) (lf 102263642112058) (lf 972878685319921720) (lf 1812045835)) (node (lf 12148170915) (lf 963872580610506796) (lf 12148170915) (lf 12148170915)) (node (lf 9076798002144061571270) (lf 126452293927014) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3244315) (lf 122060555780108) (lf 3244315) (lf 3244315))) (node (node (lf 945853788350218387) (lf 837756396002066460) (lf 999895885439959078) (lf 945853788350218387)) (node (lf 68723570860085) (lf 7896125293534955274286) (lf 68723570860085) (lf 68723570860085)) (node (lf 57731273252903) (lf 15235022874) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277145) (lf 8560136005003482988558) (lf 3277145) (lf 3277145))) (node (node (lf 34636696838159) (lf 112158642372636) (lf 122059078811710) (lf 34636696838159)) (node (lf 963880284776317062) (lf 102261024309302) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449731119) (lf 1022431476434206768) (lf 7449731119) (lf 7449731119)) (node (lf 98965106622492) (lf 972859988789903382) (lf 98965106622492) (lf 98965106622492)))) (node (node (node (lf 7158066364012550996100) (lf 95666572345390) (lf 122057602236442) (lf 7158066364012550996100)) (node (lf 12550758539) (lf 918821193858514974) (lf 12550758539) (lf 12550758539)) (node (lf 1794259) (lf 1026938369496236110) (lf 1794259) (lf 1794259)) (node (lf 1711436586065756268) (lf 999881590043754508) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 81000834017453136398098436) (lf 9060483150) (lf 14765260862) (lf 81000834017453136398098436)) (node (lf 103915996995749) (lf 6443089964) (lf 103915996995749) (lf 103915996995749)) (node (lf 50033349713947) (lf 1022435872064864268) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211569) (lf 675618013592076302) (lf 3211569) (lf 3211569))) (node (node (lf 118207768879251) (lf 126450682658844) (lf 6936804530807277813808) (lf 118207768879251)) (node (lf 69823216705567) (lf 95665833902126) (lf 69823216705567) (lf 69823216705567)) (node (lf 13282196222757367775272) (lf 124806382223408) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3424613) (lf 828743699054936084) (lf 3424613) (lf 3424613))) (node (node (lf 11476983971) (lf 1026940568519524380) (lf 122060556337232) (lf 11476983971)) (node (lf 13490512069) (lf 117655797940278) (lf 13490512069) (lf 13490512069)) (node (lf 1712305) (lf 1022424880169648188) (lf 1712305) (lf 1712305)) (node (lf 8321728519) (lf 6789140491931134230550) (lf 8321728519) (lf 8321728519)))) (node (node (node (lf 1237127) (lf 102263507337270) (lf 127550328651802) (lf 1237127)) (node (lf 34637904994319) (lf 1026907584915603486) (lf 34637904994319) (lf 34637904994319)) (node (lf 16443449541) (lf 8456699982) (lf 16443449541) (lf 16443449541)) (node (lf 3178761) (lf 120957017620492) (lf 3178761) (lf 3178761))) (node (node (lf 6420178585566483398790) (lf 117656804884566) (lf 122060287508568) (lf 6420178585566483398790)) (node (lf 31339772698647) (lf 8456503340) (lf 31339772698647) (lf 31339772698647)) (node (lf 14967062742) (lf 138003474399246) (lf 14967062742) (lf 14967062742)) (node (lf 3473723) (lf 792721504877281294) (lf 3473723) (lf 3473723))) (node (node (lf 10805780631) (lf 1026919677798285340) (lf 122057602351152) (lf 10805780631)) (node (lf 103366442483872) (lf 837768494790950964) (lf 103366442483872) (lf 103366442483872)) (node (lf 109412288176133264657432618) (lf 127558583844968) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3252619) (lf 6936714443421567451156) (lf 3252619) (lf 3252619))) (node (node (lf 1026913085091496068) (lf 8456699932) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 13758980291) (lf 126452293746742) (lf 13758980291) (lf 13758980291)) (node (lf 2007219) (lf 1022435875822960708) (lf 2007219) (lf 2007219)) (node (lf 86870478929950) (lf 6936804516513626652694) (lf 86870478929950) (lf 86870478929950)))) (node (node (node (lf 1253511) (lf 8926511158) (lf 91270203031590) (lf 1253511)) (node (lf 11215841098488869093392) (lf 1026919677798285356) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12618104419557713788950) (lf 119855223930970) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3293455) (lf 7969786150348663422988) (lf 3293455) (lf 3293455))) (node (node (lf 10805715085) (lf 125352379449351) (lf 828752495550857252) (lf 10805715085)) (node (lf 101716906541208) (lf 963865983540707374) (lf 101716906541208) (lf 101716906541208)) (node (lf 1876069) (lf 124805308399638) (lf 1876069) (lf 1876069)) (node (lf 3227975) (lf 6789194530728616263694) (lf 3227975) (lf 3227975))) (node (node (lf 50031738724379) (lf 918836583665713180) (lf 936852081955291196) (lf 50031738724379)) (node (lf 13758931139) (lf 981883681256456244) (lf 13758931139) (lf 13758931139)) (node (lf 1941613) (lf 124805710331942) (lf 1941613) (lf 1941613)) (node (lf 3408255) (lf 7674692292762348781588) (lf 3408255) (lf 3408255))) (node (node (lf 1035923583082487942) (lf 783713201815928862) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 121510062301381) (lf 963872582892437562) (lf 121510062301381) (lf 121510062301381)) (node (lf 8389566565) (lf 124809469689944) (lf 8389566565) (lf 8389566565)) (node (lf 112159112134700) (lf 7674737329858134196246) (lf 112159112134700) (lf 112159112134700))))) (node (node (node (node (lf 1204357) (lf 95661135872007) (lf 846766893925957658) (lf 1204357)) (node (lf 12416589993) (lf 86869740535838) (lf 12416589993) (lf 12416589993)) (node (lf 53331750395921) (lf 112158508171340) (lf 53331750395921) (lf 53331750395921)) (node (lf 66527500640313) (lf 6051198665889813790732) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 13624254603) (lf 1026932874152804428) (lf 103364830937148) (lf 13624254603)) (node (lf 837768498751226002) (lf 102262634922028) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 9076798002144061472918) (lf 1022399588180606988) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3195173) (lf 6936642382528994508814) (lf 3195173) (lf 3195173))) (node (node (lf 10182728842672787832836) (lf 86869740339228) (lf 7674674288259443916838) (lf 10182728842672787832836)) (node (lf 33538661785629) (lf 1035923578652573742) (lf 33538661785629) (lf 33538661785629)) (node (lf 135805324288199) (lf 16844832794) (lf 135805324288199) (lf 135805324288199)) (node (lf 3391835) (lf 122055320649742) (lf 3391835) (lf 3391835))) (node (node (lf 122606218043535) (lf 125351037091868) (lf 14899970110) (lf 122606218043535)) (node (lf 1035945575395639430) (lf 963882476215304246) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1958121) (lf 124809469362224) (lf 1958121) (lf 1958121)) (node (lf 102258473926663) (lf 747685509140365334) (lf 102258473926663) (lf 102258473926663)))) (node (node (node (lf 303109) (lf 98964972617780) (lf 120958627545114) (lf 303109)) (node (lf 26941055082509) (lf 86869740732446) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134467) (lf 117656200593486) (lf 14430134467) (lf 14430134467)) (node (lf 14020088513050675347516) (lf 846753699786342412) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 112159649513604) (lf 9060679758) (lf 936856485370658884) (lf 112159649513604)) (node (lf 101716973625493) (lf 117654187327532) (lf 101716973625493) (lf 101716973625493)) (node (lf 12765696388194831515674) (lf 138003608600588) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3326257) (lf 999881590177972238) (lf 3326257) (lf 3326257))) (node (node (lf 7895918115861830975622) (lf 810743593928343580) (lf 7674674293757002055728) (lf 7895918115861830975622)) (node (lf 69823216607263) (lf 95665834098734) (lf 69823216607263) (lf 69823216607263)) (node (lf 15638257833) (lf 124807187529788) (lf 15638257833) (lf 15638257833)) (node (lf 3457383) (lf 738678309751390228) (lf 3457383) (lf 3457383))) (node (node (lf 1351717) (lf 119855223881756) (lf 1351717) (lf 1351717)) (node (lf 14027399365) (lf 119854821228598) (lf 14027399365) (lf 14027399365)) (node (lf 958547) (lf 138003474776124) (lf 958547) (lf 958547)) (node (lf 9060728860) (lf 7231871356900223533078) (lf 9060728860) (lf 9060728860)))) (node (node (node (lf 204807) (lf 8926117942) (lf 747687708834709540) (lf 204807)) (node (lf 97318524510351) (lf 86869875327006) (lf 97318524510351) (lf 97318524510351)) (node (lf 16443482261) (lf 981902374833176662) (lf 16443482261) (lf 16443482261)) (node (lf 3293449) (lf 6936714439023520940044) (lf 3293449) (lf 3293449))) (node (node (lf 783713206178758790) (lf 119855693889626) (lf 127558248300648) (lf 783713206178758790)) (node (lf 93696104703966975552176150) (lf 126452159529004) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14967029918) (lf 124805308383252) (lf 14967029918) (lf 14967029918)) (node (lf 3277119) (lf 936836692953399310) (lf 3277119) (lf 3277119))) (node (node (lf 12416393365) (lf 98964502642716) (lf 7969840217733447778360) (lf 12416393365)) (node (lf 13356277955) (lf 918833288083767348) (lf 13356277955) (lf 13356277955)) (node (lf 1941707) (lf 1022420480512458788) (lf 1941707) (lf 1941707)) (node (lf 3449251) (lf 747678906165018644) (lf 3449251) (lf 3449251))) (node (node (lf 1368103) (lf 86865042833438) (lf 1368103) (lf 1368103)) (node (lf 14698504331) (lf 918836583800078394) (lf 14698504331) (lf 14698504331)) (node (lf 2023603) (lf 1044959921273897028) (lf 2023603) (lf 2023603)) (node (lf 86870479274014) (lf 846759197478977558) (lf 86870479274014) (lf 86870479274014)))) (node (node (node (lf 1253509) (lf 102263507501114) (lf 828759099197292592) (lf 1253509)) (node (lf 1369121227708629008) (lf 102258474139692) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 135804653084887) (lf 119855224160346) (lf 135804653084887) (lf 135804653084887)) (node (lf 3227925) (lf 828739301411323916) (lf 3227925) (lf 3227925))) (node (node (lf 14027071633) (lf 125353386295396) (lf 999900283352317988) (lf 14027071633)) (node (lf 94905178124558541550665754) (lf 95665565122606) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 107598678076773038304280612) (lf 1022408384944848918) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3391821) (lf 990888684574605326) (lf 3391821) (lf 3391821))) (node (node (lf 85232590957989897410068490) (lf 102261024309276) (lf 1044938474622795836) (lf 85232590957989897410068490)) (node (lf 125907840344261) (lf 981883683269722164) (lf 125907840344261) (lf 125907840344261)) (node (lf 8389501005) (lf 1022435873809694758) (lf 8389501005) (lf 8389501005)) (node (lf 3539327) (lf 8560136008302017871892) (lf 3539327) (lf 3539327))) (node (node (lf 3288670247) (lf 783713204902936606) (lf 3288670247) (lf 3288670247)) (node (lf 121509793800333) (lf 981886981670387770) (lf 121509793800333) (lf 121509793800333)) (node (lf 16443547829) (lf 16846143708) (lf 16443547829) (lf 16443547829)) (node (lf 8926265388) (lf 990906277297782806) (lf 8926265388) (lf 8926265388)))))) (node (node (node (node (node (lf 90119) (lf 126450682658823) (lf 91270202834970) (lf 90119)) (node (lf 7046766629) (lf 810734800788160542) (lf 7046766629) (lf 7046766629)) (node (lf 8707800064226900869260) (lf 102263037886522) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8121147479) (lf 720654015100207116) (lf 8121147479) (lf 8121147479))) (node (node (lf 1646737) (lf 102263641866298) (lf 972874287273410608) (lf 1646737)) (node (lf 1466419) (lf 6442893356) (lf 1466419) (lf 1466419)) (node (lf 122609976631495) (lf 8322482272) (lf 122609976631495) (lf 122609976631495)) (node (lf 3211543) (lf 990895281510252556) (lf 3211543) (lf 3211543))) (node (node (lf 1812111379) (lf 8926494840) (lf 999902482375606308) (lf 1812111379)) (node (lf 137451571470514) (lf 7896044228741662457902) (lf 137451571470514) (lf 137451571470514)) (node (lf 128108474179749) (lf 1022425977131155478) (lf 128108474179749) (lf 128108474179749)) (node (lf 3490127) (lf 846754799432466446) (lf 3490127) (lf 3490127))) (node (node (lf 1279055281468424212) (lf 112155421147164) (lf 999913479102660668) (lf 1279055281468424212)) (node (lf 56630687948871) (lf 1026919679543509044) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906676941) (lf 1022418282294476848) (lf 15906676941) (lf 15906676941)) (node (lf 8925839388) (lf 122060555845652) (lf 8925839388) (lf 8925839388)))) (node (node (node (lf 1597575) (lf 918829990555516974) (lf 828759092217905178) (lf 1597575)) (node (lf 3154485291) (lf 837756398552432670) (lf 3154485291) (lf 3154485291)) (node (lf 1728595) (lf 963882478899740748) (lf 1728595) (lf 1728595)) (node (lf 13872496542763149099064) (lf 675616911664529420) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 24740957888523) (lf 112159246745676) (lf 120958896832572) (lf 24740957888523)) (node (lf 33538661720085) (lf 112156629106732) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526963769369) (lf 1022413881831981068) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227943) (lf 990873291411587086) (lf 3227943) (lf 3227943))) (node (node (lf 1237015) (lf 102258474057756) (lf 7969840207837843128358) (lf 1237015)) (node (lf 12685107381) (lf 963865985822670894) (lf 12685107381) (lf 12685107381)) (node (lf 9076870068535266394310) (lf 15235514394) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3318163) (lf 999917874062229518) (lf 3318163) (lf 3318163))) (node (node (lf 10805829785) (lf 981902372551442460) (lf 7969930296323065118788) (lf 10805829785)) (node (lf 7047028807) (lf 6443089974) (lf 7047028807) (lf 7047028807)) (node (lf 15906709681) (lf 1022425979412856888) (lf 15906709681) (lf 15906709681)) (node (lf 119855827861532) (lf 891800697216483350) (lf 119855827861532) (lf 119855827861532)))) (node (node (node (lf 1613957) (lf 1026919680147488820) (lf 120958896013338) (lf 1613957)) (node (lf 90673421238059478307651620) (lf 981871588239163422) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14564352149) (lf 8053850190) (lf 14564352149) (lf 14564352149)) (node (lf 14093884496544902529086) (lf 747685508469276684) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 43433863667727) (lf 9060728910) (lf 936857584882286662) (lf 43433863667727)) (node (lf 9002857885867424759972) (lf 119853210615852) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1126021967399051474) (lf 1022413881966198798) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3178809) (lf 846754799297970190) (lf 3178809) (lf 3178809))) (node (node (lf 1677910037) (lf 95665967710236) (lf 7305757426680649449520) (lf 1677910037)) (node (lf 12685025441) (lf 981883680853508148) (lf 12685025441) (lf 12685025441)) (node (lf 893027) (lf 124807858618438) (lf 893027) (lf 893027)) (node (lf 3391851) (lf 87970862841876) (lf 3391851) (lf 3391851))) (node (node (lf 88253503491431971867082756) (lf 8456503324) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15638143177) (lf 8053850166) (lf 15638143177) (lf 15638143177)) (node (lf 811091) (lf 124807857881150) (lf 811091) (lf 811091)) (node (lf 86865042718725) (lf 6789194535126662774806) (lf 86865042718725) (lf 86865042718725)))) (node (node (node (lf 335889) (lf 6442893319) (lf 972867690203643940) (lf 335889)) (node (lf 792729753094504590) (lf 95665967710252) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1098997070428668052) (lf 1026938371106963542) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 3260685) (lf 6789149493632830849036) (lf 3260685) (lf 3260685))) (node (node (lf 3288473613) (lf 9060712544) (lf 6936768495413189017636) (lf 3288473613)) (node (lf 66524279119897) (lf 810743594062610478) (lf 66524279119897) (lf 66524279119897)) (node (lf 1859683) (lf 1022425976996937748) (lf 1859683) (lf 1859683)) (node (lf 3178821) (lf 738668408375377934) (lf 3178821) (lf 3178821))) (node (node (lf 7969822190145161576596) (lf 119852807667740) (lf 120958627594296) (lf 7969822190145161576596)) (node (lf 55530505183301) (lf 98964100202548) (lf 55530505183301) (lf 55530505183301)) (node (lf 1958059) (lf 124809335046180) (lf 1958059) (lf 1958059)) (node (lf 3416479) (lf 990888684977258516) (lf 3416479) (lf 3416479))) (node (node (lf 88859811120685952419553286) (lf 1026907583170314270) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12249124497688531386380) (lf 918836587021303866) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1859763) (lf 138003609075782) (lf 1859763) (lf 1859763)) (node (lf 95660598984711) (lf 8560136009401529499670) (lf 95660598984711) (lf 95660598984711))))) (node (node (node (node (lf 155659) (lf 8321859591) (lf 10737926170) (lf 155659)) (node (lf 11342766245) (lf 837756396002263070) (lf 11342766245) (lf 11342766245)) (node (lf 44535523139599) (lf 1035930177198932026) (lf 44535523139599) (lf 44535523139599)) (node (lf 8523800631) (lf 6789041407241773760524) (lf 8523800631) (lf 8523800631))) (node (node (lf 7379454317793767374980) (lf 102263507877946) (lf 101165807681592) (lf 7379454317793767374980)) (node (lf 3557187603) (lf 8456159276) (lf 3557187603) (lf 3557187603)) (node (lf 122609976533143) (lf 125352782299236) (lf 122609976533143) (lf 122609976533143)) (node (lf 3326231) (lf 120955674804236) (lf 3326231) (lf 3326231))) (node (node (lf 14161191059) (lf 9060728956) (lf 6789194543922755797030) (lf 14161191059)) (node (lf 1548349) (lf 837765196256067630) (lf 1548349) (lf 1548349)) (node (lf 9003056068993060733092) (lf 124809469149206) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3178841) (lf 7969840194643703595022) (lf 3178841) (lf 3178841))) (node (node (lf 17044242358287) (lf 1026932871938015260) (lf 1044957171957956668) (lf 17044242358287)) (node (lf 98531217821735768226848774) (lf 98964503232564) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7449927727) (lf 124806381420592) (lf 7449927727) (lf 7449927727)) (node (lf 95666571690012) (lf 846759197344481302) (lf 95666571690012) (lf 95666571690012)))) (node (node (node (lf 1335443) (lf 95666438111278) (lf 936845484885409818) (lf 1335443)) (node (lf 12550791339) (lf 7896125284738862252062) (lf 12550791339) (lf 12550791339)) (node (lf 6107586627) (lf 112158642733132) (lf 6107586627) (lf 6107586627)) (node (lf 1007675) (lf 6936651388628737638412) (lf 1007675) (lf 1007675))) (node (node (lf 80999653353768227677749252) (lf 117656804573262) (lf 108862389141566) (lf 80999653353768227677749252)) (node (lf 93091568025198314593222676) (lf 112158508154924) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14564384921) (lf 1022424876948422668) (lf 14564384921) (lf 14564384921)) (node (lf 3457325) (lf 6124994650483552600078) (lf 3457325) (lf 3457325))) (node (node (lf 84023517546404981246148614) (lf 119852807585820) (lf 120957419634726) (lf 84023517546404981246148614)) (node (lf 69823216705591) (lf 981880384600621102) (lf 69823216705591) (lf 69823216705591)) (node (lf 1908841) (lf 124805576917028) (lf 1908841) (lf 1908841)) (node (lf 3490145) (lf 675621312126959636) (lf 3490145) (lf 3490145))) (node (node (lf 11208532131) (lf 117656066375708) (lf 122060556255302) (lf 11208532131)) (node (lf 5973352521) (lf 8456355894) (lf 5973352521) (lf 5973352521)) (node (lf 1908945) (lf 138003608961080) (lf 1908945) (lf 1908945)) (node (lf 8926461980) (lf 122056529330198) (lf 8926461980) (lf 8926461980)))) (node (node (node (lf 319495) (lf 98965107212340) (lf 118753161887770) (lf 319495)) (node (lf 1433647) (lf 86869740879902) (lf 1433647) (lf 1433647)) (node (lf 14832836805) (lf 125352647884878) (lf 14832836805) (lf 14832836805)) (node (lf 3416479) (lf 87970325970956) (lf 3416479) (lf 3416479))) (node (node (lf 81605370723245044590043142) (lf 1035945571099918422) (lf 120960239009872) (lf 81605370723245044590043142)) (node (lf 9002857885867424645268) (lf 126450683084844) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14832853197) (lf 1022424877082640398) (lf 14832853197) (lf 14832853197)) (node (lf 3309881) (lf 120955808727054) (lf 3309881) (lf 3309881))) (node (node (lf 5972893717) (lf 98961281417244) (lf 999902483180912688) (lf 5972893717)) (node (lf 1515697) (lf 98964502659124) (lf 1515697) (lf 1515697)) (node (lf 909387) (lf 16846127264) (lf 909387) (lf 909387)) (node (lf 3359091) (lf 122056529313812) (lf 3359091) (lf 3359091))) (node (node (lf 125906229436579) (lf 126452159528988) (lf 125906229436579) (lf 125906229436579)) (node (lf 5167996995) (lf 125352647884854) (lf 5167996995) (lf 5167996995)) (node (lf 2056437) (lf 16846143550) (lf 2056437) (lf 2056437)) (node (lf 918821190502694919) (lf 7305703369191469744150) (lf 918821190502694919) (lf 918821190502694919)))) (node (node (node (lf 598057) (lf 8321941509) (lf 792724804620124198) (lf 598057)) (node (lf 1071953480082833550) (lf 98961281417260) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 48934106587207) (lf 117656200904790) (lf 48934106587207) (lf 48934106587207)) (node (lf 3211535) (lf 6789194529629104635916) (lf 3211535) (lf 3211535))) (node (node (lf 10805715087) (lf 9060728928) (lf 999895885305741348) (lf 10805715087)) (node (lf 11511308765289616048152) (lf 810743598894448686) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1892579) (lf 138003608666132) (lf 1892579) (lf 1892579)) (node (lf 3293509) (lf 747675607630135310) (lf 3293509) (lf 3293509))) (node (node (lf 50029725442067) (lf 8053506076) (lf 122060556140600) (lf 50029725442067)) (node (lf 11953940561512800755716) (lf 963869284357554228) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 2056363) (lf 1022413883576811558) (lf 2056363) (lf 2056363)) (node (lf 3539325) (lf 8560117993903508357140) (lf 3539325) (lf 3539325))) (node (node (lf 783718705347707014) (lf 6641611579735509680158) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 121509793849541) (lf 102262635085882) (lf 121509793849541) (lf 121509793849541)) (node (lf 8389599349) (lf 138003609157712) (lf 8389599349) (lf 8389599349)) (node (lf 8925921324) (lf 122055857520662) (lf 8925921324) (lf 8925921324))))) (node (node (node (node (lf 548899) (lf 810743599364210734) (lf 14765260826) (lf 548899)) (node (lf 11879653541) (lf 981871586225602590) (lf 11879653541) (lf 11879653541)) (node (lf 12322920481182758551566) (lf 102263038115898) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16577781975) (lf 7969633027961332547596) (lf 16577781975) (lf 16577781975))) (node (node (lf 1812062219) (lf 112159112151116) (lf 120958628397112) (lf 1812062219)) (node (lf 12148170899) (lf 102261024309292) (lf 12148170899) (lf 12148170899)) (node (lf 8191327264458147414166) (lf 8456732792) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3277083) (lf 720657313769357326) (lf 3277083) (lf 3277083))) (node (node (lf 1220629) (lf 86866653331484) (lf 8560081975002093977638) (lf 1220629)) (node (lf 33539064438813) (lf 918829987938271278) (lf 33539064438813) (lf 33539064438813)) (node (lf 108203214782563847118798918) (lf 16845635610) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3293529) (lf 936826793187852302) (lf 3293529) (lf 3293529))) (node (node (lf 88521357582479) (lf 117653516173340) (lf 120960238354494) (lf 88521357582479)) (node (lf 1035937878814244998) (lf 102262634922038) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1958119) (lf 1022435874480783408) (lf 1958119) (lf 1958119)) (node (lf 3624108039) (lf 120956345597974) (lf 3624108039) (lf 3624108039)))) (node (node (node (lf 1089541) (lf 98964972421172) (lf 1044931877552914458) (lf 1089541)) (node (lf 837765199679471754) (lf 86867861684254) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1728707) (lf 1035945568885194830) (lf 1728707) (lf 1728707)) (node (lf 14020088513050675347516) (lf 87970325676044) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 112709673787531) (lf 125353251864654) (lf 14899478590) (lf 112709673787531)) (node (lf 103915996995733) (lf 125351037091884) (lf 103915996995733) (lf 103915996995733)) (node (lf 1558312547387064394) (lf 124809334849548) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3244337) (lf 7674521152677973508110) (lf 3244337) (lf 3244337))) (node (node (lf 118208171548823) (lf 8053424156) (lf 828759092620623920) (lf 118208171548823)) (node (lf 34638307647519) (lf 95665968119854) (lf 34638307647519) (lf 34638307647519)) (node (lf 13282196222757233557544) (lf 138000521756720) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3457381) (lf 81368021418004) (lf 3457381) (lf 3457381))) (node (node (lf 12013854883) (lf 1035947767908483100) (lf 12013854883) (lf 12013854883)) (node (lf 14027399367) (lf 117656066375734) (lf 14027399367) (lf 14027399367)) (node (lf 1071986469257216176) (lf 1022425979681292348) (lf 1071986469257216176) (lf 1071986469257216176)) (node (lf 9060712476) (lf 738672806421889046) (lf 9060712476) (lf 9060712476)))) (node (node (node (lf 1368199) (lf 102258474139655) (lf 120960238354458) (lf 1368199)) (node (lf 34637770711055) (lf 1035914784036143134) (lf 34637770711055) (lf 34637770711055)) (node (lf 14564237461) (lf 8456732750) (lf 14564237461) (lf 14564237461)) (node (lf 3211529) (lf 122056529248268) (lf 3211529) (lf 3211529))) (node (node (lf 711647915559436422) (lf 119855693693018) (lf 1044953871544025176) (lf 711647915559436422)) (node (lf 34638307581975) (lf 125352379449388) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610177982622) (lf 138003608616974) (lf 122610177982622) (lf 122610177982622)) (node (lf 3506491) (lf 828750301896310798) (lf 3506491) (lf 3506491))) (node (node (lf 12416393367) (lf 1035926877187244060) (lf 122060556075056) (lf 12416393367)) (node (lf 1597507) (lf 837768495059386420) (lf 1597507) (lf 1597507)) (node (lf 1958125) (lf 1022408385884373028) (lf 1958125) (lf 1958125)) (node (lf 3375481) (lf 738671706910261268) (lf 3375481) (lf 3375481))) (node (node (lf 8412526037914533249156) (lf 8456732700) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14698520779) (lf 8322482230) (lf 14698520779) (lf 14698520779)) (node (lf 2056439) (lf 124809335308356) (lf 2056439) (lf 2056439)) (node (lf 963857190736281630) (lf 828744798969462806) (lf 963857190736281630) (lf 963857190736281630)))) (node (node (node (lf 1384583) (lf 9060728886) (lf 972868789715271718) (lf 1384583)) (node (lf 11215841098488869093392) (lf 98964099989548) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12618104419557713690646) (lf 1026940570130219098) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3326223) (lf 990888684440387596) (lf 3326223) (lf 3326223))) (node (node (lf 11879456909) (lf 125353252061284) (lf 7674674287159932289060) (lf 11879456909)) (node (lf 1531963) (lf 981880382318624814) (lf 1531963) (lf 1531963)) (node (lf 59930430971973) (lf 137999447932950) (lf 59930430971973) (lf 59930430971973)) (node (lf 3260743) (lf 6936768483318561112078) (lf 3260743) (lf 3260743))) (node (node (lf 50031738740763) (lf 102259816349724) (lf 972880879511126076) (lf 50031738740763)) (node (lf 125907840311491) (lf 8412697181293080428596) (lf 125907840311491) (lf 125907840311491)) (node (lf 8389501029) (lf 1022424878693253158) (lf 8389501029) (lf 8389501029)) (node (lf 3441023) (lf 7969840197942238478356) (lf 3441023) (lf 3441023))) (node (node (lf 1035923583015338118) (lf 8043564129339985739806) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912724033677) (lf 963872583160873018) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389566517) (lf 138003609223256) (lf 8389566517) (lf 8389566517)) (node (lf 112155286667271) (lf 7969885235038023893014) (lf 112155286667271) (lf 112155286667271))))) (node (node (node (node (lf 1335429) (lf 95666571755566) (lf 792724797103849498) (lf 1335429)) (node (lf 15637815465) (lf 86869874753566) (lf 15637815465) (lf 15637815465)) (node (lf 12396644407632368042000) (lf 8043744298613848326220) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 13872496543863466164312) (lf 6789068428839538032652) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 11476787339) (lf 1026932871938015239) (lf 882808891795603516) (lf 11476787339)) (node (lf 1482805) (lf 102262903357484) (lf 1482805) (lf 1482805)) (node (lf 9076798001593970114710) (lf 124803965206540) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3227941) (lf 666610814337318926) (lf 3227941) (lf 3227941))) (node (node (lf 10182836929063844724740) (lf 86869874556956) (lf 990893084231794726) (lf 10182836929063844724740)) (node (lf 68723570810925) (lf 95665565319214) (lf 68723570810925) (lf 68723570810925)) (node (lf 135805324288167) (lf 124807723647002) (lf 135805324288167) (lf 135805324288167)) (node (lf 3440987) (lf 1044913185855356942) (lf 3440987) (lf 3440987))) (node (node (lf 87971601760398) (lf 126450682937372) (lf 127558113624126) (lf 87971601760398)) (node (lf 1646665) (lf 112156629106742) (lf 1646665) (lf 1646665)) (node (lf 1958097) (lf 138003608895536) (lf 1958097) (lf 1958097)) (node (lf 102263641554972) (lf 792721505414152214) (lf 102263641554972) (lf 102263641554972)))) (node (node (node (lf 565253) (lf 98965106835508) (lf 103358254252058) (lf 565253)) (node (lf 33538393350157) (lf 86869874950174) (lf 33538393350157) (lf 33538393350157)) (node (lf 14430134419) (lf 1035947767908483150) (lf 14430134419) (lf 14430134419)) (node (lf 1720444884832141422) (lf 76969974906892) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 112159850864772) (lf 8926494798) (lf 972885282389688388) (lf 112159850864772)) (node (lf 134702591025317) (lf 1026938369496236076) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610379350227) (lf 1044959917515800588) (lf 122610379350227) (lf 122610379350227)) (node (lf 3391797) (lf 87970459893774) (lf 3391797) (lf 3391797))) (node (node (lf 963853893275631750) (lf 95661135872028) (lf 990893084902883376) (lf 963853893275631750)) (node (lf 11732412989545260630046) (lf 95665968316462) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15638241481) (lf 138001327063100) (lf 15638241481) (lf 15638241481)) (node (lf 3228009) (lf 747685509006147604) (lf 3228009) (lf 3228009))) (node (node (lf 29140078338083) (lf 125351037239324) (lf 29140078338083) (lf 29140078338083)) (node (lf 14564270277) (lf 119855089664054) (lf 14564270277) (lf 14564270277)) (node (lf 958515) (lf 124809469460540) (lf 958515) (lf 958515)) (node (lf 86870478651422) (lf 7305658333195195957270) (lf 86870478651422) (lf 86870478651422)))) (node (node (node (lf 335879) (lf 5234933767) (lf 792723705108496420) (lf 335879)) (node (lf 97318524477583) (lf 95661135872044) (lf 97318524477583) (lf 97318524477583)) (node (lf 16443285653) (lf 981902374967394390) (lf 16443285653) (lf 16443285653)) (node (lf 3326217) (lf 738667308863750156) (lf 3326217) (lf 3326217))) (node (node (lf 1187857) (lf 119855828107354) (lf 6789149506826970382372) (lf 1187857)) (node (lf 1515577) (lf 126452293746732) (lf 1515577) (lf 1515577)) (node (lf 193520556769360) (lf 1022407285298987028) (lf 193520556769360) (lf 193520556769360)) (node (lf 3309887) (lf 972865489972428814) (lf 3309887) (lf 3309887))) (node (node (lf 14563877013) (lf 102258474139676) (lf 990895284463042616) (lf 14563877013)) (node (lf 13624729795) (lf 918833288352202804) (lf 13624729795) (lf 13624729795)) (node (lf 1941675) (lf 124805576114212) (lf 1941675) (lf 1941675)) (node (lf 3187075) (lf 6789194534027151147028) (lf 3187075) (lf 3187075))) (node (node (lf 56628540203047) (lf 837756396002181150) (lf 56628540203047) (lf 56628540203047)) (node (lf 1679437) (lf 7896125300132025040954) (lf 1679437) (lf 1679437)) (node (lf 2056419) (lf 1022431477910601798) (lf 2056419) (lf 2056419)) (node (lf 86870479306782) (lf 7674692293861860409366) (lf 86870479306782) (lf 86870479306782)))) (node (node (node (lf 1384581) (lf 102259816349703) (lf 846773497706807344) (lf 1384581)) (node (lf 11879702673) (lf 112155286749228) (lf 11879702673) (lf 11879702673)) (node (lf 122610110881943) (lf 125352647884896) (lf 122610110881943) (lf 122610110881943)) (node (lf 3277077) (lf 990893082486964236) (lf 3277077) (lf 3277077))) (node (node (lf 14027202705) (lf 126452763689062) (lf 8560118002699601379364) (lf 14027202705)) (node (lf 94905178124558541550600218) (lf 95665833558062) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 107598678076771388835266596) (lf 1022413882503069718) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3440973) (lf 999895883829346318) (lf 3440973) (lf 3440973))) (node (node (lf 15944730714125) (lf 1026922976333217820) (lf 7969876248729490063420) (lf 15944730714125)) (node (lf 15369576645) (lf 1026919677798645812) (lf 15369576645) (lf 15369576645)) (node (lf 8389500973) (lf 124809335062566) (lf 8389500973) (lf 8389500973)) (node (lf 95666437472263) (lf 882786895388983316) (lf 95666437472263) (lf 95666437472263))) (node (node (lf 3825541159) (lf 783713205037154334) (lf 3825541159) (lf 3825541159)) (node (lf 130305886822541) (lf 981886981804605498) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007221) (lf 127558584336488) (lf 2007221) (lf 2007221)) (node (lf 125353251864620) (lf 999913476552523798) (lf 125353251864620) (lf 125353251864620)))))) (node (node (node (node (node (lf 155655) (lf 126452897726508) (lf 96767761055770) (lf 155655)) (node (lf 3825606697) (lf 810734802398773278) (lf 3825606697) (lf 3825606697)) (node (lf 8707854109071898132620) (lf 1026922977944174650) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8121147447) (lf 6051171644292049518604) (lf 8121147447) (lf 8121147447))) (node (node (lf 1384601) (lf 1026922978548154426) (lf 120958091526192) (lf 1384601)) (node (lf 3691421747) (lf 125351036895276) (lf 3691421747) (lf 3691421747)) (node (lf 122609976631447) (lf 8456700000) (lf 122609976631447) (lf 122609976631447)) (node (lf 3227927) (lf 999902480764993548) (lf 3227927) (lf 3227927))) (node (node (lf 1812127763) (lf 9060712568) (lf 8560136017098110894116) (lf 1812127763)) (node (lf 137451571470506) (lf 8043618181331607306286) (lf 137451571470506) (lf 137451571470506)) (node (lf 9003074085041039229124) (lf 1022431474689376278) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3178833) (lf 7231970431693979353102) (lf 3178833) (lf 3178833))) (node (node (lf 10478020865789331144716) (lf 963882476215304220) (lf 999917877149237308) (lf 10478020865789331144716)) (node (lf 98530627489893313900199942) (lf 1035926878798266420) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1957999) (lf 846773493613166640) (lf 1957999) (lf 1957999)) (node (lf 2953019399) (lf 1044956069761974292) (lf 2953019399) (lf 2953019399)))) (node (node (node (lf 1204363) (lf 981880385338818606) (lf 846773490995822618) (lf 1204363)) (node (lf 3959791659) (lf 837756400163045406) (lf 3959791659) (lf 3959791659)) (node (lf 6107619411) (lf 112158508318796) (lf 6107619411) (lf 6107619411)) (node (lf 1024123) (lf 720658413146783756) (lf 1024123) (lf 1024123))) (node (node (lf 42334217674763) (lf 112159112544332) (lf 122058408460348) (lf 42334217674763)) (node (lf 93091568025198314593337380) (lf 1026932871938015276) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12691792317210438467608) (lf 1022418279878557708) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3260711) (lf 675618011176157198) (lf 3260711) (lf 3260711))) (node (node (lf 47832447049751) (lf 112155286667292) (lf 990895283255083046) (lf 47832447049751)) (node (lf 12685099188) (lf 963865986091106350) (lf 12685099188) (lf 12685099188)) (node (lf 9076870068535266394278) (lf 16846127130) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375457) (lf 122060555796494) (lf 3375457) (lf 3375457))) (node (node (lf 10805829777) (lf 117654187327516) (lf 8560226106682844512324) (lf 10805829777)) (node (lf 5436416069) (lf 125351037091894) (lf 5436416069) (lf 5436416069)) (node (lf 1941713) (lf 124809335210040) (lf 1941713) (lf 1941713)) (node (lf 9060483100) (lf 936836693490270230) (lf 9060483100) (lf 9060483100)))) (node (node (node (lf 1105927) (lf 98964972961844) (lf 122058407641114) (lf 1105927)) (node (lf 90673421238059478307651596) (lf 981871588641816606) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14832787653) (lf 8322285646) (lf 14832787653) (lf 14832787653)) (node (lf 3195139) (lf 792721504743063564) (lf 3195139) (lf 3195139))) (node (node (lf 81604190059559036492267526) (lf 981902375437156438) (lf 120959567921222) (lf 81604190059559036492267526)) (node (lf 9002857885867424759956) (lf 1026940568519524396) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1126021967399051466) (lf 1022418280012775438) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3211577) (lf 78069486534670) (lf 3211577) (lf 3211577))) (node (node (lf 3825410071) (lf 98959670804508) (lf 7674692308155511570480) (lf 3825410071)) (node (lf 1548465) (lf 98962489393204) (lf 1548465) (lf 1548465)) (node (lf 893003) (lf 124808529707088) (lf 893003) (lf 893003)) (node (lf 3457387) (lf 936836693356052500) (lf 3457387) (lf 3457387))) (node (node (lf 88255274378863047984037892) (lf 125352647884828) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8560262142083443769540) (lf 8322285622) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 679987) (lf 124808529051710) (lf 679987) (lf 679987)) (node (lf 86865042718727) (lf 6936768487716607623190) (lf 86865042718727) (lf 86865042718727)))) (node (node (node (lf 598033) (lf 125353251864630) (lf 120957286219812) (lf 598033)) (node (lf 1071953480082866342) (lf 98959670804524) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1098999269451923604) (lf 1026938371241181270) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 3293453) (lf 6936723446222775697420) (lf 3293453) (lf 3293453))) (node (node (lf 5435957261) (lf 8456503301) (lf 792723698531827748) (lf 5435957261)) (node (lf 11511025036863824265240) (lf 6862999539014284247086) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 827491) (lf 1022431474555158548) (lf 827491) (lf 827491)) (node (lf 3195205) (lf 7305649321597894688782) (lf 3195205) (lf 3195205))) (node (node (lf 32437673631771) (lf 6442893340) (lf 122058139222072) (lf 32437673631771)) (node (lf 11953832472922519257092) (lf 98964368638004) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1859787) (lf 124809469263908) (lf 1859787) (lf 1859787)) (node (lf 3441021) (lf 6936804515414115024916) (lf 3441021) (lf 3441021))) (node (node (lf 96218610196643) (lf 86869472018462) (lf 96218610196643) (lf 96218610196643)) (node (lf 12249124496039062568972) (lf 963872580610670650) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1728691) (lf 1044959921408114758) (lf 1728691) (lf 1728691)) (node (lf 95666571690028) (lf 936831191234363414) (lf 95666571690028) (lf 95666571690028))))) (node (node (node (node (lf 286731) (lf 9060712492) (lf 108862389141530) (lf 286731)) (node (lf 11879653543) (lf 918821190502891550) (lf 11879653543) (lf 11879653543)) (node (lf 44535523106831) (lf 1035930177333149754) (lf 44535523106831) (lf 44535523106831)) (node (lf 7986798679) (lf 6936615359831718608908) (lf 7986798679) (lf 7986798679))) (node (node (lf 1138699) (lf 102263642095674) (lf 882806692772347960) (lf 1138699)) (node (lf 3959873587) (lf 918836583665713196) (lf 3959873587) (lf 3959873587)) (node (lf 135804653068439) (lf 126452159676518) (lf 135804653068439) (lf 135804653068439)) (node (lf 3162395) (lf 122055186432012) (lf 3162395) (lf 3162395))) (node (node (lf 12013723795) (lf 86864371630108) (lf 6936768496512700645414) (lf 12013723795)) (node (lf 33539064504365) (lf 837765196524503086) (lf 33539064504365) (lf 33539064504365)) (node (lf 9003074083391570215076) (lf 138003608682518) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211609) (lf 990895281644470286) (lf 3211609) (lf 3211609))) (node (node (lf 34636696870935) (lf 112158239719452) (lf 122058944577598) (lf 34636696870935)) (node (lf 127008023060679) (lf 963872580610506806) (lf 127008023060679) (lf 127008023060679)) (node (lf 8523735119) (lf 1022424879364341808) (lf 8523735119) (lf 8523735119)) (node (lf 98964972404764) (lf 82467533045782) (lf 98964972404764) (lf 98964972404764)))) (node (node (node (lf 1597587) (lf 95666572329006) (lf 972874282441244698) (lf 1597587)) (node (lf 11745452171) (lf 918821193455861790) (lf 11745452171) (lf 11745452171)) (node (lf 6107586579) (lf 112158642765900) (lf 6107586579) (lf 6107586579)) (node (lf 2056411) (lf 675616914080448524) (lf 2056411) (lf 2056411))) (node (node (lf 81000833945388945089052676) (lf 119855693643854) (lf 114359947362366) (lf 81000833945388945089052676)) (node (lf 101716973740197) (lf 112158642372652) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311374549144) (lf 1022425976460066828) (lf 119311374549144) (lf 119311374549144)) (node (lf 3457327) (lf 6493929531958414721038) (lf 3457327) (lf 3457327))) (node (node (lf 84023517546408279848181766) (lf 6442811420) (lf 122056931262502) (lf 84023517546408279848181766)) (node (lf 34638576082975) (lf 981880384734838830) (lf 34638576082975) (lf 34638576082975)) (node (lf 66527500755045) (lf 137999716450340) (lf 66527500755045) (lf 66527500755045)) (node (lf 3514795) (lf 87970862546964) (lf 3514795) (lf 3514795))) (node (node (lf 11476967587) (lf 117656200593436) (lf 999917878491414608) (lf 11476967587)) (node (lf 7047094345) (lf 117654187327542) (lf 7047094345) (lf 7047094345)) (node (lf 1908913) (lf 1044959920468590648) (lf 1908913) (lf 1908913)) (node (lf 9060679708) (lf 1044923084547358742) (lf 9060679708) (lf 9060679708)))) (node (node (node (lf 581639) (lf 98964973010996) (lf 14764458010) (lf 581639)) (node (lf 34637904994343) (lf 86869875097630) (lf 34637904994343) (lf 34637904994343)) (node (lf 16443482329) (lf 126452159529038) (lf 16443482329) (lf 16443482329)) (node (lf 3514795) (lf 936836692819181580) (lf 3514795) (lf 3514795))) (node (node (lf 96217938927759) (lf 117656804851798) (lf 1044949473497514064) (lf 96217938927759)) (node (lf 34638441930791) (lf 8053850156) (lf 34638441930791) (lf 34638441930791)) (node (lf 14832845004) (lf 1022431474152505358) (lf 14832845004) (lf 14832845004)) (node (lf 3359035) (lf 122055320354830) (lf 3359035) (lf 3359035))) (node (node (lf 5973155865) (lf 981883680853491740) (lf 8560136023695180660784) (lf 5973155865)) (node (lf 1515681) (lf 837768491972378676) (lf 1515681) (lf 1515681)) (node (lf 909355) (lf 15235530912) (lf 909355) (lf 909355)) (node (lf 3391859) (lf 1044923084413141012) (lf 3391859) (lf 3391859))) (node (node (lf 125906229469349) (lf 126452293746716) (lf 125906229469349) (lf 125906229469349)) (node (lf 6107537483) (lf 125352782102582) (lf 6107537483) (lf 6107537483)) (node (lf 2007267) (lf 1022425980218163268) (lf 2007267) (lf 2007267)) (node (lf 918821194462494750) (lf 7674638250666331865110) (lf 918821194462494750) (lf 918821194462494750)))) (node (node (node (lf 79791760605869320014184452) (lf 8926494774) (lf 828753601639153702) (lf 79791760605869320014184452)) (node (lf 1071952929991475342) (lf 963869282075574316) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 48934106488855) (lf 1035947767908532314) (lf 48934106488855) (lf 48934106488855)) (node (lf 3244303) (lf 6936768482219049484300) (lf 3244303) (lf 3244303))) (node (node (lf 11879456911) (lf 1035953267681312868) (lf 8560081973902582349860) (lf 11879456911)) (node (lf 12416622761) (lf 837765192095285294) (lf 12416622761) (lf 12416622761)) (node (lf 1859779) (lf 1044959918052671508) (lf 1859779) (lf 1859779)) (node (lf 3342661) (lf 990883187016384526) (lf 3342661) (lf 3342661))) (node (node (lf 32437539397643) (lf 8321941532) (lf 1044956072177893432) (lf 32437539397643)) (node (lf 112713432342723) (lf 963869284625989684) (lf 112713432342723) (lf 112713432342723)) (node (lf 1663147) (lf 1022418281623388198) (lf 1663147) (lf 1663147)) (node (lf 3359103) (lf 846758097967349780) (lf 3359103) (lf 3359103))) (node (node (lf 8486285992611741450374) (lf 783713200205316126) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 112713566560397) (lf 102262903521338) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121131109) (lf 1044959922079203408) (lf 8121131109) (lf 8121131109)) (node (lf 102263507337260) (lf 1044917583901868054) (lf 102263507337260) (lf 102263507337260))))) (node (node (node (node (lf 77978150488493595035746308) (lf 810743599498428462) (lf 14899478554) (lf 77978150488493595035746308)) (node (lf 12416524453) (lf 86867861487646) (lf 12416524453) (lf 12416524453)) (node (lf 1712209) (lf 963882476215320652) (lf 1712209) (lf 1712209)) (node (lf 16577773782) (lf 990869992742436876) (lf 16577773782) (lf 16577773782))) (node (node (lf 9597722763) (lf 112159246368844) (lf 122058140024888) (lf 9597722763)) (node (lf 12550824099) (lf 1026922976333217836) (lf 12550824099) (lf 12550824099)) (node (lf 9076798002144061571222) (lf 1022395190134030348) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3490077) (lf 6051198666989325418510) (lf 3490077) (lf 3490077))) (node (node (lf 29139004497941) (lf 86867861291036) (lf 6936804525309719674918) (lf 29139004497941)) (node (lf 68723570860077) (lf 963865983540903982) (lf 68723570860077) (lf 68723570860077)) (node (lf 108203214782563847118798886) (lf 124806918242330) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3342681) (lf 972855590743687182) (lf 3342681) (lf 3342681))) (node (node (lf 122606352326807) (lf 119852807864348) (lf 122059749982270) (lf 122606352326807)) (node (lf 8486466154191170060422) (lf 102262903357494) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958063) (lf 124809335144496) (lf 1958063) (lf 1958063)) (node (lf 9060139036) (lf 122055857225750) (lf 9060139036) (lf 9060139036)))) (node (node (node (lf 106501) (lf 918833288956182580) (lf 846777889042399258) (lf 106501)) (node (lf 24741897609229) (lf 1026907583170592798) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728659) (lf 117655797940302) (lf 1728659) (lf 1728659)) (node (lf 1711436586065756220) (lf 792710503452590092) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 79174300680324) (lf 126452763508814) (lf 127554087092286) (lf 79174300680324)) (node (lf 99517816152213) (lf 8053702700) (lf 99517816152213) (lf 99517816152213)) (node (lf 1558312547387064346) (lf 138003474382860) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3260721) (lf 7969669057857863204878) (lf 3260721) (lf 3260721))) (node (node (lf 118208171532435) (lf 8321859612) (lf 7231952435987167510576) (lf 118208171532435)) (node (lf 69823216672815) (lf 1026916381008625710) (lf 69823216672815) (lf 69823216672815)) (node (lf 15638257893) (lf 124806919094328) (lf 15638257893) (lf 15638257893)) (node (lf 3359079) (lf 882786895388688404) (lf 3359079) (lf 3359079))) (node (node (lf 12013887651) (lf 119854821228572) (lf 12013887651) (lf 12013887651)) (node (lf 14564270279) (lf 117656200593462) (lf 14564270279) (lf 14564270279)) (node (lf 974965) (lf 1022431477239513148) (lf 974965) (lf 974965)) (node (lf 8926511132) (lf 999889287296352278) (lf 8926511132) (lf 8926511132)))) (node (node (node (lf 1630343) (lf 112159112134710) (lf 14899970074) (lf 1630343)) (node (lf 91277957943850287122169894) (lf 86869741076510) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16443449493) (lf 981902372954128470) (lf 16443449493) (lf 16443449493)) (node (lf 3227913) (lf 1044923083876270092) (lf 3227913) (lf 3227913))) (node (node (lf 783705509597364358) (lf 1026940570734198874) (lf 14899970208) (lf 783705509597364358)) (node (lf 93696104730989123407855654) (lf 125352647884844) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122610177982622) (lf 1044959917650018318) (lf 122610177982622) (lf 122610177982622)) (node (lf 3522875) (lf 846764700405825550) (lf 3522875) (lf 3522875))) (node (node (lf 14563877015) (lf 98964099989532) (lf 846777889176649784) (lf 14563877015)) (node (lf 4765294659) (lf 837768495193604148) (lf 4765294659) (lf 4765294659)) (node (lf 1941731) (lf 1022413883442593828) (lf 1941731) (lf 1941731)) (node (lf 3408249) (lf 990882087907393556) (lf 3408249) (lf 3408249))) (node (node (lf 1026919682161262724) (lf 783713199668428830) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13758980235) (lf 8456699958) (lf 13758980235) (lf 13758980235)) (node (lf 2023651) (lf 124809469526084) (lf 2023651) (lf 2023651)) (node (lf 86867861291015) (lf 7674674279463350894614) (lf 86867861291015) (lf 86867861291015)))) (node (node (node (lf 1646727) (lf 918836587491065914) (lf 120957420437542) (lf 1646727)) (node (lf 1369121227842879504) (lf 98964368425004) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 122610110882003) (lf 119855089909850) (lf 122610110882003) (lf 122610110882003)) (node (lf 3178773) (lf 999895883695128588) (lf 3178773) (lf 3178773))) (node (node (lf 14026940557) (lf 125353386279012) (lf 7969822192339821985828) (lf 14026940557)) (node (lf 34638710399003) (lf 95663954509870) (lf 34638710399003) (lf 34638710399003)) (node (lf 57731139018789) (lf 1022407285433204758) (lf 57731139018789) (lf 57731139018789)) (node (lf 3342663) (lf 792711603903922190) (lf 3342663) (lf 3342663))) (node (node (lf 85232590831888008332066826) (lf 963872580610506780) (lf 120958896029756) (lf 85232590831888008332066826)) (node (lf 15369543875) (lf 981883682867068980) (lf 15369543875) (lf 15369543875)) (node (lf 7315693645) (lf 1022425978204897318) (lf 7315693645) (lf 7315693645)) (node (lf 3473791) (lf 990895282047123476) (lf 3473791) (lf 3473791))) (node (node (lf 1384489) (lf 783713203023888414) (lf 1384489) (lf 1384489)) (node (lf 121510062301325) (lf 963872583295090746) (lf 121510062301325) (lf 121510062301325)) (node (lf 7852564533) (lf 1044959922616074328) (lf 7852564533) (lf 7852564533)) (node (lf 8926117932) (lf 990900779739562006) (lf 8926117932) (lf 8926117932))))) (node (node (node (node (lf 1138823) (lf 837765192095219717) (lf 846767993437601818) (lf 1138823)) (node (lf 15637881001) (lf 7527109338470707314718) (lf 15637881001) (lf 15637881001)) (node (lf 14027432137) (lf 963882476886474828) (lf 14027432137) (lf 14027432137)) (node (lf 13872496543863466164280) (lf 6936642381429482881036) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 13624270987) (lf 1035940073541779532) (lf 891816091050360892) (lf 13624270987)) (node (lf 33538930286629) (lf 102263037575212) (lf 33538930286629) (lf 33538930286629)) (node (lf 1777753) (lf 124805308317708) (lf 1777753) (lf 1777753)) (node (lf 3326245) (lf 7231790287708884205582) (lf 3326245) (lf 3326245))) (node (node (lf 12147925139) (lf 95660598984732) (lf 8560118003799113007142) (lf 12147925139)) (node (lf 68723570810909) (lf 95665833754670) (lf 68723570810909) (lf 68723570810909)) (node (lf 128108608413863) (lf 124807857881114) (lf 128108608413863) (lf 128108608413863)) (node (lf 3473755) (lf 990900779202691086) (lf 3473755) (lf 3473755))) (node (node (lf 122056529404054) (lf 8053702684) (lf 127558247841854) (lf 122056529404054)) (node (lf 4899528773) (lf 112158508154934) (lf 4899528773) (lf 4899528773)) (node (lf 1958065) (lf 1044959919931719728) (lf 1958065) (lf 1958065)) (node (lf 112159246352412) (lf 828750302433181718) (lf 112159246352412) (lf 112159246352412)))) (node (node (node (lf 1155205) (lf 981883683739484212) (lf 882808885621522458) (lf 1155205)) (node (lf 33538124849165) (lf 963857189729648670) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698569923) (lf 119854821228622) (lf 14698569923) (lf 14698569923)) (node (lf 14093884496544902529086) (lf 972854491231764492) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1171471) (lf 9060712526) (lf 120959433703492) (lf 1171471)) (node (lf 103915996881045) (lf 117655797940268) (lf 103915996881045) (lf 103915996881045)) (node (lf 122610379350219) (lf 124805308334094) (lf 122610379350219) (lf 122610379350219)) (node (lf 3424565) (lf 747675606019424270) (lf 3424565) (lf 3424565))) (node (node (lf 963857191877664902) (lf 95662746484764) (lf 8560118009296671146032) (lf 963857191877664902)) (node (lf 11732696719070832541726) (lf 95665968349230) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 15638241449) (lf 15235022910) (lf 15638241449) (lf 15638241449)) (node (lf 3309929) (lf 792721505279934484) (lf 3309929) (lf 3309929))) (node (node (lf 55528357404707) (lf 126450683084828) (lf 55528357404707) (lf 55528357404707)) (node (lf 15638012101) (lf 119855223881782) (lf 15638012101) (lf 15638012101)) (node (lf 974947) (lf 138003608993852) (lf 974947) (lf 974947)) (node (lf 783713205641134110) (lf 7674593214670058078230) (lf 783713205641134110) (lf 783713205641134110)))) (node (node (node (lf 598023) (lf 9060335670) (lf 828752502127525924) (lf 598023)) (node (lf 131403519221903) (lf 837765192095219756) (lf 131403519221903) (lf 131403519221903)) (node (lf 1098999269854691524) (lf 117656066457686) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 3178765) (lf 7231862344203410636812) (lf 3178765) (lf 3178765))) (node (node (lf 1140973581) (lf 119855693922394) (lf 747687702258040868) (lf 1140973581)) (node (lf 31339772813353) (lf 8322482220) (lf 31339772813353) (lf 31339772813353)) (node (lf 23623114840) (lf 1022418280415428628) (lf 23623114840) (lf 23623114840)) (node (lf 3350935) (lf 120957017636878) (lf 3350935) (lf 3350935))) (node (node (lf 12416458905) (lf 112155286749212) (lf 999902483717783608) (lf 12416458905)) (node (lf 8338874188302428700867) (lf 918833288486420532) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1958115) (lf 1022424878559035428) (lf 1958115) (lf 1958115)) (node (lf 3219847) (lf 6936768486617095995412) (lf 3219847) (lf 3219847))) (node (node (lf 88858040197222780681601030) (lf 86866653446174) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 42336231399437) (lf 918836585008037946) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056403) (lf 1022435875957178438) (lf 2056403) (lf 2056403)) (node (lf 86870345105438) (lf 7969840199041750106134) (lf 86870345105438) (lf 86870345105438)))) (node (node (node (lf 1646725) (lf 102263641718842) (lf 96767761170480) (lf 1646725)) (node (lf 1450159) (lf 5234933804) (lf 1450159) (lf 1450159)) (node (lf 135804250415303) (lf 125352782102624) (lf 135804250415303) (lf 135804250415303)) (node (lf 3293461) (lf 846753699920838668) (lf 3293461) (lf 3293461))) (node (node (lf 7674638256168252850316) (lf 126452897906790) (lf 846766894060372004) (lf 7674638256168252850316)) (node (lf 94905178115550791936065562) (lf 95665967775790) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 130307766132933) (lf 1022418280549646358) (lf 130307766132933) (lf 130307766132933)) (node (lf 3457357) (lf 6936804512115580141582) (lf 3457357) (lf 3457357))) (node (node (lf 33537051025429) (lf 102262634922012) (lf 999906882032795708) (lf 33537051025429)) (node (lf 15369609413) (lf 98964100350004) (lf 15369609413) (lf 15369609413)) (node (lf 7315497005) (lf 124809469280294) (lf 7315497005) (lf 7315497005)) (node (lf 8926117895) (lf 972858889278570516) (lf 8926117895) (lf 8926117895))) (node (node (lf 7046766631) (lf 810734797969588254) (lf 7046766631) (lf 7046766631)) (node (lf 130306960629901) (lf 1026922976333529146) (lf 130306960629901) (lf 130306960629901)) (node (lf 2023543) (lf 127558584352872) (lf 2023543) (lf 2023543)) (node (lf 125351036813319) (lf 999917874599100438) (lf 125351036813319) (lf 125351036813319)))))) (node (node (node (node (node (lf 286727) (lf 8926461996) (lf 101165807632410) (lf 286727)) (node (lf 7046832169) (lf 810734802667208734) (lf 7046832169) (lf 7046832169)) (node (lf 8707854107422429315212) (lf 1026922978078392378) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523800679) (lf 6124958620587021942796) (lf 8523800679) (lf 8523800679))) (node (node (lf 1646745) (lf 1026922978682372154) (lf 122057603153968) (lf 1646745)) (node (lf 3959857203) (lf 8053506092) (lf 3959857203) (lf 3959857203)) (node (lf 118211661586583) (lf 8456732768) (lf 118211661586583) (lf 118211661586583)) (node (lf 3277079) (lf 8560136003903971360780) (lf 3277079) (lf 3277079))) (node (node (lf 10134659219) (lf 8926511224) (lf 122056797044772) (lf 10134659219)) (node (lf 1126003273486450858) (lf 837765194645454894) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 9003074085041039229092) (lf 124809334931478) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3244369) (lf 7305757407988951777294) (lf 3244369) (lf 3244369))) (node (node (lf 1279055281468375052) (lf 981896874993221660) (lf 122060556173372) (lf 1279055281468375052)) (node (lf 98531217785703672605851654) (lf 98964368982068) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8523735143) (lf 1022420481317765168) (lf 8523735143) (lf 8523735143)) (node (lf 9060057116) (lf 87970996764694) (lf 9060057116) (lf 9060057116)))) (node (node (node (lf 1335435) (lf 95666437881902) (lf 96761184387098) (lf 1335435)) (node (lf 3959808043) (lf 837756400431480862) (lf 3959808043) (lf 3959808043)) (node (lf 5839151171) (lf 112158642536524) (lf 5839151171) (lf 5839151171)) (node (lf 1040507) (lf 6124994649384040972300) (lf 1040507) (lf 1040507))) (node (node (lf 24740957921293) (lf 112159246762060) (lf 1044938478381236284) (lf 24740957921293)) (node (lf 93091568025198314593337364) (lf 1035940071326973996) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12691900403601495359512) (lf 1022420478901846028) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3309863) (lf 720658413281001486) (lf 3309863) (lf 3309863))) (node (node (lf 84022336846697872777953286) (lf 5234851868) (lf 999902482509824038) (lf 84022336846697872777953286)) (node (lf 34638576148527) (lf 981880382721572910) (lf 34638576148527) (lf 34638576148527)) (node (lf 8781695141208057757862) (lf 16846143514) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3408225) (lf 720658413683654676) (lf 3408225) (lf 3408225))) (node (node (lf 88521290481808) (lf 1035945568885194780) (lf 8560262135479863541828) (lf 88521290481808)) (node (lf 5973286981) (lf 8053702710) (lf 5973286981) (lf 5973286981)) (node (lf 1941681) (lf 138003474743352) (lf 1941681) (lf 1941681)) (node (lf 125353386082332) (lf 972865490509299734) (lf 125353386082332) (lf 125353386082332)))) (node (node (node (lf 122887) (lf 98965107179572) (lf 1044938474622779418) (lf 122887)) (node (lf 90673421238057828838834188) (lf 1026907583170740254) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14832787605) (lf 8456503374) (lf 14832787605) (lf 14832787605)) (node (lf 3260675) (lf 828750301762093068) (lf 3260675) (lf 3260675))) (node (node (lf 81605370651179753903570950) (lf 981902375571374166) (lf 122059079548998) (lf 81605370651179753903570950)) (node (lf 9002839869819446395028) (lf 119855089664044) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1126020867820241098) (lf 1022420479036063758) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3227961) (lf 936826793187557390) (lf 3227961) (lf 3227961))) (node (node (lf 5972893719) (lf 837768490630152220) (lf 7969840213335401267248) (lf 5972893719)) (node (lf 1548449) (lf 98964100005940) (lf 1548449) (lf 1548449)) (node (lf 892971) (lf 124809066578008) (lf 892971) (lf 892971)) (node (lf 3285391) (lf 972865490375082004) (lf 3285391) (lf 3285391))) (node (node (lf 88255274414891845003001860) (lf 125352782102556) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1663051) (lf 8456503350) (lf 1663051) (lf 1663051)) (node (lf 111830139851395718072385586) (lf 15235514430) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 86870478733342) (lf 792716001950433302) (lf 86870478733342) (lf 86870478733342)))) (node (node (node (lf 335897) (lf 8053506055) (lf 122056797847588) (lf 335897)) (node (lf 8781442908838841073806) (lf 837768490630152236) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1098999269854576788) (lf 117656066654294) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 3326221) (lf 747674508118507532) (lf 3326221) (lf 3326221))) (node (node (lf 5436219409) (lf 8926511200) (lf 7969786163542802956324) (lf 5436219409)) (node (lf 11511308765289750364184) (lf 810743596881182766) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 843875) (lf 124809334915092) (lf 843875) (lf 843875)) (node (lf 3227973) (lf 6789149494732342476814) (lf 3227973) (lf 3227973))) (node (node (lf 50029859676187) (lf 125351036895260) (lf 990900782021263416) (lf 50029859676187)) (node (lf 97926681079912863791333380) (lf 98964502855732) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859755) (lf 138003608797220) (lf 1859755) (lf 1859755)) (node (lf 3473789) (lf 828743699457835028) (lf 3473789) (lf 3473789))) (node (node (lf 127005338443943) (lf 86869740453918) (lf 127005338443943) (lf 127005338443943)) (node (lf 121510062301387) (lf 102261024473146) (lf 121510062301387) (lf 121510062301387)) (node (lf 9224480056518695862450) (lf 124809335406672) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 98964972404780) (lf 972859988790198294) (lf 98964972404780) (lf 98964972404780))))) (node (node (node (node (lf 548875) (lf 8926511148) (lf 114359947362330) (lf 548875)) (node (lf 12416524455) (lf 86866653528094) (lf 12416524455) (lf 12416524455)) (node (lf 12322920481182758551622) (lf 102262903865402) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7986798647) (lf 639588117061419020) (lf 7986798647) (lf 7986798647))) (node (node (lf 1006739467) (lf 102263507894330) (lf 936849888300892216) (lf 1006739467)) (node (lf 12550840499) (lf 102259816349740) (lf 12550840499) (lf 12550840499)) (node (lf 135804116066455) (lf 126452293894246) (lf 135804116066455) (lf 135804116066455)) (node (lf 3195163) (lf 1044912086343729164) (lf 3195163) (lf 3195163))) (node (node (lf 14161207443) (lf 86865042718748) (lf 990888686185218086) (lf 14161207443)) (node (lf 33539064504349) (lf 837765196658720814) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892455) (lf 1044959918186889238) (lf 1892455) (lf 1892455)) (node (lf 3227993) (lf 999902480899211278) (lf 3227993) (lf 3227993))) (node (node (lf 34636696870927) (lf 112158508154908) (lf 120959567183934) (lf 34636696870927)) (node (lf 127008023044291) (lf 981886979388424246) (lf 127008023044291) (lf 127008023044291)) (node (lf 8523735087) (lf 1022425978875985968) (lf 8523735087) (lf 8523735087)) (node (lf 98959536390151) (lf 936831191234068502) (lf 98959536390151) (lf 98959536390151)))) (node (node (node (lf 1597603) (lf 95666438127662) (lf 120958090608666) (lf 1597603)) (node (lf 12550758563) (lf 918821193724297246) (lf 12550758563) (lf 12550758563)) (node (lf 1761491) (lf 117654187327566) (lf 1761491) (lf 1761491)) (node (lf 2056379) (lf 990874390789013516) (lf 2056379) (lf 2056379))) (node (node (lf 81000834017446539126980612) (lf 8926265422) (lf 118757993939006) (lf 81000834017446539126980612)) (node (lf 101716973740181) (lf 117653516173356) (lf 101716973740181) (lf 101716973740181)) (node (lf 1794139) (lf 1022431474018287628) (lf 1794139) (lf 1794139)) (node (lf 3178801) (lf 6936651389728249266190) (lf 3178801) (lf 3178801))) (node (node (lf 84023517546408279781031942) (lf 125351036813340) (lf 999917875672842278) (lf 84023517546408279781031942)) (node (lf 69823216705583) (lf 95665565466670) (lf 69823216705583) (lf 69823216705583)) (node (lf 66527500754985) (lf 124805711134758) (lf 66527500754985) (lf 66527500754985)) (node (lf 3539297) (lf 792714901499101204) (lf 3539297) (lf 3539297))) (node (node (lf 12013838499) (lf 119853210615836) (lf 8560262142076933308496) (lf 12013838499)) (node (lf 7047159881) (lf 1035945568885194806) (lf 7047159881) (lf 7047159881)) (node (lf 15638077617) (lf 124807186726972) (lf 15638077617) (lf 15638077617)) (node (lf 8926494748) (lf 6125057705276382412822) (lf 8926494748) (lf 8926494748)))) (node (node (node (lf 1171591) (lf 102258474139653) (lf 14898675738) (lf 1171591)) (node (lf 26941189316623) (lf 1026907584781385758) (lf 26941189316623) (lf 26941189316623)) (node (lf 14832836757) (lf 8322482254) (lf 14832836757) (lf 14832836757)) (node (lf 3383707) (lf 972865489838211084) (lf 3383707) (lf 3383707))) (node (node (lf 96217938911371) (lf 117656670666838) (lf 120960775880792) (lf 96217938911371)) (node (lf 34638441930775) (lf 8322285612) (lf 34638441930775) (lf 34638441930775)) (node (lf 122610245099679) (lf 124809334865934) (lf 122610245099679) (lf 122610245099679)) (node (lf 3391803) (lf 747685508603494414) (lf 3391803) (lf 3391803))) (node (node (lf 10268893333) (lf 98962489376796) (lf 120958090723376) (lf 10268893333)) (node (lf 1450145) (lf 837768493180338228) (lf 1450145) (lf 1450145)) (node (lf 614443) (lf 16846143648) (lf 614443) (lf 614443)) (node (lf 3424627) (lf 6493992585651732906004) (lf 3424627) (lf 3424627))) (node (node (lf 810740302977712260) (lf 8322482204) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 6107553867) (lf 126452159529014) (lf 6107553867) (lf 6107553867)) (node (lf 2007251) (lf 1022431477776384068) (lf 2007251) (lf 2007251)) (node (lf 86866653331463) (lf 999895884366217238) (lf 86866653331463) (lf 86866653331463)))) (node (node (node (lf 1187975) (lf 9060712502) (lf 846768000148668454) (lf 1187975)) (node (lf 1450033) (lf 98962489376812) (lf 1450033) (lf 1450033)) (node (lf 47834326425623) (lf 119855089713242) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260687) (lf 792710504392294412) (lf 3260687) (lf 3260687))) (node (node (lf 14026940559) (lf 125353252028516) (lf 6936804524210208047140) (lf 14026940559)) (node (lf 12416622745) (lf 95662746550318) (lf 12416622745) (lf 12416622745)) (node (lf 1859747) (lf 124804636295190) (lf 1859747) (lf 1859747)) (node (lf 3162439) (lf 999890386271125518) (lf 3162439) (lf 3162439))) (node (node (lf 50029725442059) (lf 8456159260) (lf 882808885621538876) (lf 50029725442059)) (node (lf 13490495683) (lf 963869284760207412) (lf 13490495683) (lf 13490495683)) (node (lf 9224444023323630321834) (lf 1022420480646676518) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3383707) (lf 7231970434992514236436) (lf 3383707) (lf 3383707))) (node (node (lf 1035920284480454790) (lf 6862972508620426952734) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 121509793849485) (lf 963872581281824826) (lf 121509793849485) (lf 121509793849485)) (node (lf 8121131061) (lf 124809335472216) (lf 8121131061) (lf 8121131061)) (node (lf 102263641554988) (lf 999906879482658838) (lf 102263641554988) (lf 102263641554988))))) (node (node (node (node (lf 1138821) (lf 95666437537838) (lf 127554087092250) (lf 1138821)) (node (lf 15637749925) (lf 86869472100382) (lf 15637749925) (lf 15637749925)) (node (lf 53331750412365) (lf 112158239735884) (lf 53331750412365) (lf 53331750412365)) (node (lf 66528306077753) (lf 720657313635139596) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 11476770955) (lf 112159246516300) (lf 1044936279357980728) (lf 11476770955)) (node (lf 12550824083) (lf 1035930175722176556) (lf 12550824083) (lf 12550824083)) (node (lf 9076770979996205891734) (lf 1022398488668962828) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3522845) (lf 6124985643284297842702) (lf 3522845) (lf 3522845))) (node (node (lf 83417800140907063963435012) (lf 86869471903772) (lf 828753595062485030) (lf 83417800140907063963435012)) (node (lf 68723570860061) (lf 95663954706478) (lf 68723570860061) (lf 68723570860061)) (node (lf 108203214782563297027211302) (lf 124807186710554) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3359067) (lf 120955809021966) (lf 3359067) (lf 3359067))) (node (node (lf 122606352326799) (lf 6443089948) (lf 122060286918718) (lf 122606352326799)) (node (lf 1035945575462789254) (lf 102263037575222) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16040911023) (lf 138003474677808) (lf 16040911023) (lf 16040911023)) (node (lf 102263507337244) (lf 738678309885607958) (lf 102263507337244) (lf 102263507337244)))) (node (node (node (lf 172037) (lf 918833289090400308) (lf 101159230963738) (lf 172037)) (node (lf 33538393350181) (lf 86869472296990) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698602707) (lf 117656066375758) (lf 14698602707) (lf 14698602707)) (node (lf 1711436586065690684) (lf 828739301008424972) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 918813498284261508) (lf 8926462030) (lf 891820489096872004) (lf 918813498284261508)) (node (lf 103916265447573) (lf 8322138156) (lf 103916265447573) (lf 103916265447573)) (node (lf 1558312547386998810) (lf 124809469067276) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3309873) (lf 990874390923231246) (lf 3309873) (lf 3309873))) (node (node (lf 711652314142883974) (lf 8456077340) (lf 7305739412282139934768) (lf 711652314142883974)) (node (lf 69823216672799) (lf 1035923580263383086) (lf 69823216672799) (lf 69823216672799)) (node (lf 15638257865) (lf 138001058627640) (lf 15638257865) (lf 15638257865)) (node (lf 3424615) (lf 120956211380244) (lf 3424615) (lf 3424615))) (node (node (lf 8338730055520019054755) (lf 119855089664028) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638012103) (lf 119853210615862) (lf 15638012103) (lf 15638012103)) (node (lf 958563) (lf 124809335242812) (lf 958563) (lf 958563)) (node (lf 8455946247) (lf 6936723451720333836310) (lf 8455946247) (lf 8455946247)))) (node (node (node (lf 139271) (lf 112155286749191) (lf 127558113624090) (lf 139271)) (node (lf 91277957943849737030778894) (lf 86869875294238) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14832672917) (lf 981902374564741206) (lf 14832672917) (lf 14832672917)) (node (lf 3260681) (lf 6789140486433576091660) (lf 3260681) (lf 3260681))) (node (node (lf 783713206245908614) (lf 1035947769988956250) (lf 127558114082920) (lf 783713206245908614)) (node (lf 93696104730989123407855638) (lf 125352782102572) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14967062686) (lf 124804502077460) (lf 14967062686) (lf 14967062686)) (node (lf 3309885) (lf 87970460188686) (lf 3309885) (lf 3309885))) (node (node (lf 10805780629) (lf 98964368424988) (lf 7674692312553558081592) (lf 10805780629)) (node (lf 97322144410151951708749891) (lf 7896125296833490157620) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 2056429) (lf 1022418281489170468) (lf 2056429) (lf 2056429)) (node (lf 3424633) (lf 6936723450620822208532) (lf 3424633) (lf 3424633))) (node (node (lf 1026919682362613892) (lf 810734797835304990) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 14698504387) (lf 8456732726) (lf 14698504387) (lf 14698504387)) (node (lf 2023635) (lf 138003609059396) (lf 2023635) (lf 2023635)) (node (lf 86869471903751) (lf 990893083158052886) (lf 86869471903751) (lf 86869471903751)))) (node (node (node (lf 1187973) (lf 918836587625283642) (lf 122056932065318) (lf 1187973)) (node (lf 1369121227842846736) (lf 98964502642732) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 122610110881991) (lf 119855224127578) (lf 122610110881991) (lf 122610110881991)) (node (lf 3195157) (lf 6936804511016068513804) (lf 3195157) (lf 3195157))) (node (node (lf 11879587985) (lf 125353252077668) (lf 990893084097576996) (lf 11879587985)) (node (lf 94905178124558541550665770) (lf 1026916379263418414) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 107598678076773038304280644) (lf 747680008159674390) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3375437) (lf 7305703364793423233038) (lf 3375437) (lf 3375437))) (node (node (lf 85232590957988797898440714) (lf 981886979388424220) (lf 122058407657532) (lf 85232590957988797898440714)) (node (lf 13758963909) (lf 981883683135504436) (lf 13758963909) (lf 13758963909)) (node (lf 7315693613) (lf 1022431475763118118) (lf 7315693613) (lf 7315693613)) (node (lf 3506559) (lf 999902481301864468) (lf 3506559) (lf 3506559))) (node (node (lf 2751782949) (lf 783713204634501150) (lf 2751782949) (lf 2751782949)) (node (lf 130306155323533) (lf 981886979791339578) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007269) (lf 15235530972) (lf 2007269) (lf 2007269)) (node (lf 119855693643820) (lf 999907978994302998) (lf 119855693643820) (lf 119855693643820))))) (node (node (node (node (lf 1204359) (lf 837765197128482862) (lf 91263626166298) (lf 1204359)) (node (lf 8560118009301034123428) (lf 837756397344473118) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14027432081) (lf 963882478497087564) (lf 14027432081) (lf 14027432081)) (node (lf 13872496543863466033208) (lf 666609714825691148) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 909820592747806859) (lf 112159112495180) (lf 936852087324147772) (lf 909820592747806859)) (node (lf 33538930286613) (lf 112155421147180) (lf 33538930286613) (lf 33538930286613)) (node (lf 66526963769431) (lf 1022407284762116108) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162407) (lf 7305577264003856629774) (lf 3162407) (lf 3162407))) (node (node (lf 12147957909) (lf 98959536521244) (lf 846767993571999782) (lf 12147957909)) (node (lf 68723570745373) (lf 95665967972398) (lf 68723570745373) (lf 68723570745373)) (node (lf 131407143297191) (lf 124808529051674) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490139) (lf 990906276760911886) (lf 3490139) (lf 3490139))) (node (node (lf 122056529404046) (lf 8322138140) (lf 7674737355146901635140) (lf 122056529404046)) (node (lf 5436416071) (lf 112158642372662) (lf 5436416071) (lf 5436416071)) (node (lf 1941737) (lf 1022420481854636088) (lf 1941737) (lf 1941737)) (node (lf 9060335644) (lf 846764700942696470) (lf 9060335644) (lf 9060335644)))) (node (node (node (lf 1220741) (lf 98964972765236) (lf 936852081955274778) (lf 1220741)) (node (lf 59926403915789) (lf 963857189998084126) (lf 59926403915789) (lf 59926403915789)) (node (lf 14698569875) (lf 119855089664078) (lf 14698569875) (lf 14698569875)) (node (lf 1720444884832141374) (lf 120955674509324) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 43432789811215) (lf 8926511182) (lf 122058945331268) (lf 43432789811215)) (node (lf 134702322458773) (lf 117656066375724) (lf 134702322458773) (lf 134702322458773)) (node (lf 121510733439179) (lf 137999447867406) (lf 121510733439179) (lf 121510733439179)) (node (lf 3522869) (lf 792711602964217870) (lf 3522869) (lf 3522869))) (node (node (lf 963857191810515078) (lf 95665565057052) (lf 846773491130138672) (lf 963857191810515078)) (node (lf 12685090977) (lf 837768490630168628) (lf 12685090977) (lf 12685090977)) (node (lf 1049465172316979368) (lf 16845635646) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3342697) (lf 828750302298963988) (lf 3342697) (lf 3342697))) (node (node (lf 55528357437477) (lf 8053850140) (lf 55528357437477) (lf 55528357437477)) (node (lf 14564335817) (lf 125351037239350) (lf 14564335817) (lf 14564335817)) (node (lf 974931) (lf 1044959920737026108) (lf 974931) (lf 974931)) (node (lf 810734797835190279) (lf 990883187553255446) (lf 810734797835190279) (lf 810734797835190279)))) (node (node (node (lf 335877) (lf 119855693643830) (lf 846766900637040676) (lf 335877)) (node (lf 96218744414351) (lf 918829986595848236) (lf 96218744414351) (lf 96218744414351)) (node (lf 990910679371776148) (lf 117656200675414) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 3195149) (lf 7969732107153134878732) (lf 3195149) (lf 3195149))) (node (node (lf 3288473615) (lf 119855693938778) (lf 8560036937906308562980) (lf 3288473615)) (node (lf 66524279136309) (lf 8456699948) (lf 66524279136309) (lf 66524279136309)) (node (lf 23623114832) (lf 1022420479438716948) (lf 23623114832) (lf 23623114832)) (node (lf 3547567) (lf 122056529264654) (lf 3547567) (lf 3547567))) (node (node (lf 14563942553) (lf 5234933788) (lf 8560136028093227171896) (lf 14563942553)) (node (lf 1613893) (lf 963869282075787316) (lf 1613893) (lf 1613893)) (node (lf 2056431) (lf 1022425978070679588) (lf 2056431) (lf 2056431)) (node (lf 3375485) (lf 792714902438805524) (lf 3375485) (lf 3375485))) (node (node (lf 88859811084653856798556166) (lf 981871586225520670) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388872717) (lf 918836586618650682) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056371) (lf 124809335324742) (lf 2056371) (lf 2056371)) (node (lf 86870479323166) (lf 990895282181341206) (lf 86870479323166) (lf 86870479323166)))) (node (node (node (lf 1253521) (lf 963872583899070522) (lf 891809493980594224) (lf 1253521)) (node (lf 1450153) (lf 117653515976748) (lf 1450153) (lf 1450153)) (node (lf 119311441649815) (lf 126452159529056) (lf 119311441649815) (lf 119311441649815)) (node (lf 3326229) (lf 7674692288364302270476) (lf 3326229) (lf 3326229))) (node (node (lf 1204243) (lf 126452763705446) (lf 7969840206738331500580) (lf 1204243)) (node (lf 94905178124557991190806554) (lf 7527109347266800336942) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 134705812644037) (lf 1022420479572934678) (lf 134705812644037) (lf 134705812644037)) (node (lf 3440975) (lf 828740400922951694) (lf 3440975) (lf 3440975))) (node (node (lf 33537051025421) (lf 102262903357468) (lf 8560172059089269456956) (lf 33537051025421)) (node (lf 8412634141899923931268) (lf 98964368785460) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1941733) (lf 138003608813606) (lf 1941733) (lf 1941733)) (node (lf 8926511111) (lf 120956211675156) (lf 8926511111) (lf 8926511111))) (node (node (lf 3288670245) (lf 7527082316872943042590) (lf 3288670245) (lf 3288670245)) (node (lf 8707854109071898132676) (lf 102262635233338) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523817079) (lf 5534662810227242549260) (lf 8523817079) (lf 8523817079)) (node (lf 125353386082348) (lf 122060555862038) (lf 125353386082348) (lf 125353386082348)))))))
set_option maxRecDepth 524288 in
private def p31017 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d8693a8760a5ab076c28a52d38b1e18f6312863ca5a317c42b986338c4a18ca355c7490d55400e0bd8d109e7b401479e817b1c8918d631286349e77400c721817b1e7548be02090608c7b18cc917863ca59f4b3c8bc47018e921c02967c4f522dd47fe724817b20111b368ff86cca59b18ac113832705ed1ab635686d0a59707046ac52c983ee360295ed2bd00d902c603692bd01614b1e2c985248e6f00fc0218463093a136a37fc7370eb21bfa399c7490e654b162c385128cab1d4432a806ca54b01b495281c2a5871cc43ac8764a41b054c045470b8e161a063ad86808ec718b4906474d8ec61d342e352c18e1a19de3ae8676a41b13446f1465f8cbe483413c52bf94ee0c4454e52bda55e194a95dc10102514ae60aa8136a56f1b1c35952b5866a2c32954cb9525522f5a360c7590d814ace2fa874f8eb21d3c2e346bb8ec61aea387c7510e1d19a63ad8668a5630c9c5eb52af8eba197a956c15f01ee022a955c32b25530cbc57d52a781f2022a952c6990ca5071e0238035011e037406281c70cda1a6e3a8869a91f323dc47c808aa547058404552a1850209fc04544678b2a09a222fc45f0b9e119a94fc297052a494294ec62b06561caa384c7590e114a6e36f86d48e731d2439c52358c560cac91a476d8c560a3419482f68c7b1db436686270c7a170417b5299a3ea1d7a94bc62b02e612da37cc6f924eb1d8c393523989ce48e25a3d275168d4a5630385870c752d1e3138b46a52703b406952918aca1784263528f8706144a926c63124994a362be80a923e14a2e1de808aa5130f4c21884cb098d46ee31791b9060e46ec14a829724a94a1e21284b28d1b1d6c34646578cae01b28dcc62f0ada08bc11891b88d8f1d4436346cb8e461b2a238c42508e1494e28e853e8e8b193c31d45518e8a154291bc59504c91c6631785e5052a0a5c92984c8861318bc26185e50611192e32587608c9f18a43b687710c9e192c3af8719246e151431b52858af649745b152458c520f342bc9244a50718bc1158304a50308ac2b7527f86fa0ffa93ec5d10bca118238bc76f0e2d493631484b7096a152c92646418c4e190293dc62f04620c1a93cc083010e069a5a3c72b168d49de2c686408e57182c31f46318c4a1db43b8864f0c961d7c38c86308c9b19343954631896e12d42a285b90c6149d619b8b46a4d315ec934863aa4e710cc21a8030a4e318bc18444998c5e4922249c4990bae124a937c58f0c4e182c19a863ca4db189c318923d24d7189c30385870c79145e2738516a4d348f431b52678422082c283526589d613bc0f647418c9e1d042a846398c72498e2a8875f0ede1d02930c4e90ba2470490182110a0d1c7e326871ea4bf15e492ec62724b218c492dc75f0c9e1c5c3b691e4a4b30f3c2c686270b6a16e431d91f30965495e3b18718a4ab0f64929c3d7006149461ea83d1006147ce8f98718a49f48ec3b9524d8b7e18ea925c4ed09de00c2924c437099e1322923c6090c751bf63a486fca48b1dc432587190eda193c3af86310b7212ca921c6270c7949060d981f2a47f08ac134523da45e1db291dc7590e6d1d0e3a18550a4730e0c28b52378c5212cc2dc8634a46b0a3417b52338c4a18c231dc6270c751bde25983e30e2e1dbc37b52318e2e48be3b7875e8d5b1d24356522d8d5a1d243ba522b83d6165c0f7522980a607ac2cb9202a44f0ba403686c90caf1d1c32b522586b20e4a165c041041606ac0e942c1858217441655223886e130a910c10b0212179a180c28f060102d62ca80bb016a160404c822d0add3b6e0a68edaa43f17642f2849088eb11d423c85e6a43b00fc0ac808aa43714741db920aa42b13ac28f856ea19b06ac0e850c38bf60b12860d21521820e9486650b7a16e0e7c1ce90b8a16f430c1d290b6a433350c1cf8d44a42f06c41195215875a0ea485c505983f207fc82c520b80a6482a909c053041e022a908c20505c9483e1e9856ea40b07fc0068001046e070c9028270a41b1d74358520b83de00bc1ca44838912120c2f3520980aa0edc0455207807a02d2902c6b10d331d7434c52038416480a19fc349067e44fa901c053035607ba900c053041a07c2377c75b0ddd47fe327875f0c7147f631286cd0da6193c326875f0e3e12d425b85b90a8a18e28fdc6270c160cdc32151f9a3a2153c1f251f7886e18b426483d7072547d63b786cca3e7192c3b851f1882e0f241f151b7a36e13228f7d16f1cfa0f7c8b851ed882e137a367c6270d9e1b4c325864d0ee21c7c31d854b096d47462be91d0a39f13942fa8577239d47ae14782c88a0b13a428251e98d0a1d4433651e78c5a0f4c26351e58c4e16341e7863b0b7e12ca8f1c62706620594189822505f547860b982fea3bf46fc39251dd89d20df428651db8be615ec18d8632a3b3189c31f86410b6a150431951d38c4e05948e9864f0ebe18d42da85bb0c7e0be48ebc77123ab1d8c36751d38c4e1b343b682f90b8218fa8e8c0a9048d473e0e084faa39b105c26d51cb8c4e1c5c38c864f0c961d7c3b886310a8218ea382c6690eb61c128e4c6270b1e088c31e91c78aa21dc43a1c7630e8547162f585790c65470e14682fca3830a540f751bf8ede1db2181c62f060546f63268776a377131c2f28306a373131c8dbc43d087e00c28dac35b073146ce1e48383081d) (ReplayFast.packedGroup 6 0x4e3e30985e6a71b17e4282538b812a00c29c4c57b24654c8e2f99322a61715e498553878be6472c9265385829e04da9c1d24f0c1d4e063098524a6ff0a3c18146318c6218fa3b7c5910edd4df61188304a6f702f4134537984564d1a9bbc31d26eb17cc31a53738e2a187a9b8c31723fa18d4396875f0a9e1c5c25b536f86b2118a9b6c0c30b224b8a9b5c5eb25f94da614682f8a6cf055409e536581e2100a9b1c20f03e14d86040935f810a069a9aec15d034e0204178535b851e0b129acc34504c94d5e20a84dea6ab054409b53538a8a48ca9a8d1df09b91d261988748a69f0a3c2f3534d8bfe17ac99e534b8ae617c49195349812e481a9a3c32306014cf68e584b30a8a152c99e5345a47a18ea9a1c7270e4a192c8df9341a466150431d533fa37e12cc2a5863aa67b18ec3b8933b8c9648ca997d267265e07aa99cc49d0c354cde218845ca66b48f431953338b2e148a998c1af039d4cbe0d58506a65b0d641c852f9899610c498392f906fa0f0c256815b08c949a697e841724d21da2995c42f08b94ca609b802501b14c9e10881eaa64b495c2595323863a18ca990c3650dba01b2391c7230ea50de62c183790a094c7e16d82c2a63b192c3aa4639879218e298dc153026d4c662f6852d0c394c5e134826b045207ba98ac15902414c4e1158306a5f3160c97c5311a4420482987c653261b1a9c13b530ba46218ca984c57b0c654c1e21884cb06fa1172982c12b26071a0432453018bee141293fc58324fd4bfe26584c4a5fb15e491952fb8b0617dc97cc37d0a091cfe20b873ea5e715e4930923124654b1694c82faa57703bc06b528f81f2069a943c477095949a632684daa4c310948fbc3cd096518e63128227062e18e28f0c21303ad474e1e784b2a387194c3538278a36f127c30d51b381da035a3b7c2230aa11d761ac8394816300d405846f78c521bda3adc62524d11d6602792f2816b00f405a47578c5a46da12bc33304ad1d46306928e8e9701548fb4749862e474a3a3c62b23c11cfe2c491b28e07139c381473d80924aea39dc4e725891cd631492868e63014c930472b8c4e1caa17dc62b05f513de27284f6822f00dc08b451389ce144a0e2c0390389070e01c81c286cf00ec1b3436580760d921b4c03b06d102be01a80ae815700d405540ad806a02b2095c049025504a60248128825f0124097412d809204b2093c049024d046e01b811a818b011c06240c9808e0322063c047018d032e02380ca83bf012c0ef41e1809607820eec04b03b90dae01d836a83c7012c0f14119806e0462396c62b23850e1e0268386871301341c44385809a0e121c5c04d071518fe313863e8a2b139c28a45c78ede171a391c76f0e69191e3a386468dd31d1c37446a58e8e1a92331c7470cc51ad63a386b48cdf1d1c33746f38e8e1bca378c7510e751b9e3a886e68d471d4435146858ea21a1233cc7510cf11b7e3a886f08d7f1b7c35f46978dbe1a5a34ac72d0d2915463a4855086af1d641ab47158eb21d5a35ec7590d791bb63ac87308dbb1b7437646f58dba1cfa372c6dd0e291b8636e86f48db71c8c39e46d78e461b6a35bc7230dad1a9e39186b68d3f1c8c35346458eba1912347c75d0dc9196e3ae868e8cb31d6c34f45c78e96171a1abc6e106ad01b632d806c8ca7196403646518ca601b2324c65100d9005632480148c8f191c00a46458c8a005236ac6d50dbe1de492152778c4e49da17bc62b05ed0bfe31582fe85f318ac17c42fd8c560bf231bc6250c6d471631291c4896f18a425b44b38c5212ca25ac629096912e631484b889f3139427c44fb89ca13ea972c05525c94b7e27692dea573014495c5293809e4a4a963c4eb258d49060299240a453082c914522b80a648aa97bc0f3240d499e2749266a44b015491252f58b1a491a924c62d2491488e3169222860318bc18050cd8416433290dc211243507ae02981ea83db014c0f641ef80a607ba0f9c05303e50e5602a8394873301541cc439380aa0e4a1c8c05507210e5e02a8396a36b01548da41f180a607c20e8c04103a1470602991c0898b18b426244c38c5a130a264c62d0991131e31684c6817300f405c41b789de06da1aec4ed06b9048601f812081ab013c06a40d9809e0362294c4eb0a5104e602881388277014409d413f80a204fa09ec0510279035e02780d681a3013c06840d3809e034a05bc03d016d02ee01e80ba826f014409b450789d2141a285c4e90a15149e27585268a4b13ac292452389d6148a0e7c041039d075e02081d683a701040e941d5808207521bfc04306fd0c163178304860f18bc18351db8c4a476a284c4e90a111436274850ca45b013c91652898c5a4a22948c62d252149960299264a5e7034404d92f1813a15ba977ce251e4e05ec7c352ed8bce044497352eb8ace08c411785e725d310e421d8030a5cf159c2b2809f249546f6886913105a23f12381c5870a29190e313858d0826190c8de8702a45b03bc91652e586b60e4a916c09d01a547ee027805304cd095e2c780c323f648b412b52e38792105c20952e1885e118a96fc3b507760d7296ed0671e960a8484a52db9e3246542069190a5b342ac76b840d21593a4e75d8e0302f63a4a96bd0131f52062c76e46cd8c4a1b3296ac32f064e21c2307c4e70b16183c96a52d38be2089c93ac32f25a5)) (q (ReplayFast.packedGroup 6 0x31aa80c18b27b5536e01b94daa9ff00dc0a583ab29b553f60c993e2a9f725ec4a8831113890e1e1aa8511070d53e60749206a9ef00f4078808a84bb17ac319425984b209742b754f588da04a21f4c0f507d2026405b54f382060a8408b54cd847202ba124c1fb299909061208547049153c61db851d25c953be28082caa9db055423d8138a9d7194ca74c6cb05c9539e01480d4a9cb10842c08406a9c7026c12c80d4a65b0ec499654e180760e9c32b54df8126031266ec46d1a1d336e66d8d571b3e0a8c66e54dd8286040409354cd859a0b92a64d4c91bb20e946f652c9a99a4b246b454db8cae536633d8118a9af01248e154d58cae186436482eaa7bf13a427793de999b039c06f8ccca9a7065c13654d185a2340266dd4d119be0a7466d54d1853e0a846ac54cf87ea02daa66c20303fa354aa65c03b00723572a64c3ad0752373a952c1a92549531e00e806f016d527615c949ca98b012c0238cc0a98717842e68462a983025406a54bfa97e36740fc8d80a97f081c0fe8d6a8f230ed43c854bd8d2a1b4a385c1290e161292a47c14f291d52ee33480c4a93b13a4277949ca973369430c8deea96f009405b54b589ea3502a59c6e90d0d340e02680491a0552c60128120a95f17542f084eb09da0e4c24b54ad89d613bc0f754ab89d213bc10b81d28f2313ac276847707291e363c6879101151e2e3c4878b011552a61f894a787720dfa676cd6919da0a846d654a580da1b741b554a38c8a1ac2a50c1ef04c9527e07a8420a93b08540e9549b8bea13d415254999a6a34ac1508cd8a92f37846f8846d1a1552561e784b6a4a70edc92954938ca61b2c90854918aa6156c13453f382aa4fcaa47c1070241494e108925291e3186427a88f0a91b121c24785e6a917083c0f75489820e053c09d54878356073aa42c2532219520e0ab8120a90314a49938522a033143410b8504893304dc24c813a9ea3406472c817b1ea151fe74291030472452a07dc0f301f6100a9b2c0f926c951f62c0841f01e210121b6c581083a0db4201547b8b620d42a20c051009e0682a1fc719285e49c238cc5e50e3150be2b6822f04621d5a9b9d3730ee524fea178752923b24fc4a18941288224742ff8771287d51e610a81d6923b192c9c4891ca8ef13ac30993a2a87f50fc31d547588c60fe423054738b0216ca9d1c42f27454c2e3048425267949869859260a8e34cd431d546f884a51aa3a8c4e70ea151b62f284bb237249c2a35d2332462474aa34c603093e519e9199465a63a186aa31c02b03d551860a9813ca8bf127424a471989920f6438c545d886e1242a2dc3c9081d516624c856d24e1515e3b987150c3551561e99248a3bb17dc8ee545381c609c405592af0d615146921854d05ed513e3098522a89b085c0eb45c7850a171aa25c3bd06fd51261c192f50eea1c042075447a3a61c7c3b48636a74f1bf435583e1274e090aa22c22505ed5106a20893ea88714ac97d54418bd62502a1fc58d127950f62ff863aa8770f4c1eb837ea8730dc41ae531f8eea1dcc399871509f218740dc931ea86f17641615435885e12b2a19d1bf248550c618b8636a85f46fc31d542d8be60c44319542b8056009409893d6a8530a840e1542782765096087810d0bcd19ce3708672a847038405686610dbe10341c254218452507e0f4859704c95076080811a8813154c2b08402880310242ac840087fb0ff41f7856ea8370a541178306a833045c17286cb0cf950161ce8355023250141b254178a22077aa0ac153041e0bc2a09c2d30a220782a08c03501ca192223ec51908fa0e52a07c3c30a7e14342bf853ea81b17e4286540b86aa0d927fbc04d00923fda333c3650dba199aa04c08509590046093801103b94bfe1e992fea80f17242eb8460a80b1b7433f540382be12b2a00c3a30ca94ffe1768350a7fb0fa41fb856ea7f7052c080846d0255110622084510bcd4fe614982f0a7ef00b41c852218202046215fc2170056488415f93e78a02074a855c20b03d542a685893e7215242ac22590aea7e711fc09d50b58a3214fa855c3a721520eac85690b107e20ebc85a83a721520e84855835907364fcc1bf53f5820605ec08c53f38a6a0e4a9f8c08f018e02b4957866aa7df045c9dc8128a7db06c404285d10a0e07ac0388079010a08b40e7829300614fae04780c8a7d301fc25653e7874a42b41d485ab21694f9626584d0a7c7025407480d2a7c3490c8ebd1d705ed4f7e10981d2a517010c94553dd8a82490a2e0c5c105ed4f6e04980c69d3b00dc01d8e9ca7b307e40f146db8db614ca9ebd2e909294f56303926b249e1cea9e9c5d90bca12529e8c11100611d761d8875ca79f06a40e153cd99da0a8c6b453cb808600f420153c98c824f1e8ef84de84af076c12b53c5863e4f0e2bd8636a783020c0d341bb851206ec15453bf81e202ea9dec15102794eee07580d6a77319dc34153b781d202ea9dac58f24854ece0c58ed6854f1af415353b18bd618d29d7c22b24e11c4632b8711094d4eb62bc8636a75716fc2a584b285af0a1416b53a98eee1da4320863f0a8216d491953a783720d7c28653a58bfe4e429d1c5fb0bcd4e860e085f509f14e7e19b872aa73b0ce42c78640a73718043a7539982e60bf29cbc1c105494e562bc9390a72717ac9c8d233247a18fa975d2eb060d) (ReplayFast.packedGroup 6 0x46403580db01ca037483d91451de60f04a84808b228e054411a91432a9605da11acfc50cea1a0407f802529ea06240694177804a007c00c802d0722034c0cb942a80d739b49f380ff1eba046433d86630cea1a34340955f00d6438c01b8067005600b46c28d871b12536c1cd956707b65444a7f83a7074245048a1837f09fa552ca128fc5204a556c048910d015606a411f82350c8e0f2c1f093a70df61b441ab8427085604a4095876d02ed54467ae93e72abe03fc03394db228e548c016839d074a54448a1556781fe046433d8663015a0244812554b8a320e4aaa0ce6d02f64092a97c3c32ad14f9e83d8f5d204a0094aa042dd803e40940bd907b1cda0544a7b4161a9ea10340b0406b9eba00dc0338025003e01ac7e2902527ce41ec0a8952f05ba05ec736914929ee03c4a7e80b707ea552c1db8ef307b645148a0914301c2543a16ecf5d00d63f14a97955f20f605449f3806701fe009400f801905ba536c8a080db011648241e09143228a501407283db2a6154be6c38d89029605248a391312a5e5596240954eaabf00acaaf42dd80d63f1483d815127ce3d7403380ff003e361c6c482dd2516450c06d804d29b55476a8e8e6caabf013402591432ab644329f3c06b1f8a00b46c38d8907364f9c8a182dd22820e9c8a3850188fe0e42035c02d1b0e3624035914305ba450428083a7074a451ca88d1452a22452aa84c15f01f25452280c501296700ac0e750b580fe0bc2371c07f29ee03e473683df2289140637185011eba01ac8a18143009200dc033801905360a4ca0e82c50cf6195c06d956524111b8e0359143024600ac0e982932ace00ac0e983b7005a361c6c4853f0a320ab421d839085bb0edc012801f003200ac281927303a60a4c2fd90b50bcd01ae7ae8143009200dc03380ff004a007c00c802b005a4f9c0359147017e45041de85032a1249cc0e9829b0bf6046c23094750cf60fc47368657057f03948a240bf88da050c024803700ce03fc012802b06aa0afca0e829b03a613c41b486e30d1e1bbc34080bf0ca10afe236804900ce03fc01286750cf61bbc3408657017f0e14a7a80db017e05860c4953c80d74f9c0358f5d00560f0c15f914102c252cc16e81d282c3007c00c80db01160584a77d131059e44faa59c4f106aa050c024803700ce01b436e8368a7cf0e841ce9147057e4502035cf5d0286012401b806700d6451c1e182bf22820d54a59806d0dba4f9c2788368a7cf00ac9f381d2a967007c00c80db01164fee0af907aa7f30fd48a453e79eba01ac8a382dd85260f0c6c485fb058a553ca3b853e857f00ac28181d305264fe4861406b828603fc01593fb0d0619dc03591410a06074c14d811a80d74fec3418677028652cca0e84f10536074a033c02b03ea01aca778fc52abe44c4100820921c645349f383b707860ef48a1914722820afc7ae806705360b740e984f129650afeaaf91310412453410090e303f644340fa802b1b0e362415f53e7aabe44c4104914d0402438c0fd910d03ea00ac6c38d8927ce0afeaa882beaad747a409354b386aa4feca598368aad3057ca7b5567858a173c08853e7aabe4f9cab1c29321854f9e00f801900560094939955f226208248a6820121c607ec88681f503a64f9c281846303de557c898820121c608248a68503228213c40fd910d00d6143c28e914306aa0da437186ef071211a4a01907aaabf07d4ab1811d2abd558ea7781f52ac60bc4ab2c15d20f5558e00f801900560094939829302214fe61de8d8902c2553c228955d27f20b24a3b867f8a0614fa033c35500d6019c33f941d09e219ec3748368aaa3146c0f7467f88da01ac033941d0cea19ec33f86ef0dd21b94aa884a4aac30fe48a4555f82b20bc2aaec16105e1556e28e81eeaab311a41c8555787660e42aaac1eb2219554e23b914aaaa301ac0fa8355070a0e241b2850f082e14fc1e09144aa9f0584aa6c3c30959552e0bd8e6d2a9303c4aa1c3f9016d54d6aa18e6ca9df07d4a77913102a654d2aa3c01f00320ee4953554387b654ee07880b6aa6f06548a554ef83ea00ac6c38d8903f60804104910d21c645340f7851b284a17eca77553585e2054ca9d914d2a6a0a6c0838f5d021e07d400f80191b0e3624aa1910d03ee438c1568613027a54dc04581a520f5550e83d81f5005607ac14d8025067e550c0c9954581d6034aaa1c24b020e3d74812806700c603fc0128ef3031e537c3368679022e55060bd8e6d2a7f03c4903553b841254e6a9c9130aa6b07d40159535229a07f4a9655358536041c7ae806b00ce07d407f80251b0e3624a9d94250bf254d429f553d81a63bcaa9dc107021a17241629539869a41eaa9bc06b00ce03fc012953581060edc1e083bd228645148a0811b0cf61ba4a05953387b60f7ca98c0b71cd954be087802b284a0ab49f3552d83de4432a95c0e507be02b2a94c6192a4f0d3489855258862131aa91d14908964502a90c1450412049c174951f8d961a22a8ed3e31de5546e10b9208aa3310c426147dd8fbe1f740455517877e12b2a00c04d2801545600c801f01150aee0d78298802f005c00e808a855b0aec15685e6a9db5094a765513877e03e42105511877e11dc1c8550f809a0d54990550d843a14faa85c097013215baa84c50306fd541e12980c4aa0b082ca435503881a))) (q (q (ReplayFast.packedGroup 6 0x4af48a0411980260204012811886af004c040802501ca481c736406ba0f601ac83d80490026021404086e30d061a1c33b803700ce195c00980ff075a453410b821d21c644c4150811a857f06a40ee423f80760e9432b4013802641ea0bbc3b5011502fe049950280330e6c1d6839f229a450c6c38d89074a0eac8a0823f228d004e009810b0212007c0168d871b12055c00c9145017e5454a7b8e6d02ee0eb41d283ab073e45348a09147228608fe228847d0bcd05de81281071f8a03ac779818b012200d406d804900ce05dc8a195030cda452432a8147089e451a0bbd025020e3f140c580350092019c07f802d02c2451c0a382be82c3113c8a440bf8026041c7e280bf028a549a05fc0bf228e0ed48a183bb228200ec1e1914d010600648a2801302ae069c0338357229502fe1cd8083003245140098157020e3f14024902500ce0094015802d028e02fc8a183b1228200ec08c816108d2452c36d86490cd2069c0cb8ef3227e537c12581eb0126541c88641618076041c7e281470092019c07f81290d0e01ac32b40bf8026041c7e28147010600648a2902501fe009405f868129ea04660c4818b2a7902fe05f9141020e3f140a3839b01060124033802528224af205fc1071f8a11b40a3839b010603fc0128355017e1bbc3408161070902fe01d81071f8a051c02480670c9201ae27f914a8033004c0ab81071f8a03fc00f8019005608fc07c9547228e022c8a0814707360f041d9914d228611b41aa81a7031253d434386f309e1004e03380ff004a007c00c8f5d006e004c8a6817700d6451c1d780bf204a1b9483d81510232451407c9547011645041d99143009a543ca6d83db02f654c216ec0eb2a29046683d86e5017e4094009914d00d6451c1d781771eba00dc03380ff004a00ac08c82dd02f6020c73691492a7653f4aa183db1de6450402386570ca219ec34786d10235046605f907b02a21b94009914d00d6451c1d781771eba019c07f8025003e0064a6d8119009a011c00180090cf6450c77986630dd203ac04583b1228254aca9a83648dcb036c05f801f00321b94045815120f51b9604386e489e313c41c446e5817e036c8a5907b09fb06540d340bf802645340359147075e05dc7ae806701fe00b47e28049017e536c27e846908da452c8a186db87220ecc372914489fb0ebc27e86192a7113f608c92c1094d13c628785112a5902fe7e28049002645340359147075e05dc7ae803700ce00ac27e914308da41ec05f914109e2036c07880eb01f250043248e6d1de6451433686ef081a4fac1c5824b0a22555205fc06b228e11b4009914d075e05dc7ae8355017e438c27a83690d1e1c34a9484a689e3004c8a6806b228e0ebc0bb8067005a1c448a2954707720574898861922920fc41bf84a709e21b6c389471180264534035914702ee3d7401291bd0e224af6736954322911c46009914d00d6451c0ae91310c3201241d781771eba00dc03380e50e2146f602483af00ce00948a495431cda504434086e38d161cf227ecfc5004a13f404183b3076245148a0953322961b8c372c4ff20f51b8e03591471eba0124009914d075e05dc01b80670056195c328867b0d1e5074368c36b053613c427a81d321c51a2e0c481a689ff03940708e6d1de6065c9f144fda0f64fdc2348fc50092004c8a6806b228e0ebc0bb8f5d006e019c07f801f003213f409486870d16195c37280db011605748988619094d13f67e28f5d031240940bd818b2a390f2e73693f9016d0afe32486812ab204a2035c06b20f5031e07a94ce80d705dc009914d1eba00dc033801f0032057c11f9145075a01ac7e28049057e450c8a58357079653dc0458e6d01b603aca088ef30cd2103404780c7032244fa1e5c15f27810d5e0c48197204a3bcc0708093081a500433680c6857f452c1da815f250d01ae0af806b22860ed41ab406b8026453411f9145075a057c0bb8f5d00ce03fc00f8019009a01ac8a083bb05ba022c06d94da80d7013481283ad006e019c0358e6d02f6024407292bd2a5501ae812815f006e019c01280f100d6069ca7e81891de60384a00866d27b508fe1df950882ef3d740a4953880d710348a58ef30332034a009cf5d003e01ac009814b02ed004e035801f002605de8a3952f20f5004e035955f27ce3d7403380ff0032046433a867b0cb21ba40bb823f07b655848a083a728160dac1b2914309e2004c1db920924a614fc886850f03c241ec0a8815d237908fe7ae93e72abe01aca5b817780ce03fc06d80f529fe4512035cf5d27ce557c736806b047e451c0a582bf01fe04642e48067005a0f2c27e817729b60e8411ac391228505dea8a91470296037483d8ef302a205dc11a9142857f019c07f839b07820afca6d44fd9cda4f9c7ae806b047e451c2e885cf079654540988110879703fc0a581190cf6557c033802d01b653fca709145228213fc20f837e847f557c03380ff003e00641e18451228208fc7e2814327f6022c25680db29b60e74aa99142847f0f0caaf806701fe007c00c81550116036c11f94db073a450c1abc47f095908fe812809100320f0c00f8155011601a40a4907b2262542437180eb2a9e4514779846908fe450c1aa942280d73d746c38d8900d6050c0a581491f8a451c8989565284901ae73693e71eba03fc00f8019005a) (ReplayFast.packedGroup 6 0x99aad3c6bd054956962c093caab4705740d355a180a2013c0cd42a7854e1d92acfcb812b3b0c8c9bf559b8bc649c2accc62f2626178cab35597962e18ea9c7c437271d565618993e6ab2702040669316ab23509409f558f8af651c2ac6c58d1889562e1318211262d562699d875484af088c12b5587852e0c0aa5ec62b044a50be1e4942ea8b308440f851e3899e1c64a2c474d8c4a1d343a787710eca4f720c2c16523c652f40c253e1865e163c11393e0ab0b15b41345535879e54d2ac1c27d04c556062bd858f02c155fe2bf8504aafb1634abdc57b02c14f769ee9232aaf3163431d55778a5a1c0a3a0c4e70e8155d629693a08a2f161c28b5275862a08942bd9274a58b4b1431a5493840a524aab9c5cd09d24334161557181720264263556f899e488a3b6c2250ed955b615885e6aa8f133c21b862d2a8e4922a2fc12328bd04e60a78138a5d7184c975556b8a6a141aa96d2912a5a131a58bc58f162d50cea19875ea3e747cc8e947238a5a4c643918702962f163458b55678b2a4a02ab2c5350b6554b621e843f2a5a15ba9e5c07d008600f403b94e5279555860c08e32aabf0e3ca4045c78c0a171aa93d5270251556e0758758aab3392484f83df213555561e98404aaa7139c2c483cf0aa14e6e273939aaa9f542c05c5547a4aa550e2b285e6a4ab0a4492a553d8e22179aa9cc17302ca26e2a79c58308050d9e27a8366852b08ac9388295052e53cc2b083d907ae4a4c0298030aa6f05ec72846398af2164431c55358b221542352c05300aa14a20eec1dd0d4a1a1a0f6c08903d954ce2c18504aa63040c08b552d845a08a401855298bf20de207ec0cd01f9549e3238686aa47139c2c48550aa3b10dc2f347418b121d021b9c02f06e6406217dc4b90a9e0bea522c1711489544611481e9036d483e2c0920eaa1f184c9634c8b8a5a322a122c0a90afa09127afcf5f204e05ec737542f8afa15427b1d42f0e320c1a1fdcf63205e05ec73943ed87da0fec2b755098cd24d3aa83c60512dd540e07980baa9fb154c2b083fea9f340140bf8e44a9eb14ac0dc8506898b3da481c817b1cf50e3e02a838f00610c26184856d098953ce2f284c6a5270994949826ca9d3487c95c849aa9c70a5493850198a1a40640e75325a48e10949928770a86f1724a1b4139820e04e2a70d461027a053c16254df8ae617c427c52558bca0a4c92a84c88edb18cc94c876ca99f059c92646a98aea13940e0822306321d0435491d0a99b0edc1c854c1a3b648f49ce54bb81520c6472c54b78172025c1825335a66a490aa22c287061a5112a24c2df0c0a1872975c62f25d550ae10094e8a8530e74a8754198292506237bc3cd0ded1b5630586d4a2830ebc8a044f1831613c20b0c5ff02c14e160839384a8471634a24540f843a503a9f6c55b27d94be62fb92f8a7cf0a349f352a7828e4a9a36dc0510db5505e0a494f287970fd41e540bf81c202faa09c0e329990e1e1d48386a823051ca7a53f181ba4fc2a05c1fd282d50061009428a633180498c538d82aa4e3222dc21708b54fee0af9516a7f30844aad53cf83ee4f3a1b6c3d106d91d462c487508427084c0e853078bee4c1a381c6070e051cf60a1873c8e77181c39d53f781be09dc357d4bb0d5d4fae04a94f8a7d303b4a7152e581d25302914c3b325c906ae0d59228a44b0ec491250cd8082433236ac32b0daa48d29f3c22506560bda388c2930e210de629d8378896f05c425b53c1896e47cc92152a38a82151c9f0421984324a8a9d3c213039d4e36240813aa69f0eac0738648a58303d405d52bd8bee142a33fc3b3072d116e1de867e8893112422d85e6a54f11b4082812aa44301240a38654a3bb073c9c681d0838b07f427a81a9038946f607680d529c64bc28d6c22d04c24bc28d4d28909ad450e108851b0a7d4506104910d829a1952855c03b0dce1954791c00906c9362607780d48e2717dc0354711852200c2386c1ab21551b9607784208dc716042b746db82a24a9a368c62f269d096612c850181da1d621f0c3c907c113fe27684eb0bc2175424884fb87660e4a278d501020a55aa135c08327d1098e135856304c511f63bc864088a31314263843709b10fde1a382c4879718b41fb92912a150d5e18a8978867f1d9c39984fa846b09f423341e1869e16ca0b0c5eb28e1046679191ad081a46a2085c143244101ae2bf8506803300b4280401380323f14009953720f5004e83d9361002501a6a8f812680330064009808908d2021403484ad228d01a600c846900260224016846d0469019e047810a803341ec00c8069226100660359147028e03fc00c81290232409200cc6890d9601ac8a381470032019c89f82cf05d218642d5914c825f160c8ee406b80d644c40a2907b0026021404080ff034e062409490250d0619dc09781611eb904be00c8013010200949fa83ca82170374056406ba0f601a619f8013041e443410a90e3035208748a6808900ce00b416980690d121a7c0f094130a1e0e4c8a1406981fe04bc0c69024803341ec00980ff228a00640348143028a051c7ae9131228e083c812910d00d60cfc0c682d3025d01ae009821d229a08548718081004a1a0c3478453228213d4a99836a80330124009808100ce03fc012802d00d63d74084810b204a00641ab811902521a1c340823f2822)) (q (ReplayFast.packedGroup 6 0x14b439d53198ece1d9439c87152aee0b3498c5611a37e49ba9eac52d27a9583e2c695ab0c75583612380e30485582e5fc82ff17752f3e17f8bcea67f1c5c99f560997da0bfc5d443cd879a4c92b03c2ff173958162bb876eac070ce419a890eac0346fcabc55ff8b1a163c58055fd86262a22afdc2ff12d957e617f8a18abef4de448e49f193e24de450f524d82e2493299ac315266957d618b89beabe72be41958b0a8e87088c3a145c18c8218fc2a685c0abe3089ca9a52cfa59e43f2af7c32b178557b69378bb0abd7182c99a55e98b2a483aaf3c58129c530362ca827d0b65302e19b8b92981349149d4863f0e3e16fc8fb4be98b1a4c9254bcc0b181230345f485ff0c761dc432585eb246615ec54b55e58bee141a5f4cc0d0b1a2fa2952c1f72549004634286a3002108661dd8043009e03b410c55a587a65692af1d27b01715786012807f0241577e2ce950aabb7127c93455d58b024ebc2f1929f29c5569e8ed831b0382569c3b245f98a9e0f8a282c0a90afe17e429a85050a0e0d7c0dc91f8ab8310948e954dfa9be55d6961934aaae715dcaba55678bc655caa71c62f2acd0d9e1d4836686e7160c1b9422f845e538a907c62d241d55962bf9564ab6b1824ad8538f8c5a4e3a28bc6070a2d4e862bb93a0a63f17b498f55958a6a4beaac9c32913f556361df8420aa530ca419389fa8e9b15ec3a654bd861a2b82a22c1b103e54fbe27585930b664f06a8592f6a72b012432a5369a4ae1cd237cc6f909b54b364f48a3b251a28c2284c5350a114a7603f842098e702e41ec924887c3105c1f04aaba53218c23a3c32715d518c614692cc88e304049f7440f844e0bda1bcc35906fd0bfe94e840f06f20cac302828d0c561dd43b9877123aa56d49e08935044a0bfc2388c7309ca17b42bb874f096218c42a844718c0a0cacac68379081e1dc48ea95b5051a4f0449a8aab0ee61c5438487750e724bec29593950e8e26ac24f84710c420b443819368a72b1dc48ea8379081e56d4302832b051a4f0449a8aab25f614ac3ba8739272a183c9b4c53513951d1e3b891d506f2103cada842f0c0a0cac14693c10e8e49644cf4747851a18141958379081e1dc48ea95b5278224d4112874712322aac97d852b288a04bc0e6837d0bf61ecc3d787730e2a186c24e8463023e165413e95290a6a564c0454aab931e52f44cf440f86f20cac30295c126d20de4ac6862b0eea1dc43bb91d50c9a103c2728aab044a56544cf93dd265f4a244c74aaba5122aaa207d28906f257043b891d50eee19343ba958d0c562aac1129595288a27142fc89410b1e263c380899f27ba105c1e4857f09ce103c4e583810a6a4cbcadd4aab955647b455b55c1a53a57041e9862b051a1dccaea84e50c0a17b43a784232bbd57061bc958d2bb618ac14695d509ca1dc48ea87750dfa0de4ac6832b05fe48d4ae09595131e4f744cf55c1926a2aac0bf85752b81575621895d507a6577e26584c6abab0de4ac695d52bb7089455593c7156d57563b891d506f256343ba87010dfa0cac146862b05fe48d4aea9595288a27144c795db0a6a272c2738587285e267aaedc379131e15f42bf85f904fa1654aed55d584fa165456a8aab2baa14d456c85872b162adc05e92e2abb714142d9835f082a0f844cf55d584fa165449a8ad502ca05fc2bf85f713ce14142d9837b258210840d28e4aab8347c455b545b8afe312a9eec58d285d4f1e20b93c698e731cc9e089c4a72b25049e08b2aa6d32c7492146318b1a267a2a1c41728b50de619586050bd65704aea831706f224ac2a193951249150e2f5860507a6132c2a14379abaa570418b87870f060c4448f85eb2b1a4da419586050c624e540b99391124a243499e934327ba15cc21185fb2bb624bc1bc849d025e0df40e68463023e0ae4950808b034a0d42ab2c5932ac9576e302861b2bb6187a2a1c32b0a8557762bc85731315150e1468542abb7186426e45438a86108c26353dd8eaa1d4c32591bf27b94ce62fb92fb06fa14ac99c845cabb31074045470b828e1c2aae7c5fb08ba11841bb95ceab1b5634ae083172baa24b2aebd2fd1311563656789c106265632aeac3152b8151262f79448aba70a349e0c1710d9e4f02ae8c35f093a1172a5ec58d2b6247cca5e8774a3e747ccad853c185fe15342a793c0a97b170ca5e55cf823e022aae5c35f08c957261e784b6a6d3572c18586052b8257249b455cda44a125aae4d5cb06160cac30295c92b822adc2c692430eee193494491ed1555572e1858778ab930c2cae0830b159e5636112958d0da94da61958ab70b1a490c3b891d506164f9c9b48934ab8f184c91255c5819a1082ae1d22508c5570630285eb26691de69f3929b0ef24a729b4c32b26d24f9c0b88ac6ab6316349214b1d8b1e2c7299ac28d06564a8c31995b126692ba61878ae8ab7f184c2cb8524a16b020485a55bd8c260e342484b1d8b1a2c72addc5930a4d56e69968526ab6f14dc3098593071a148aadacac72b2a26daa22c32b2b2a51144ab55b38ad609a216bc2df05ad4cd69519334ab631d7c2a691f5246956be267862d24aa4e3e275938ea89f165ca274a4182e22902ad6c5930c2614d429155ab8ee2192c9a55433a5464cd42a686cc8edb043409f46cd8d9a0bda3a6c3150ed9150e3a685430a9250cc91955a98ac2) (ReplayFast.packedGroup 6 0x59d4194967714c6559c295858b03ee0d146c1964f27ee4fac662561bacd217342f182c309d613bc96581f30a2a2b6c16695d9868e34baab3c567268e4b2cab3966915b6145427584ef03e635a42748d6d2cee59faab3c5cd2cd2178c16182c709d613bc96581f32c46145456d855d0aaa0b3c1668cf91aa601440a78345043e16ccab38ca1258203d4aec5567acd22b6c28a8d691ad608e4b2252cbacd215742b385e309d61734965826504d2480cb3c82c327d60d1c6a896592c894b2eb348345259533b66d68ced059e59c25c2ca9d09d2301cb3484ef03aa2e145aa52cb8aba159c2f185cd2ace0b0cb1c82649ad336b41668d808b17355c6b482cd2cf2354a28ad6690bc6173428a8a8b2c720d14b4082c30b162e5c1868b4a8b1713a45e696690bc6173416192ca8a2b14542758bd109d22f345eb8bd50a5a162c9019647068e35422c5c5151b3a2b6c2ae856704ca36041268afc8a2b2f5c295961b09d22f342ae8adb0ace59e41328afd09d62f442c5852b06160d1c96887670e722f543008515049a34c2b0dd61b2c8d2b6e2748adb179a2f5c2758bd117aa14b4b0d96892c8f13a45e696690bc61734b2352cba5962d2ab0dc4e92c362f32b23c2c31516591c5a540fb8aca155407d8403002e4bdab47c4eb09de08340f7568d81264fdab45c5e3275d2b6e56d9689868e34f2b43ccf1031632f2a9cc2df18212916a9c8a4512355a1659a81c114c559e627584ef042207ba56dcdaf2cf22b6ca5e5683ad060c741878c12ad07274c1888980a97b178c95f931314c6247418c8aeaa57f4afc60994bd171559e656d8d5b9ab659e4531831f167959e62e696690bc60b0cb1c84eb240658726adc5e31ab626049898942ac3b15742b382649ab7274c18a8936970b07046ab4adb89d613bc12581f32cf258742758a9709d613a4644856709de4d1c5c28adb03aa356ab40c5670bc60d14183561dac3a13ac277824b03e659e60ed8d70ac3b0a3427584e919123244b3c961d081d59e62759678acff2cdc59a967d8a5a2ceab3dc52d182159e618a8adaacef0c9cb3aca9703b62c3ab39d665126d59c6a478d0eacdf59bc6ed566dacda350aa54c4e909da52a2b37cded0a2235dab36cd2f0a22354219fc5730be20cfc9a5548b89d613bca45490189d613b41c948739b9a13d46af483190e624040ed8830a96b52d46a847478e8e2d52b35cbd716960c445cb56698ace178c1a0834d060e34e4b33d66515c224dc18b8a9caccb5994609831f1301599618a831313a5598e1e1966184362b32b22c4e909d6591456b52bfa57e0c6c18a8b54acb713a4275821d2cb5597ea3a837eacbb329c6d883df1b69596e1de853eacb3327469882391a55595e6958d35053a34e2801d00319b159561e18accaca7020c0408accaca336546b182391965593e6c18d5704723292b26c201040a35521f9c3f306fd592e27584ed08fe0e52b24cd5309ea35cab23c31b2595591656f852d15b5590e24e8462a96b52d4695564185425062b1fc28706220a92b1ec21124c9585e27584ed2c2d58ee08392e6ac7313a42778212ac6f358c27a8dd2ac6b17842e6963387761182880c29f054244025c1cb89170614b45c2562593a2271c29689ccac234a549278516a8af419484282391ca11ebe3d783191091508e18d831f0f1946c6118873f81aa066a37fc73f0dfe1d4207ec1a501f946ae212934c912346c4792840d235521de43b887c9113495c32591f70b724bf2443c07500e212b2441c3c9284521de44488770bd6223243bc889110e220c24e888d24d221dc97d852b112217fca2b951a910f223444488870ebe46fc448951b8b1a50f2443d34b110d1d0e2bd8742a7e70104a8d4019876a00649f955f580a2015424d54e98bb253a20bbc05502ed4f2e2b6855b279557beaf78337066a27daaf7caf90672285aaa1c431099154d631494470b8654d2a9ed225092509562c58254a5e70c54112832f0b1e18f2935c57b063e18ca931c5f325e548d69be80d0990749ac9278702937f26fc6414c438c12490a306c60d1885475e2fd862d0aca0f64a9e4c858c5a550c2644bff89ca15cc93192d0965f1d7c31b4acd89d613a429f49bf937e15ec56649bf965e2ffcafa89be978758443af49bf990a2cbc5ff95ef190a2cbc5ff89bf0a9a2f0c91a929b0ed618da4dfcc85137e1d7c8df9625248518f631e96330b76475ab19d2430b6a18f24dfc9bf165e50c45ff53e7862a4f9aa28c60b28a158c618a857b044a1b4c3b481710c6616ec17e4b7d8b7618ca356c6ab0ece18da12ac3270c62076c3568254965f2df49bf8b2eac5f0874178562d8bf61c340f5820f058558ae10b81d0a47304740884b7d86462cbe5be8c83159a476c3af91bf165e48e4642562984723ecaac7c3d12bcd356e0e08d5aa4731cac5e14c438b1248e2597cc4316fa4de45978bc3066a3212621cc85188616345e1860b190617cc566831b2b1d589e2bc9322ac4b182c5e1551d8c5a5472b10d6210c65588e2fd8041007e0b1ab10d29905f9587e0ff82710d661a6c32a800703854e660b99399096b171425a561da5324b42b0dc1b929bd46de30191b6ac33164ca405617876e0e4ab02c4e52c0958560d68232aaeb15ccaba84f6ac270c8c18355778ada0ffa5d9cbf305fe2eca5d0c2ff17412f3e5e78a968e77)))) (q (q (q (ReplayFast.packedGroup 6 0x17542f08c3b02e2059c24b8195143d30ee6f7865b02e2059c5f28a1f08da0654683465b9bf613ac277865b187532ae08b80f11bee2e161fc80ba95b70fcc56d8d1f068e36d40be8ce508ae379a59ac3f307f2379a56dc4eb244a1034480cd1d1202115c6ef490199c605f41a38db287e713a427683b907e521a66f4840d1bc120762f895748e0b52a46a4469382be069a348c3b1120119be07881a68cc7178427484ed0b9a0ef4b2f465b8a2207bc6bd44a58baa17840288055092d106e027938a822f045c6a043f784a24fda0bcc65b02f1045e1fb811719c21574274855509d6055c20d84af1baa13ac2768189032e065426783991996346c6e08d011b9a024c08283471b620bd40bc86910d261a143379411017e37449fd8dce8837069c93c936101ee03e429f85b287ef375408b8ce10aca159c2f185551ba60fdc2668d4102ae0d1c1a693651b6237041838da109fa346c68082f5059e256a1fbcdd310d2198c1fb8dd5022e33842ae85650ace178c2aa844f099a374456d8dcf0756106c24f84a31a8216b40ab834726ca069c0ca8d8d069a36c418381971a3637041348d0101ce368417a8ccb02d60944167881d00920814982441b822e33846e9844f1ba237542668adb1b9e0eac2b2855508060f6c43483f709d213ac2528da12a1a01d41db8dcd1a3605c40b38b351996038405f870508352cd608b8ce1007e02545c28707820e492a252c11719c2374c2278dd11baa133456d8dcf07560f6c434814d0b5a3634073841b0e0e1c3c252846909a121a66e9811719c2113c6ec86631baa045c670855d0aaa374430c8da1099a2b6c1a585b28cc7375408b8ce10aca15546e9844f099a374456d8dcf07562cd46a085ad02ae0d349b28d8d1b42370427e814d1a02198c167886895b700fc27584ed083a0fd4268839315b652bc603c0512c752cd62ae8555082a2cd42d94b859b9a12742ea85e10ace178c680849708da49c45f74adb8baa178426b84d10f1f066424b46639b9e375427584ed040a039c3c78ccb15b6198c02680491b9a2e146804adb822e338401f8035299632aca558095023a492a3c7cdcf01ce081427484ef008e198cb1594ca8cc7045c6708653244e1b2c1759679053635cca4794d087ef350408b8ce11ba613346ea85650aaa055c9b281a709fa065c6658dc11a0215742b3834f069a36341348da104a20b3c579412b87ea4b0208bcd41022e32ac07881130bc2173409581a7072b057c231412b822e32ac01e8b35022615742f085670bc613ac27784ed0256014c0f98269012a064c9e8412b966a36346038da11b820e5408985e30b9a35ccb0e824d059a0fdc57141178256045c6a0818119d904ae6038da1040a08046c696391ab9045e3318c071b4205243c78d0102020e5408b8adb02550e566038da109d213bc14d8cfe825704040248dcf180e36840a4803709d613b433a867b0d02195c1cd94c9073e37341ca846902560b44b3c8d728f1f1e3c33d8c071b42052427484ef1b3e357468d8103022e0a6c0ea4d9f8f1e19ec6038da1282e346a3c7c66315b61e3a575c20d04b649923c7c0370cc6373c5758c071b42052432b804b1ae6301c6d084e91b3e0b2c6ae82a10f1d367e08985e309d6173490182c695d70e6c1d5839f15d63742331cd1b0206301c6d081490cc60a6c08b867d0d96044c2f185cd058e13ac9018d73049237026adc15508f612b2331cd41069e367c6ae8d1b0206301c6d081491ab6045c33d86631b1a4b2c65582391add4b2e96083f51ba5367e68d8103180e36840a48d5b022e19f436584e92c720b2c6c68d7324220b346e04d6f8122038c0554d5b980e368427484ef19ff0a840ea8d5c99db0d1c6d84adb9b9e039c07080e51b1a332c56d8caa980f0d346a04b8589160e6259ac34f1a812baeb258dcc95b7025497b483184da5a3c134458bad0e344228acaeb180e14542c58b352cf25a2c418458b95d6092c2c5830b29791456603858b0a2a2b6c2b385e3059a49c45c24c0795d6162c28a8adb2cd215742b382f3257e301c0ec82cd04ca0d146cf4c079ab6162c179966915b6145495f8b352d1e1574575856704d20c941a88d9f03260b3c67f4b3595d615742b38c0704c92bae277858b09d2075428a8adb09d607cc5758d53166a0bcc19396850e8d2bae277858b09d2075428a8adb2cd20b346ab8aeb09d6145456d85670bc649c4b3b4b3589d613bc0f9858b09d2075428a8adb0ace178c6a992710e8e2cd40e08a9c980f0d146b74b35980e0c9c59a483195b6162c41885152cd213a42758b55152e301cb3d8cec9ab713a456d85151afa4b2c2c5966926b2282451495291062356a9accadb0b1635f428a832916aa54e45c252cb980e0ca45284d7d8ace566a575d68515d535a62ae85672cf24d626adc9e90382355c16f8a56966f15742b3804f00a609b2418c55d0ace13ac90193df04c9162e27584ef259607cc28a8adb10620b34aec92cb09d613bc0f9856715b64d1c28a8831059a0b3c67c858b2c722cdc6ad8d6e966f35ac28a8adb064e0ccc1288a29198206646be4831a59613a4275856715b64d1c28a84ef03e659a46b69677166a2cdc418967d1ad120c6277858b09d258aa2c5c4eb259613bc0f996692c3635b441885e32c4617341638adb0a2a0b4c67e8107249602341618567268e) (ReplayFast.packedGroup 6 0x1bc07892ec8d3f159c2f184eb244a21a493883f30bc217540ca8497017a010c2ed85cd0ce24bb403a80730f521e6c59b87a10f161e541c183271b8519c61f9866310c1116e6f6840d1bc90fce2aa83bb02be010c2ae85670bc613ac2e692710a2a074c9508347069a16cc162845b19b60e8e4aa894505fe251a0e9c79b0f5a0bfc3ca4067822e019c2f094a90b9a11841d183f30ce217842e684610a2a0d341a38b3700e6159c2f184e909de17341838877058a074c66d88150fd2212c42186918aee0c5496946718bc2173405e80430baa178c2ed92ec8a5f023c9fb43a3877203e41f994a900a202f402192e7280604d443f4067822e0fcc05e8043180e045c22984e909da0ee41bf83db07e652a427592250baa15942f08497074619840338b85196d0e8e08b845309d648941dc83f3008614bc6f08cb7074637c2297c45309d648942f085d5092e52a42b28b848747037401a815701f2011c05e855d0ace0e8429792210caa33f4a4e921319ea33e40d483a30b5e08741338cfb011608e412787e4874733e43518d0f2816093c12983a28a5f055c07c84e909de07d404580530b560744964438b89d6489402185d50bc213a42768d43081a35146a683b929520fcc1bf8c9d07b600d406e80670cc219e4387838b08a6351c1d0867119e2125c2369221028e269c0fa84a70a5e2b346a84671817a301a1c5c5e10b9a3364230810b1ab633c2064c65b01920e2a32ec3f91a910e2e08b84eb244a13a408b838b077a13ac29f80bd0aba159c10d82111b1e35d4133824f12790e2e3488de509d213ac4cd89990a5a26720dfc4eb244a376a064c65b022e06fc1c5865d01920e042ae80bd0ace13ac6e286692d1e59bc6bb826d04a62c62334c55d0aaa16ca1d1c3491b15032606484e909da0ee41bf83db27e2062459a40c987e632ec1a78ca301be0ee41f980431936032464c818b2a0219b433c86850cd1032664d8093040e037c1d180f9008e02f402886db02a24b9c07f8107192e536c0a48ca5242608546508c9f049e06a4064940b0d3e19c2335c18f1951197632e80dd01be19ac1f985af194519ae27484ed077a0dfc05e866a8cbb13a427683bd06fe0f6c05e865d03124fc42d5866b995e0fe4480879f29ee086c10886df1b22093c6bb46698216041464b941111b5197605e865d0cd219ac04786df166b52a407c887e8cd702f4334865d09d213b41de837f07b6032433592af015a16ac36f48db88a632c243fc901034d1b7e27484ed077a0dfc2ae8567195e0fe43cf8901127a21fca7b4669877a598232ec3bd049658f432e8d77049e59846c8465d8b5e1974125963d1ad609446b8465d849e094c2d78d8a8cab0e84886438b89d213b46a283b929520fcc1bf8c9d07b600d404780dd015a4fc4330865d031219a4064824b071658f4697824f0b5e34c21c5c6790dbe011c6a883a311b6351c2298cd9021633c41c58d350292082432a438ba91635441d183812cda0e2c234946091b70e8c02385e10b9a12748a084611a6a5274695820324424e1467841bf8cb610540df838109d2266446d852b103a267a46dc4eb133615742aa966d2d1e16ca0dfc38101c2045c0df88db1bee2cd46fb85650bc22e1626384d0966b17542f08469166a06240ca849708a6339a59ac9010cdd236e22584570cc6105443041bf8cb6159405e8415022e1e7c021855525ce2cd40df840511b506fe08b80bd0f3e010c9738b350baa17842e685e30bb64bb449380ff01c2011c22581bf196237c40a884e909de065427e936101ee07446c982391ac106fe08b815109d213b40df819509fa020c8d4837e837f249c274899909de33a4a7f81f5037e07446b24b35870217542f08453020e125c4c984571bde11b46834adb862a18ca46dc5e109d213b42e6963306fd21fe10882668cb7045c32d887f1a9213a427683f906fe020c05d487f993a400c345c4571a91196e08b865b0d16115c43f8347118f231c0be817b194d231e64b817f19bd21fe64d81170d16115c66b8181068e345a345c0bd008613ac912868b00ea0ef41dd963525ce03fc0838089069e52b4a5f88c71a4521862ae855503c11a2e48085e10aca131c05e80430ace178c274855509da0dfc20280f90d16114c69181a70a2a21fc045927110ee05c443082ff11b521fe2ea85e10bc6176c2e6807325ce4bb409a93fa8d1715542b284e909da0dfc20280f9120213ac91285e1008e02f402185cd08c221fc03981f525ce03fc08388c71a42326c68e8cef074200d406e81470c921a043459410918f011c6ef8cb31bde341c01a80dd0742062c0a39303282121fe2f085550aca13a4276837f080a03e448084eb244a131c02186db19c2022ca578d231bbe37bc683846d1876231c0b8887e9203010c2f084e909da021c042807100fe057c665837e8cb7045c2759225022e2404655811701e22e1456d80f109d213b432d84530776057c1bf84fd034e2cd40c480e1095a11a4673cd2319ce341c9ed91e90e79332eae78ce08cb74efc59a80f11a4637bc665865b0cc633960ab81a68cb74efc59a8d231bde332c078865b26c233862f085cd06ee11840ab95150241196e56d93bf166a348c6f78ccb01e24d7c32d4ccb8312065405f8d070cda041434294109877159c2f196128cb7348c2f08565098e159c2f196130cb6)) (q (ReplayFast.packedGroup 6 0x15fc8668fb5015638c47fb83b30b5216841bc8fcf20023fbc11c84f50ff902ae055804725ca3ae20e1c4c9099902ae0258fc10822480c7da80471d72096c7e7824b03da001c001805700b601342c093b71c6208e4401827310161fcc35986b10d364abc0e180ab2c4e1d9c39c8517102110460258fc1008e3ae412d8fcf03da3fdc28e90010b0215fc86693b71f6a38c411c87fd09ea0d6e7f7826187620de20f6c0471d72012c7e08ff71a1a342c0f680ed01de0d6c12f82610ade53c42d9435b808e3ae40f680ef01da02040258fc11fee07c428f851d0b6507b60238eb900963f047fb8d0d06b6035401480270136027490a81ed07250d6e0238eb900963f047fb8045009a3434685825f04b609848d68feb0ade0f1ca78835b0b6610541d99229072214840f4841b11821dfc20893d70e02127439484db11d1106e7fb841b10b61df4195838f072a21ea20dc047009a10442c687010eea18eca8d860b10cd0e5614b93ae8717026c2b7438781de0ecca73839286930eb49874343888611542f34129abf6273a060c97312fa26042c685ff0c761dc42fb864b12f64d2c4bf406185423de200ac01519e2018468280e7069e33ea030c01519e2018406083f5277d0306683801580c2030496083f527d60054094417585a25482094cd9501be333a060c0c1002b0d3c00a40c181820054030803d02ea0e2c9f140c1802a018406080db00c6055c2f184e909de1734094812102ea084c1a182c28183005403080c102520d240bacccd198603846c840c180c2036c031c025240d005603081751a22041403083951a22018427484ef025232f406f80931a62084c2d78d2b2d1e13ec0338d4306aa354402b8063007634bcb3681a9002a191437086a1070e03040ef4395804a031c6a441759a8a03849f58cbc825300f427784ed08350186030812902ea038c06e8cc31a62036c1628157034e065c6cc42c580ce0d7ca61417582ea0b12032c5d50bc2019424b42c5858a0182094c06102520b160728d4501c60d3c6c8412980c2038c06e80db077e04a40ba8cc309f6057c2ea85e128061a7c24d4175869e04a603080e30b6234c2032c3b3295d01860308cad193a13ec16240618252327465b8061192a065c032806706be17842e6839480cb327406d81a680c304a464c8065193a037c6518c9700c20d0c64d8ca7118e19ac238829b05464f7c64f406581c232bc06f8ca30b5e32ec64e8c970202019c1aa806100ca11bc1a18c9b118e19ac049810b280a19d433d868d0dd205d41b484f30ded04a664c8129193a036c34582c5995e039c1a78ca2825304a465780e719460d3c64e412980ce0d5464c806100ca1c1464a80df194616bc65d8c9b020a19ac09486870de60e2428882c48e0b327406d8cb70dbf055c34fc197034d1a2e27d8cad00ce0d7c2b2846d19620efc338c44f29c9198e033835f10e61444b2444fb89d613b427d438586aa0e120eec1dd024d197627584ef03ea07bca5f42c5ad1e328208bd271064903fe08194da81a3014438340c983ee35aa04acdf519ba3792033c11701fe025403380c901a106fe04481d081a303ac02780430bc613ac27784ed0b9a24041a3865d08a60eec1a7808b10fe0d340df82c50062034406781f3043d197648080eb034e0d1c2ea85650bc213ac2638193032e12543ae9497069a178c2b383070cba26a462b8bf102e2348a32ed4b91bf50fce6908d290c32345210cc96105fe25d2064c0ff012a032408b40d189d213bc0ea4067812a03fc0338117199e0326a548860812b045c0338095077a5984661965b198a13a4295855d0ace3324134963d198209341668afb103a2bda04ac117077a598427484ed06fe03fc021855d0aca159c2aa804f01d616ac1f980c90896057c202928b07160254108826501a1032608b80ff0b560fcc1de966109d214ac2ea85e109de198cb15865d26c2064c0cb84950192086232ec117077a2b3210cd497196e08646cc82391ac90fce1de84e909da0dfc2b2855508ae4fac20242199576207455f40ff80ce045c65e8219077a5984b2d8705022e019c65e868b04320ef45668d351a6208146a280e719b2052401b84ed09d20ef41bf804f008615942aa84ef0422085c6978d2b2932012c1f98d470896101404a803101fe046c33d867d0cae50ac90c82d12c9633c21f9c04b1a62039c66c8037093a0eac33183f325490866382868b1aa235141d68cd90cba327407286690ce205240a58d350432351a338c6711a562bac697804b1aa2080c01c86510cee4fd4688465d8cba4eda338c7052c7219a232dc21d2439134e15e94aa87e713a4277962b2cb10e2e27784ed009e025401881bf8bc2178c0c98110819303ac2ea85e109d61d7424a819302a2069a033c1170cb603241c584eb022e48942ea85650bc213a42aa84ed00ce21a40df845302ae115c1f9837f080a03c427e84c7092e13421f9c3bd10c106fe275922510d217842e683f308c2175427484ed0ce249e49b0837f28ea132c2698497068e054427e80db01ee13bc27481d109d648940f781bf081a347c6bb8d911b6a32bc04981f90476093ca2941bf808e32b46ee8ce31aea357c0df8db3006a0eac0a582a3047a4a92338c4eb244a21a405e80430baa17842f185db0b9a065436f86710d3e01c497646df8baa17842f185db0b9a) (ReplayFast.packedGroup 6 0x9b6019803f054a01e4020807b05e209b4877403f8066090401f80410616240c1ee88490bf647ac20943dd80660a6c3d74363850e4f82152c1150482088c2c780330dee21b436a888a848300cc404411584e600cc4154061853a0182019c66b0aea0a9413983dd10261f8441491db03821d9c39991cf27420d8c13987e11026476c3b386ab0dfa0c6c3bd8579007e00f401980410f1202a48e88e190482153c08a820707c6209c20c930e87bb15d41ee87fb0fce1194968875f237e49bc3f543dd8aea0f7438291db0ebe46fc937886487bb01e403b807b00fa508c111858f054a189c03c807700f601f49688bff0ece1ccc31e80a907ba473c3c6463da5a21d7c8df926f0ece1aac15282230af2091c0e088328aeb09cc33586f70aea19d43f04575854a19ac37b85790b1e15d43fd888504460c5431e45758dee15d42f892750de60c7c3cb46f38be249d4968875f237e49bc42842a5854a1fc43fa866b0e0e0d9c379470789965692379d25d0fed15d637987ea854b15d4152463d865e18f22bac66b04e61bdc2ba86759052207c40b85f10dd115d6335857b0b1e088c2ba92890cea4b54348c3150c7919d643c925d110115d644c869110e90a962ba82730082010c38386750e6e476c14282df06361d943af86bd0e2a46fc152944924de070429592bd105119d633a889e8aeb1cdc8ed875f237e15d444f951b112515d68ed875f237e15d433a47378af609cc03c807700f601f440988450b1e508c0b047078bd617cc42247058cd62102284c57f0a111bde01f80410bf60c8c8f545098082010c28446f38bf600fc020880705fe1bcc8f587ec8de70c8c3f645a1850a16822e0d1f5237e0cc42e046e98c164cd2350c0410086160c28645a3a3b64b0c8e74575aa362162232c31d0f05104e44582ff10d909ce20982730aea11942d1885505fe21d49bc883511420a1416f85ed2b4e1fc22fcc46308621332211c2df050a0a92139c4650aea108c350841300ee01f421082730aea1a842fc85a30bf61ba49b5875f237e546c42c937905fe21e2374c03f0086237445d84312c861a32139c5a300f2010403d86e904e6202445d81c1082e0bc413690f284e7168c9b587670eca1d7c39986bd237e546c3fa831b239e2164139828529351ba641c88490cf7546c91e936a88471a842fc85a30aea17fc232867b2a361fd445d842329be17ec0e088388dc30704a6f467b8bda1dccad58715236e1b843fb88c5085e19ea370d5ab086219ec40446a188ca15d445785a311c217fcb0745f98bf2168c457925f11c117e62ba85a30bf222ec34fd3c72a351a7632691ec8d1b47348ef951a8cf71dd43b987330e2a17b401f80432742186c24e84630bf621222fcc5a324be1fd42d18575269a171492f85f910f20bfc42c45f98aea4dac3b286bd0ece1ccc23285a304564ebc18285d1051e0c2c211883904e6526c8e74575882626fc44f8575082e22da2bac5a3082611944df88071206227c33d88d908624d2c3b4864d0ece1aac37e85750e6e17ec42281c106361eac8e880a90bf119ee92f88b688cb11942d4c66b11dd11963358464884717fc01f80430bd64dac3b2875f0e2a1c5c30d91b7093a118c2118431085e47dc462446588262264479936b0ebe46fc2d1951b1165104e2d18077007a0104021807d025e09f42ca85810cea119429585b3082623cc33d88d509960f4ca7244138a561604020812f0b4614b420983670b5222d4400858d24ba058446b830b062a0f4cacc8a968b530104097852b0a5a104c1b3858104fa16542d984150b4613ac2d4868d05fe217c92e88588d1b168c34688ad0fee22042c6937902c20c6c41e468d8b461a3492e88ae8d1b17b42d185ff267a49749a184db0b8a1fd443c86192b4e4de441c44138b0209f42ca85b3082a168c45d88fb0b1a546c27587750b5221b438088dd05fe0f3c445841304564dea345c58d28e119ee2d188b306ce497233ac903008204bc477857300ee00f4021807d116e497446c84cb07a653942004465808204bc33a83670cf622bc3fc858d0d1611942fd883f06360582345c4cb24ba234a33dc041025e010c33a83670bd617fc01f868b0c36127422f867b0996235492e88b28d1717acac4467b808204bc1b385eb007e010c91994df0eca1d7c38a91bf236e546c45487f5085e070423185fb107119d62ff803f008623844798809117617b4a8d87750ee61ccc38a93a10c3646dc424849d119e17ec97045a3920e19ac47b85ed101e165428a85a3114a16a445f88df121219d43da884d27121d7c38b95c926f2223a232c079007e010c03e845f286a119233ac9070cd623dc2f6880f10e20a1416f95a68cd7010402186458bee16be2bf850c8b53132c9e5920e8b472424407890711ce4dac3b386fd117e4a343da45a189ca4aca28fc1c12975145e11d90ea89e73d1c727817b202111c694b854f273111be0c58faa88ab41741519088883717942314411a0164ecc7d043799e9254dc80943678ae615ec3fd435b8bd651a2139c859116e0b7c41c426d90da212416f890283db02a472b41c580a6013c2b6856104d902be0718239038a1a7434d86dd0cc20d9c00780ae815707b42c081ed1fee15fc1ad82731ff6012c7e081ed0afe43347da80ab1c620f7c3f9889b047213d47e785a3200109ce0258fc103da))) (q (q (ReplayFast.packedGroup 6 0x15f435586fd015247e241ac375023a00c2419c3d106b920bea598120905700bc414c7e106b9209e34a81868ea3072ca1d46f58ea2493c97a46b98dea1ae23c6c3350f19207e0c68145059e1e2ca8f9210902f07e4168829f283103460f881f3011200bc1c9401b8036034240ac01b23ad05de00d81769027006caea480f8036573a405c01b2abd202600d95ae900f006ca1f480380363d8a400c01b23c51ff600d92ea8ff7006caa347f9803654b214ac01b05290e3e00d838e8fef006c92a46db80361b6a388c01b0e211fd600d946c8e33006c38c47f380364ba23f8c01b25d91fb600d929e8fd7006c8dc47e980364a823f3c01b23751f9600d92508fc3006c93947df8036492a3abc01b0ead1f4600d92128f9b006c9044031803600c2045c01b01151e360ed878c8f8308ec11b8e048f6b2a3c55b8317124d1ebeaf98335065e2e4a3d5c5e12b96019a2e3d4490b8e1d4a3cbc5730bda4d2c98c926c8f1b183492795b48baf17842eb85dd0b9e56423c5c145024d14260af85088cab013432a47438c4a1d0a3c4c5e529d11e0e31495f08eff17ccad3477d8be658fa27ec57b15b509ee0a884fc81fb09ec07e4385873a0e1215fc2112aa107de0fb82be8ef713b4ac7475d8bf64d6a368c5fb0da10b0e2fd82c2859317ec16440ab809202aa39bc5fb263d061618981848e0b17eca7046e38c4e4f722e3c5ef0b8d198601d94288437006c1e1821b255900ce15e9504801f0f7c8558661015a000c00780328da70c7c18d89588ceb0c5c962466b8c964754143942d0a8e0bda321cbc325f9106682983df1c7d046630986a48187030c20c8119114d106606188c30fbe1c1447540c381861b8c33a802300ea190c20c81190f9a0dfc33584d90da6127434687d88833190c038806f009e069c20c8edc8e0b105c02787368c87030c011807502320dfc44a807100de069ca638e5121960f7c85e41198e0a19d2061c6750186046432187d1107617cc3ae87710c964bf437988948ebb4e7c42e46438c86046406186750cd6136421b875d23ce20da3aec0550e0e56b444e92950ee2192c9bb879c8e0f10dc8f346438dc60464061804f082e3c7c20c87c10be64bf43af91bf2a361f6208cc1190c861f243e382ff0fb1190e06186430dc604640278707082e1cde20c8f1e8e0f21f43a4879e8c8719d432187cd0e0b0f4c228441980aa013c0288705081a10647fa470580aa013c0288ff90833064420c464380e201bc0278051034e4b5a08cc07100de015402787050c8622540d38119218a103476e4643851e030c274867500a215e432187d10e0e13644558fff024a2172383c5fb2a3a21742fe8337272217ac45c411980e201bc08c46438dc601c403784170233069c86540c389d21b8c33a804f023217ec45e87db0dee0a3c38288a3082e0f249bc882d0672030c790864309b217f4a8e47058cea01bc00e8583240e555237bc88d10de0bfc4824119920a22f43ed86e32a361dcc38a86c10bfe19d4038805500a201cc4258119086e1bdc24b861310de0bc447e833705be512414282d50a22459a37bc5ef093a187c16f886e823301c402a804f00ea136446884ad093e0462379c3d324fd1b8e33a88b1251226fc2ff95790ee2192c4df889726d6238a369c43700aa014499b86a18b92125a33ac4d70cd6013c02887d11e4a3ffc0c891988cd7015402788908c7b0ef41be853e858f17ec16345f582a604dc09e848d284916a694484d08aeb08ec0bf8d6e8a9f48b406b80d30842026c2ca86e28a1349e425644b987be504a232c62f051e51da20cd18f1e2e10348c94413874a0eb48d043dd85d20d9ea8f812c85530944127912a84873be4776824d1e2d03fe1868225050e07042fa85770ece1d943af87330d561af48fa91cf04865834123963f05520bf41d4820502f6052407f42738036177c94f928084db0a1416f811484bb0e9c1b24255828e05148b441ed949a28541958a2281971b4c94d871f0ed612e42a2863680fb08ac132407b9da641b4127907880f3006c028920c8087038420680ca80830b3ca6e403380760f7c1d29320803700cc438804100f2010c18a801a8087006c020836700f1006e020801b00f24b443af91f50c6209b2020c07b0066223a00dc07b03da010c00d8885008201f20f6c25500f2006c020804303da09cca0687fb062a2194318929b0ed623bc12e807884e7095403c801b0bf609cc3fd86a10fd61fc440382a506cf0c5c3c142a58c624a648e2427383da01e418a825504e618c494d876b0c6617ac2d442738afe219212ac01b04e60104021807d105107b603c801b0082010c2b8940d06cd01f62bf940c80f71bdc00d40798066242203bc56d080500f677f824f222d006e12a801b061601e403d82f10cd600cc139807900ee00f4020807b00fa20bc4838871101e1ed447c82a505be07040f688a4854b00cc4078223121215ec94488df0066242445f91db2a6a1d9a136c03304e620ba00dc033120e00cc12a880f0066242418d8273105e01e403b801b008201ec03e81eb10e20bc416f90ef222a07040ed88f90a1223fa12ac033109909061138254822b17d49cb406180c2457c1518f6a807f0a8c1508e76806700cc120803f054a21241ee803304da04541a3922f066a21b2136c033007e0a94424824104da0f760e0866b11e5) (ReplayFast.packedGroup 6 0x12c0238ece91ef23dc89d81ff21ed23de100820521d123ce3d888f3040e07e488e48f38f62442c0fe913c8f6307ec104820522251e6614f82a321e11e163c28799062a1ec22ebc4850bad04a6094897e91cf05dc1e193328d6f096c33ec20d03d50c860be953105ea19f435b832091c3050c167804111bb547c17248bf852e1e2245bc613092d225e0be817f1c2d1e6e8ff8f408e1310440c7818d1d4d002e127800a88df40542378ede8dc73b9477b82391c21003e1d2800e8aa30a3c4bf828f055a256c4c0860b0aa118ce1b880308aa3248c2bd939312f9142e2bd82230c4a0f3c2c8850b0aa21c743b391d30b724e22285c5c30b6e51aa239c13302c50ab614782ad12fa0ab41478981124625fc23988970af613de92e897288e70ab414788dd12b626044bf897908e625d43cd84cf0fed11ce2f5849f0c160d669a184dc855b237414882930bca1744371832706561ee44a189c3055a0c2c15982b1126e274c2bd88b713a218142f586330ece1d9439986c10e121c5445f80cf006211cc295861b236e239c24e89ad08c60d6490f44738f720a44149803113a218142f285d90ba2142c27b8463093a187c30d82cf2c4a4ccc1c0838f08e626b227bc9c706be0d6447084f68a170dd428548bf93a218142e8819f11ce14ac45f806b2c4922fe295819b024618142ec82830b2e149499981d9070222fc16c89ad0c3211ca473c9d30bd6270c2f285d10c3646dc24e89ad08c2118c267835f099a13dc09789c6855b0ab445bc6e3065624dc371832b13a2274c2f589c3064e250c46e81a5051e178c2ef96650af602d431987690c9a239c45b48ef86be0f844d048b7851e22dc4e184df082e2682473c5950f720a4414985e30bbe1f942c0856f045a00c41b8935708050ab6371832b064e250c3dc8291052617942f185df0ba2274430282ad0fca274c49b85eb0af60c5431987650e2a09f42ca858106a215bc16d82af045a187c018849d06e2118a156c6e306560ab44e948e38276066a156c28f116e1b8c19589d10c0a0c9c4a185e50bc617642ef85d10bd64dac3b2871504fa0d4416d82af055a187c30e849d0a56118c035826111c34cccb1246e392da25bc470895d12be24842c68579062a08943ad86370b7a1b8c3b348e192de25b43ca88dd05220a4c14787e512420c542bd86370ebe46fc47088df112d2386924896125ea257a379c4cb0de5237e92e895e91bb237446f833106530ca44b748df92360cac48748dd851e24444ad83371301236e18a82250af62df417b42738bc609ca348c2250d21218e8fa91bf051a0caca2846e9a3b617cc46c88e90dd2218a46cc7670e6603fc9d048d78c6a17ac4df48d58bf655b2469c57b25e5233e11283150da9231e9c1926e918b10bc2548462918706b40e748c18296053479f465b80aa0edc32d48bf833e22ee245819a91731c34108866690e718444b74299804e0a62438c87110e506ce0d981ee916f25744c8832b12e122d6193896e91672a0c0928ab89163052479348af948a28a2456c4d1232922a60158120914f182c3038609175d21ce4398a9c914b05ec7a141638346058a451c8a1122a290451148a1914225e40b38bf6914305940b989ae913f140ca26489d9d2241540bd8f829137585c24b4299804a0a6244cc0530422022a0d7c1af03a922560c08f4a907b3e048bb8e8d030220f228bd47f0a2e08dc11e8e748a2f145c730483d9f0245dc883883d1129220619a891c83db07b41988880912f26e44bb832b12c52256151891e912708f4448c4f50ffd223e11c8e808f831f0477082391c19222e5d1832b188d22165e0832b190122065e38329180521fe43f8ae3067227f243fc335066e27aa439ca5d066a29e2438c87110e521f601d8039006a397243dc87b18062f1c1938b3290f721ec5838335172121ee197832b15e921e61968b970672282a43bcb0f13de0cdc57648758656564a196c32f064e0cb450d42d58c160b52439ca8b064e298a438c32f0656296a436c60f126121a62a285b90965219e2f983112bd50d8e187836290c343f48aa82a11ed91ffe56a8ac90ffe2b144308ad28fff2b5c542860b15a617ac3ff89e3066e4e442bc92891549219614881d090c32a1456b82ff152a182cace8a71125e0c74327957915651ffe5428ad705fe2a5430587ff1002567455d8a711566127c2f782df26e6546a40ac0d901ae009c04081ea8ec30f5c40a46ed89be1d8431b45138bce11741af806688d7180c91d87152736144c235861a8bdb074416144f98bda1bb438a84f90c3a06e416d82c290bf0a6c16f906d1c8e060479f908b291e0b4c7ce485da6fa00c242ccf770542440a42ac2df0c0a187a428c60f1239213686687472405212610b821d058d211699f875e8e8f14d4abf4271846e09c2336c74706560cd4572427181be07fc1288271240a1aba335c1032c81199e161829103d5190602492a707424c0a1f7c3110cd50d262ac856107de542ca9d41dd92f60c544e240c5aa560f7c33340118e5618fc320871f275500361038348801707e4008866d018a002c00681dc90870b3c096472ba7521caa420c3b30dc920fe23b84d08e571ddc32087770b1a1cac5d4483d9d1a08f488342f98b8a0be241dc14d29d519d60b886748a37146c90146ad8af20c7c35691d0907306940d1808a906f)) (q (ReplayFast.packedGroup 6 0xc9e19388749a17026c685414382865072418c55d10612b5e1028ad68cdf055c33743498ad20d22282c57d0a09357601c961e801b039c006480b8c26202a3fdc5fb0ff51fe631687f8901317ec4044d5b9dea3ab40c68ebe9a87417411c8e469a8358a47164d2986720cc443b4d23809a011c78e4d21a7d62b6a68fc93312460bfc4904adb833611ec0cf489795b6225a68ece2504723e5a68dce4b0472418268ac2cf059a3efa687c24f1ccd3436ac287f895db2bb482d820120f1342e12f92169a0b1ebc6828c11064e2f52682c7af1675074e0e987b89a03481c04081d099ff154c2ad826499833d2466090a299fb08dc11d8e4099f71c340f98291058533e67ba8f69053a3d5267ac9ef10ea27b264ac711064a08bc64a4a85950a3e14661916d23120a7c4a343439b2e36541a14cefab0e567409041d79992075a676cea31c2a05ec7654a859f0a2a148c44ceb804e481a674d3490609339eaa184cc99c730041878b7e950b05f482b497592ea2a12310d00f0c423d1265dc2b928f1326665d8c9899c3230c2b740e181ca039c0708e08836306c40f54cbb99763d6c14e8f4e99bf17342f185e10fe133760bd817d1d050aa61548f8f1d8e064482442a999ba0aa47594cdd831e062c7f24cc3a312415c17a919a902f52240cd42a9831a3c4a121c2a90486330c8a741018202205a66cd0ad1f4a06348074cd7a0fa06348024cd58e1a0b1a65cc145197101de2ad807699a709a4a488076992f325c0694ccfa08e3de40bd8e86999b08c406a4ccb8aaa15941ff4cc990ca430a319c7e50c6620a242ed41b2b0e2172432c8650581331619091489063159c4184cc384a6443a3efc5e30bc21f7a660c17d20252ebe30186050c022eba65dcc9905460a7c8704cb985a2002a575c291058d2b9602680491f45225e5728aeb21c2080c89e445b88b633523cdc79b112e55847964cb3861e0c745ca4cb181125022657d003193932b68518e5102fe404a655c94f13820c444bc4ca9939e25f41888954994b3ea4858818d20250aa615482428c473d3472a817b202d18860bd8e4c8b6b18842da8622991313942738c889943087c13281ad03a9326e131826900a615b4114822d105100f616f803d22653266871913105423d7264bc0270136528264ac297006130eea778fc4980f3f448aa82d322291ba65df8b9115061ba45e24bff95ba0c4454c42bb8576490410f4829905200c222ac4551e723cfc14e8f40953b2a7479381451e7d2f0e02680491fe12e4e0fa81f111e52e168469089212e41744498e4695cb2bac5724a8f951e039c0718e4c96fb00dc01c80351c312cdea5a96590ffd104e0338ca31b0e36744498d54876b0ed4943439f873e104a3d5c5cd0f552cd659a91611fca0b448944b35966a3f541668fbc966b0b3c169911896330b3c169911a960f0b3c169906c95ef156cabb47df82221f7a564c18d20112b160248ac48e130124564441188221c2475d81911f0d2bb60ff820520b92bae10381ff040a2b6c87d4ae595b62b5a0d7c1af03aa13bc2f34175820a05d256dc1f5290e23ca56bc201041243b256ac2370ffd2b4e01c84f507525292564c04d00963eea562c04b008e3aaa55dc201041241a222ac455053e0a8482f4ab39566409c0c88f889567063c0c58fc6954b3f241ef8fcc903f082440f4041831a010254ec14902863e7254ac87515f92a3e72280e521012a1676880dd1c89298e5318a7181ca03847014a639c9a037476c40e9809e03a404548b1828a22c252dc04f019a022a3f0c1ad0fc1290611692f104cd0ec602a83b1011527f6012813a93c706cc90182c89337184c901499984721ffa4bdc239112125d606f80e31c0524f627785550bc6477416349098cb24f62483c0e31c8d240e01d82eb0d8a1b243478f230cad207e1d794d48ec709341288e968cd7122c09f4321820a207a058c0b11a9d042e39e93b9021507860aa84ac816337ac33581e1016218b42ee85cb069e0d3419083b7077a1d8c22e84cd1be6366c6d58dd707b6039c102884f829a1982190c55f0aae16ca058c1e11bd618b42ee85cb069e0d341a38df31b3636ac6de83ab01ce08140a68df9099a02c46f1884f02ae51d419040b187b601343308dd708ae0fe46758cb9030208ec058484f8c5a37ac0f08df31bf219ac1a7834d068e36f426683db1b5605346cd820501ce0eac48181a7109e334c1c8932d008e0d4c6eb803b2641240e2b48557265a4d92427cdab029a372c31781931a4e02ac68682f5059e2e34427849f244d078633594030abe155c1e181e08cd719ac1a38dbc8cd724242ee85d32bea241c1a7893d069a157c2ab85b3064203c4a7b81f5042e36ac6938ceb1b96359c481817d0cd50c8665c8d9b1b56349c6758dcb04760a7c0a48320921324241a7830b270a24f448385dd0ba657d41a685df0abe155c0d2948f01160b0c10b85b2927b157c2ab85b30bba174c1e183b7092124266fc85d30bba126c24a83b5120e18b42b4855f0aae0d3c48484cd02ee112c20185b30a720e4c0149206925f145c43849098c5a15a42ab84cd08964d92483c5dd0ba605440af849492070b3c1668d0d1afe054444c46738c5a1352062c09106aa03121c2c5550aca100a05fc40d017e19cc1c249019c9e05fc80848ff9ca640540bf90a491f717ec15a85e691f3) (ReplayFast.packedGroup 6 0x81c8af4e59842a073a548ca99093e2a4201fce1d007e39626e6cdcd1e2e3fa40c5904c9b9b3734765818d1d6d3ae694192349d6b4044857818d1f4d266677b89991fce062c78a4999831a063c75a46659dea3b4c0c68eb88aeb4b3c87e89991cf914f607185750476199435382748a7714f429d808a9def3b2482581911f213bd60c78ed29ddb024c0c783f68cbf08ec32f85749dc33b8406f80dd1c693b8675f80e31c013b662ac85610b653b4e78c904f03163faa768d41b060a08c431943bd877a226243cc0e301be383a199c33310f13b3e1fa80b107f9397e2ad85630b65397631684bd27d215ba6fbc2cf0f1503060608e5d09a237da72ed2910181338e72e8ce31cbd030606090d49d8f1fdc8614ebd82e2410a060c0c11d7a1f9c2684ebd86ae428a75dcb4b19593ace6c989be9d5b46ac4d74ce39cba0c7418f8a6e86af0d5c600cc01063e0c5c5494c01959e0c4c6004cab9956338c6558317063a2d3a755cad115060cac54943cd879a30925eec2ff176d2e6e5ee8c2705fe2e6a753cdd9137d0d5e4e0835712593a8e2d3835083db07b46018a23066e2e4274bc60318bd397e4a7831b1259397656789c106322dfa469ca23149a292c4f088d313e9223e0a3888e998703d466192c09b373944724488f829a3e7243bc87721fe223c8a34d77855a430a661d34927f9030606090d499670cd4941891c96ab40540c68faa818303042684b4b88624a24ab84ae992fe255c186893487970f2c9034ae3a37a066a54ac3370662256a10cc219135117a648e96030bd12a16491832b12412586304860b12c1299e4e986d3126d269e1878bec927f59ac659887f065e2b8a453d68316aa0c5c5c5487f99662cfa43bc8771ce208f48734877847608dc72f481f952a21da3c2c87f0cda2d2a32dc14d103d1876453863e8bd3246c199896e81831f9c0604235845608d2283d5df25ed130e9ff8e1488330724161433f8af635da0eec56f2a16585207fc20f0361030621891e7018103f618f8a66818b0c5468f40c1886218b428384c32a4a15642b080c504fa0d2c2d691bd033603042fb930108c20dec0a787e8818354942b084312ae203f48518cad018217ec3b09337286e0d7c0dc833f03ba1ffa060c785291e2a14a7d8ca908be1184a03852d26964cb4060852312a603fc49840fdaae23a5a062c0c52aca54942b085590b6614ac218957106a20b6c74b90a3195a03f430a876081fb4afc65485eb0bfe187449f87550a824cea062d5250ac215642d983d70862130cab88e5d08be106407e83510cb632b40624419aa4a15642b083d71cba4cdc2fd85b30a5610c4ab885e9214632b485894fb01820bd440e841915d117a62fd90a30bd242c24a0c3150636251a2f4c941257e0cbc6cd45078b62105421895710c5a54942ac856d0ac2141c2d58d0d06a20994372884105b607641dc9301266e17242f49333195a03044d396251985141e21884c32a4a0f6470885591d4617dc99b84610772108404085070ec220d430a81cb2ad5141e41785ab0a0d3a8ea9283d91b120f5ca53933708be17eca47819a9d2f32b46f64d9b97e6303c24f8d9a9d0f2f84b038c289bdb25fc6f689ce934f3a1caee92330ebe1da48df864d252a136c4e4849f134d3a1e4e289cf0e46272a730c5eb27492ba6188831514d124fe2ff893f0c3925064a08ae9161938167028a549cbb512ca5385b297af1c5442a8bd69cab18243058bac9ca308e482f48dba3aa192c46d4e4d8af2058212ac2551f51386613182329c2b107c20e808a9c23021c94e44c3886213642614e07a4b24c2a6c9cd931801373e2cd8dce9c0b57e45134c13967a4ac46094e03a09e3e040bd8e8c9bf34d44a8d4df581de0f9caf380d49be72b446018c71190e2f1c112857b02e217ac14696209bdf378c22790d497fb3dfc826817b1d152efe63e8bfd05fe2efa6f6d5fb13a5364e6c98c869bd730046018a9717221e5c5fe4de9984e02a45684de78c2658626f1cf4b1ca605ec80a4ddb85fe28526ecc9c31baf259417f89789ba7374c6874dd5840e07fc0fc90de9a1f343c12682511c0d343e6878e0e9ba71d8c0bd8dd19ba209341288ebc9ba33b14127901e8ec71d8c7ac824f1d352bde5e282df16fd101e2c0856d04622bdc203841f240d1016202859b0add153e077854e9b9f16942b74dcd831e06447c94db58af636d26e2cc01152655f45f34dc3990e2e045688bc70bd6476c98e88549b830f0c1df85b29b7b164c29c85229b6b0894b104db3a10a038c7284db198ea582c63c4dab877e1b92062d0b72196394485e9013018a43126d0c06707520e746f24d9f8aba13a42aa84ef2c7258ac2d94d9d8d1a2e726cdcbe10d1a2fb26c9c2ff1789363e2b2924888fb4a6c23e4d8d8af2105c3764d8b95da470a68dcd1b20f931b62c38c6c90d318dc43486348f074b442b987830ecd35fe92c925b0c6914be128852e9aef15cc3ff41c78352071a6bac3d501a9005e25484ab002d35ce2b08553080a112c2044d5b864e0cd443b4ab39566356a2abc5570ad2100a6b8c9a1133a25cc17f895e9adf49246b5c3d901a906d60da8030954b2a947144d67a49213326b0d3eb0341080e101820911e60b2c8704d5f816e02649244911859e1f1a072c9171236244417f890e801f03940074cfba6c633ea43ac6292aa5))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ec2354d2ab182519d6187831314e919160a994268c232e8461a45f195f60bfc59c45718ae2546a2c8c5ff2769160e58f8b1b05fe2bba2b8c7710c964ec22a9cc1f05fe2e62282c32b0c161412289d609189d1416146831709cb218c9518b2e88d70c7418b8b4c88530c5c43f42fb82e20be617c82fa854b160c2144245a5f626ea0b6c2452b3a05b44e0894f048a3d04496857b138626942f986090d16265a122cea702db05b4ace8245190e2b442bd82a518be2e049448c7126461d7c38b95c1188d0a961228c8715a2309c62f816d054a31c4acf831f0be64982152cc8715a20c7c6f48c270af21894ace8c4717020f24b1387670eca1bf435586bd07ca0d7c1178515137e0a945998395079a2f1ca71826d0afe31f2152c3c90446164435491d118fa06e432242838456165413e91fb102509160b6959d04890716b4583952bce506c0e287e4848b05b41418ce3048a2dec62e424582da0a0c15282450b02338c235968b04560e542ca823504fa1decaf391fb04e609940678031078e5414a8889bf09ca31bc5f48c4489cb15ec8d58c6d02c111ae0b6828308d60a92214c37d085111ae671846b0ebe4f0c5988c6f0b1e4c941e78c4488d718248df863b0b1e2c9c212933e854b2b3c5618ab9054a29ba122c16d0506133423582450456165411a827d04ca4fac268950522a63a4411c9108848b05b4141824518ba2da460e8b210be6190c5d6424588d6338c122858f164e2b9c5989263162511ae5678ac3157229bc9318aa2848b182431d82450ee231bc32593c285073d041418c5d16d22ae4617857b0be6163472a947085074a241414427ad1608acaf442838c1208bc7a0862f084e5a2c11583950b2a4ebc1e6856f050615c42bf846b137e13942c692f502c21dcc5bf8af718f61af408a44e5988a2d845d18c4105be1dfa235cacf156217c43454427ab2e1dd43b8864b084e1bf431389bf276231146128b31079258142be80a907ca31ec1af857f085317dc80c4427959e4ddc53743cd87b20f5c0e28030854b17cc9854247a882201a122c745079906f62ea851282db30040b68c031b8a26fa0b6ceb318aa2f1c1468c5f062e18ac2a989bf0bd60a9413e816d18fa17dc46b87670eca1d7c37e86ab0d7a1c548fa81bd170237cc5689307044a309c17b850508d622120dec2df28921df429581b900d505b62f58611051a0c5c31584e50ae64b443b387650ebe1bf4355874f23ea109c214842518e24a24623824b11d2239461383c915a237a41128245048e0f8c39681ff037a039c0b694a304ed0a962f58bc7062e2ccc43d8227054a19d45cd8c7118fe4c1c63e446b988e16242fb857f0b2a1d9c3b2873908d6183429581d925f655fc2d9826306f6571263fc4e52512311c31c8c2698ab395418b89bf05fe17ac5d1858d28e215ec5414b7b985e35fc62a4b17a91e118a39fc52b118d17c62f985f116f50fb605d920719860ff41f6858101320ffa374c6e91689154e2a989bf138226944e1873f1d5a4a244cb89890b1a393239fc9bf1e82376230dc5930c29154e2a9861b1eb64fac268819e8aa709ac30d8553251202ec3cd844f1959154e1a28f6b0c3609ac944958d1e4e0c2c31689bf1d2e221c658849d1afa0c8c05d8807045e2a3c1bc8f3d097a0d040e7844d08963384576887d0e7e154c2ad85710b3e49c46e185d9162e092c11a827703321acc54e90c1272a4bba58bc1eb2b2e2c5c292877502c21ccc63f473f9afa18b44df8e9704d61274a718f6d1b8215bc25682310e7d3db62c98dc32b2e1dd43b887330c964ec463fcb7f159e31ecab98c7e9ed74a24135861b01764a24135958d1e4e0c2c1a08f6a9e4f056c2278f272a493dae944826b2b1a3dac54789bf1e7a22947b68f790ab615fc43d824b08ce33fc0cc90cd15da09dc3598b9b1d561a140548e331a3a391c0208e169ef34a24135958d137e3a5c24e85b30a56364c2f5946527613a5e2ff8e969edb165443d4f6b833a550c0aa8f269ecb0f9c6e74f6389a243527adc4d11bdd3d5698686889e9b056c6e084ac9e871ad436c4ce18afe55fc2d7859919c12f765ee8c709e835674671473f82aa1cfa79fc027245609a2725c5d9284d15062a0863690b321648ae48a5a01622947254f2d8bc217547964f399e7e391c0bd9006912b429444a8e52816f4bfc05b80992a853cb62f18c849e4f553476c461ba7f6186a791cf1922ca45447f5912d1973037c65c4f1d84a2094c8884baf840a3bb230dc61b02be0d3c1a3954d1e45186e0af954d28060eec4df8f1d093a0d3c1a38ed92a8637645d785530b264c0430d4baf8b6616041ab84cd230d186e6c98bbf26961d9438a85eb175e37ac30d83170a5a22148bb406180c245e278ed3fb1e3915d62ba913e9e4b40ec7b6817b1cf93c76268815f2a9a0d3c0d28347032e3c74791ce5f06093c7694494030776057caa6834f06ae397c23389bf01763c72030c061208d3c8677e8eed226101868af914d1fc64414030832082eb40ec8aa8fd922f205d488f4f1f9cee3d940bd90349e3b2e6c43d91ee9e2b397c233420395ae080c87d81ff22793c4e638817118053be66e98f5e96ab2d5485944f181ba13c277bc5fb2b21080e1038202870b019c1af83849deb08c404f47f58fea131a70ec037006a3872289c5cd0bc617842894eb7840a) (ReplayFast.packedGroup 6 0x424c65c90849637075c0ea808119d52c4e58d8b13235e0ea48d14b41868242d467444b9809601240018faf1c4e3ef425c8fb896730e3c0f94b338d6a09da598c24d059a0cea3bdc77b213d2cbe58e90c9074e42e258ec3ab074a42ea58dc3ab163523064608b1c8ceb07cc0f8802701020352187d3eb033d03f633a830f01f905d66828174965701dc20183070fda17642f295f4881310246694b279aea100a592cccd06092c860ba917322aa18648bc4b1f90e2152418f8674963b42440a48f4696370e941d691a687430e841d3919e962b500477241ab8e1a06ac91f4b13874e0ebc8d24a6f94de451a57bc049008e3aba573d0411d0205ec7b94ac387560e948bd4ac18096011c7744ab997022d845bf8cab1afe2dc255bc9bf17022d1417f8b4e95632d045a18d7f16912a8e7948f8b02f638aa409d1571fb645144098f0880174554603800b1a0a128c43d4843828a210a53bc14d059e190253ac6191a0929be8ac8fdd1e1632e4891468d9f163b0c65c901c807f326478f8f51007e1a3403047998f323d4c14e8f6694d33c0c7ec8cb9223d26ee1288ee891d340fc7b8817b1cfd00fe01f82391ea1235e8048ed5213602fc84e48aba0f6416484d905f15a6429a42ac217039d20de13180f12a7e4d2479f4813997244823bdd00f02fa3d123a3d28323620c1238dcf0d14de3f7a37cd48f19811aeea47844f09291aae02680471e011a3615087ff09ea3dba315c46b16c9184677690428b8f40d479091548b8746142368fe08a9b52147794549a08a3ddc0bd8e848a8b1164212447da7864ec4539442782f63dd21f5c46107d6118a005cefd1fa2002c88a442582ae4c421f1d5411eb90e56268918682f305e43414363844a18ac3a0435b893e21521acd1b706b61d542a2936882df05bc1ac8b5f16de2db43bf857116d50d660b7835916ca0d8c5c592f50ee2495cae0928916ed0d8e0b78359171605b45b28b5b25ea1ddc32691cd093e2e1a1acc16f02da0d8c1ac83951c0e4bd43b987710e2a192c9a5928916ea2dcc2f59443236d0e560b6816f06c60d64474875f0e2e57049448b7886c705b40b7835906c64bd43b887770c9619348f68b590bd649ac534436396ba2e242f595da86b32d9c5b186090bd6127c1ac416f82de0d8c6358c67176605b461b839518d6319ca8d87750c4e234455f928918b20f3c11782a51026318cb028b24872b31ac633951b0eea1bf4610928d157d0d8e0b7839506c64ddc3af91bf084e18445f24363a6ee1d7c38b8bf51872572462d928902da4ddc61c87670dfa0d8c611439582da4ddc3af91bf084a0f8c1ca84278b1a171a1cad295115630d46198d7d0bfe18ec2c78581162a538c115839504fa507c3f243e382da10949bb875f237e1d9c37e83e32a36307c9468abc87c705b421293770ebe46fc94a87670d561bf418e8c35182a30cc2ff85790c762abc3bd854d0a9602a413e91d107c6070420a95651861109661c937718d21d9438a84250a5651245da4425884a308c9bb8c690eca1af418e92fb18ca2ed41368ac0884b4ddc3b386fd06c74a34560416f82da11f4213816f0a264bd43b987710e2a495cae084250a9217bc24f91b70a5616040b692f50ee2495cae087770c9a182426d8415181a4a241b14425a5ea1dd437e85c3093e1a34743416f82da11f4213816f25ea1dc492b95c1084a15242f792f50ee61c5424f88550ee2495cae092891775109697a87730e2a1dd437e84250b8730a49468adc8a934a2463a44258bde127c42a8d9c82df05b43048c4f093e152429585c3251230fc212933f02dd170e60c88d70d7608bc2e146bb956e238c2bf86bb2bca4c0462681b906be4a5441b87748d7715fc2fb87472bca4cb4a8295ba8b872adc0548c4b03aa0704a5d83471c8115262f78d7d0c12189c8db87550ea61aec8df92950c7631342a48b1d04fa08ac1ca941f1752170c14282df084a30fc1e688e3156e538c08a945a88fb109c649816d18a6127c2f7847d18f257045eb871a88fb127c570847d251230b223ec4170df24a32213c16d0be60c7423e860926164d0c9bb875f237e4bd431d854d0b1e109c3568beb2bd62e9a213c4270d5b127c26e4427987a2c6c6be8395084e2ad411783cd182e1ab40e094e30afe312223ec16d08fa17cc9bb87650ebe1c5438b95c1137631dc24f8855177926ee9bb87650e2a1d9c37e85f31376127c42a926925122e7a4ddcadf25124a34615447d8be64ddc3b2871518a2127c42a8baa881f0cbc23e840e9107105c44148458bde2152367c5ff0d9d15062a08425108905be39284dc81fb0c5c07e416b82d605bca9346cf8632089414381710d9e0bf22f8c5f116191d162c7875a8a8315043a248d7a77e235a1b1cb2b06c62fe23bfc9bb0efd19d6187867516a50c3e18c830f063a2a6a472c8e50da60c7453b4a6fa29232e48924a6da91e0de22e3c5c70c751cb605c95e1017507260e481b687bf38d481483df2055171e304872c8b872d942e38ba88b7b088c1e786290b7a16fc2e191c72b6116f61e7862923a647cc38e85bd0edd23a653b88e9171126ee18e831f14d923a62f5926a8ef72c54557877b2b0230d2472cb8b06322b82471cb6506322ada46bc0b901764fac43fc02500fe238a3bfcb6d06322afa3bdcc37063e2aba3a7caa905fe29ea396c5ff0c16)) (q (ReplayFast.packedGroup 6 0x6c41a3816f00161334267824701c2523c15d40e182de069407043b98c022f42070c4cf249235ac0d0400b82de06c40ba859908d6167c2d58017068e002c0288195026a523c07082bb81fa1522070cb2b244a3b42005c16f085e06c41a3801702ea16ac2cc846b0b3e0d340d28189083a0ee40058197043e2c9a005c813085221c400584570c7a227c1f18f1f03ea1f04776868c801703842148ac500160f8c78f8e1d1ba60814470868d261e3bb41d28f04801710a443d80e1158a113ca418a6f158600ac00982bb10aa0e1c005887d040a4c3a235c6132b6e1a9429c8838883b03f41dcc303060a176403b844b2b9905d60d8834d034605bca8781750b2a098c67f8265009e065c0c98c0d0ada087c9249301099a328470a4387849a26ea10fc44b2a7905d60b7950f036210bc0ba859b0b4a087c0cb8193070e124c24d85d30baa36ac1c5c3e70716362210fc17502de543c0d881a5043e133426792490342544c2109229291e0ee446285c928b9087e0ba8415002e06c41a3841d25f611ac0ca948f043e1522235d2fb02ea107420a81b1069a23cc00b83470312124410f83e31e3e3c943468eed1d3205ec706421f82de543c1a3834d089a506c7a081d511ca137c10f8725107246fc94a88fd063e2012226ccab114e11ac226858d0bfe34149e4449183620d340ba92fb083a06940d19483005654540ea821e889b32ac453846b09be5804392417582de06c41a688f3002e0d1c0c48ed91cbe492418284cd01fa16d422b844b1e4a2c7c0cb819502e910a68aa8a69227d040e682844d127d03461268ee6802f06c40d2816f002e357c266401782de040c06881b10922064c00b862b042220da00bc1b1034a05bc08180d103461244028853b0b32064ca47819507f251542cf852b085e0d1c674834d01fa54fc9a485cb093a005c21481f50dd23b3c68b8daf198e3bb46c3449187f205bc08180d1085e06c40d281a316ca12443158053042222643e6952f0d422312315d3eb04c512460b781b1034a040c068847303620d342488b6507f205bca2a810301a2167c2cc852b085e06941a38ce903124b94a9f802710aa172c24e8017085207d4367862b09ba29a4336c72516c234148df85eb16bd172e16284630b96542a214c42922a912460d881a5068e33a407e444d85be19b220fc1ff040a07e486d42bb829a051c20f42999f9219847e54103818e0fd404c8d6681a32d940b7842f036206941a38ce9069a3b6492484cd0b020fe497d85b3181a157c2ae859325ca0a640ca8b930576172422684911626034407e8ac10b8e2c845b48b670292194498786771ba21d8c081811b163621620a4c14d02923dca590d13f229a29d48a342bb826a01442179475118a4e3441c82bb0bcd0a660b78ed9249213342c08c0d25ca16cc2c98b65085e06c40d2834719d20d340c482990b92113424b8b9301a203f40baca6f0b8e2c840ba86191663411c598914c96d300dc01d8e9d1ef63bb479a4299a5ca06842c085b30aba157c0b7842f28ea11d414c953e96cf037c0738f0891c30524470462b8c5644fa5b2c1b100c70694031948296633bb4788441f894634147e942a5829a051c7e141b182de06c422b948f054a56840ce84cf099a160420f85ab080601dc1e883d50e8e0d4464a81168e8f0564b17441f82de06c4a47819d099e13341ed819b054a116422784572afe16d420e841f07ce01943a383250c5e37d404d8dce8e8f523c1a88747262a056465d80fd00261f44057d09b015e429a455c23923851e3e4ba8ac511551dee1d783a722fd190683f8e4520fa41e48418f9b200a41ac01a82cd03f6223c320447399d64c9a152cab7036305bc0d884cf048e0a94192879a854b06c446b816e83630a942d584cd0ef611cc26682a50b5606c43bdcf3d0f362a3c1a08f39064a0814452818905e608bc14193271e7609345988f4304ed06c60b788d7054a16640b784cd085e0b141fc94750b92172c2fb83fd02de16649f59349010602040d8853e8dd326fc37482df157106c60cf819b091604d464d81b10a510dde1268f3a854b05bc1bb877b0f3632bc1a083252b42200411784cd054a075422584ab05062d942da477b86ee11ce690816e86ef05bc3bd879b195e0d0419295a108e6200411784cd054a0754217858105062d9476c85b51cbe16cc1bb8371022e164c1c985d9192a1e3c77a4b65845e18bcad0859b07ce373c70a8231043e37d4a22819b026a202a3bdc16f0ef6235ea2a8c728ef74fac0b784690312133421783f907ea51d472f85d1022e1dec18380fd061e066c24588d6800300dc01c80011e9e3d4c1fb8e9496c7011c5ae40afa0de417c0578e488b6b160476c8402885334142da87550ea6192c8df8b5f27624ddc336842896c31c9c392864b237e18d45afd2a90d52304c9378b0c96bb094498749a7869e0d140ce948f0f3523860a28f288c573f1464c8f5d11c244c2235c46b134e18aa5add2f706a110ee21d82970221173e2e485cf0929109e741842720852d3e8ad8f6902fa40e25a6cf931d9640bc65c9020968b453c78b91631fd232e4895478f8f1e12421eec2cf07b92adea4793eb03351b3e4df8ab705be2a0c5db8bc70d9e2e42021d0b1219e3d240a590d50312066c24590cb1a463b7412890c51e92433c02180372a112d0e76e90751f52) (ReplayFast.packedGroup 6 0xe9607e8545084e0f8c47480e708e6081470e800b24f2500c23d844b11c22bdc7928b5d1dda0e9481e45459d3238340bd8ec281c3110400585cb24f24d8400985c90c5a1b6c947815f01c21364032854e81c3002c07e928f02be2b9c239927926c21b6c47083e3040a387457b85ab199e0ebc2a2824b01c115162398f2515ce29d4667444d9d0e30b2220c3470b950e1e23c844085c709e48e186b30d36001e0268047000e1aac58a8e9e80271a142e4800b0b960d1c9b0815719ca048407580fd105e004c171845708990b8e005936102ae0d1c090928f19ca036c075882f00de49e431682e308ce165413194910ace397c686854508b216bc8a142e381fa004c005844d00560094119948f15ee004c316844f097a1164a3185af05c616642cf8acd0add0b8e43e868d0aea171c5898d050f0a0e1c171930e897321f45478277261e1ac495784b88d2f41ec4ba887d15ee4c3c8e187c1049e1e3c0548e648d1b08140ff90ee8d0b172433bd2890e5903de07b8ce48cdb2404850463d9ec240b40bd8e7082df002c7af816f1ba627aa308c9db13d2276417f89e487fb0b141fe45f181e2568a204c40922e9173e11983fc88e711cc78f45cb864a0d422e4c00b09ad15361c3854c82ef05dc24a43b98c0a0ee22c1c22b08cd14be2c9880a88bb11746038fd905a2447a27fc42f0b9e4dbc24944c583e207cc04288a88923160c580412d825a1312235c59308d64e0205fd139226e408c77880bf226911f63ff8a8315a22b3c3cb8aca814710ac051823907ee3aa2215cdff1dda388a0d8c3e303621a340bd8e2b1c1a32e4732416f82de0a847718fb3197243720b7cf2b1d3632e47ac400b80160d3c0b7819f27d6269a0b7c16f0856002c1a78345195911ce239817f03023cc2239ce1b02fa38da22ecc07059e0b347db416f82de133c266800b050209f41a2834f0856169c2d8879b291e115c593819a8857002c1a7842b00160d1413e92e50df2066a215c00b069e05bc267800b0b4e167426683f9085e09f497292f715b6066ca4785ca80c738940bf8f868017002c0b7956f00c5107658c8d151fad10268ad91491e1a3a0c1fdc2050a5d0f9e21784930b9e1254ae3845c87bb12ac0b141bba5b242dc5ae416b8be22cf2081cb4d2071018e005806302d6068c0d28347020633bc674889c820706ec0b58347069a002c0c4833d0206523c0c9812d97fa0fec67682051dda0fdc0478e3e8207002c0b5834d068e06ec19e806302de11a40c48103049603f48a48fdf1d0645d410282cf028a038c7aa812c867b456c81c817f1cf506ee0b581a50376064c165800b0376523c0b5834d068e2d3c0318103a30e040c8cc41bb80c635820bac53b25f505ae031800b033a067c9f58a6c80c7002c0b7818900c605ac0d181a5069a0d1c0cb819519de33a49418305098a158c0ba8bfd07f633b45d78b4c82d7018c179816f001611a40c4840906f232b4a478341212642141028cad06160de40898db321623ea41f38049059e05141ee812d0d121a9c36586d704ee0b9419e858f0bde17fc31d87730ee21af492b864b03764f0c5dd886b175252548e9842b02d510260318d7d0c5e05bc00593eb0336523c5a090852126081410182bba10a010e56d804280c7002c0c48063081206941a68347032e065415d84c5083a098c07e9505089a0f8a20ecbfd07f633b408182050c210aee15d82cba692119a15dc2cb082a2d3c15d847319d607cc2c99473277d1026031800b064a3302031c00b00c610241a68347032e1072226cf0d208645d447b8eec883b03f48a48f0d208645d45d7915a8813002c1928cac87cf42141028db3216209e4359868510863ea2031c063156d0ef60fc8eec8597113410f917485772d141218d15020634149548aef0ae22bf2101c59b198506d621b8493092a184c3a541838306391a0d8cf291eae3a6465c8f5c830705fc803403f80a21214246848b106606d42f34017885e125a005c16f0362068c0d2800b002e133421b84cf007e16642cf821111320ef43e68dc128ba124c2e48b16807f05bc00b84cd001606c40d284cf249215b476c951308420224adb83b303e2124c0c98466802f002c00b81b1034a068c0b7803f0326060c2cc85ab04220ef4235840903e1060e0d8803f291e065400b834703060a0c15d4183802e06c41a3800b02de00fc97d82cb291e065420e8e5f060a0aea070d30f01c6037c7064061a316440c8be8517112100fe0b7800b036206940d1803f0b32084444c846b0f9a12a424981972b16516201fc16f085e51542c0800b00a6005c0d8834703464bec0708595181a0a0c20a83f107ce385407e81e7007e06846858549089e1aec27f85d30add00fe00b81b1068e002c16580fd0aea21f41a6820302de065c23388310ad6124434b8183007e018455c8b8309be2ac4393832b0c9611f45a941838226113ca418545002612240c144918ed61cbc26f89bf2762364a0c1c183030e3bb40718eaf1dfa3c2c53b8f0681c306c41a6816f25f6002c1658017068e038420ec4150b360fc40ba80fd0aea087e43d866d09bd05d6a0d9587060a07cc118880a81c3160472f85b30b6a0c146b9845701fa3c7c79280611a0a21c430c88768017005c0d8816f02ea16642d5859f08d6002c1318265032e064c2b6821f2492100c266400b802e))) (q (q (ReplayFast.packedGroup 6 0x20426584208897081413b92b705c90c9e35882499ab60c9c51440e180020c8c2b1855b053622941a083451e723cf410280e10136342c79d824d05c609dc35986c7049222c4460839f88f60782171c0db01a5038600080c3068a3cf41a08f39040a22942b5829b12ea03841258229045a098c13b80530d661b1c1b382bf05c612ec3f984d4857f3cf479c82050ac6156c000829b091a0afc0f0862306ff13cc460861905d50b8e14d8f3d0d8e0d9c4ba8f39040a0c8c2fd88d51dee53b45be81ed091613cc460865505d640342508eed0dc60b8a1b3cf39153a484418cc2cf25dd038626b80010646030c1a28f3d06823ce4452856b061612ec07081cf0bb212341639615004a04fa12acb330d91073e2fd85e71dee0a4424586aa81c3030c25d8001068a3cf41a08f39114a15ac18585fb0822028c2ec82c7035a136424186aa81470814191830b11aa181443886b1059e028a061c56b000217ec14d8379056e0acc9c290930186135423484751f5209541a28ca52162421416780d186ce4842061c56d2a49004e08886328003004c00085e30ace0c1c00080b38ace178c08b4001800203840098ce9016652da05fc319140d01ee2cc859f2a15000600591a90616030c07080130c5e002c9f184cd2a0612f41a38341045e160c05d80b9010201fc0128231022e07ac24c85d108221814000954f0b0a1b3c03d8684800303849608013045e002c9f185830176020405c81eb0186133425e807f004a126420886050d622cd439681cf00022a74562802901b6020c25d857f0b3e0dfc479846304d60ed4234839f0d9e02fc83680d10b964c3a059c0b301e242d45ad40c380260384317800b0406109406180b901321fd426b442589ae1c1c26c40e181c2178c009856724e10a5614a82cf059a3e6214acfa105a241c20d8d4f920f505be50b849f1421038600982950c5e002c9418459069e0c0c18285d10bb20a5c2ad8563084a556c9aa801328360c142b1823106060a5c005936103d6073c070880b0ada17942ec85d109ae11440b795c3092d05be3498477089601bc41440e180164d74239927928064ef4070854302de06c42978ce28a871a94559850108ba338c3bf88e5093e049419b8d4114c1140657c8af1093e2bd222cc29500264a0ca0d800b0f3632b4a47844f0dca10bc26b85c7097a3bd422c84c508220c0cac386050bb24a2498a86d7092e338c47285010702163431d87750e02150c50689ff10be28b222cc62f0b26202c309829708b11b9600584d88daf117435846bb8afe4062297c77f11ca127caf741838306422219dc145029a3e9a14ac00b068e004c31782f3068a0d04297948f09ae136423486bb0496165411582952bd20994938844f097a54142e885d929c6373c22b93110b3e2a3c43e81411626225c36b833b211e129c36c930f20f11b663e787d5082e1f2a253cf9d031a401a19dc6d70016129c3728657261e1b6419d82cf1f351b963e287bf05be1f5a253ceb5094e1b6e66b8f9a894f4c3c13b80490d661c3c25386191f591b5e7d08049261e41f235dc0130a5e523c00584d909ae10dc1178341068e0c2c31785c708221aec22784bd1dea181435886cf21161b6c24b8459052e2ce436b46dba116523c30984c50dad03465ae80d1261d1b5e5838f9c8c0b1b5c302860b14ad1b5e50b85ff14351b3e2e486b105be28245008571140d1aee26390930ada0f641eb9271192a42c44888fa88d6327b450d8a190e8a2762297c013045e0d041a2800b068e0c2c1bc88a51e7a3ce426b84d9097a14bc24586ab0b2a08ac13294e324e2167c14b944f026e02148e046ab8972379c0f98f3a8a5f004c005834706f2135c26c84bd06823ce41a28f3d114a08bc185862f153a10ec297824b0b2a08ac13294e31b9e54142cf862116fa188c006804925dd14be25c8f3b102a07cc77a852e897309341668aef15f22bf42b88afa86ef3cf41bc8cb1089607ac1bb84b883c337040f046a59ba62aca350ca4b149a15c451945c993ee295c4f2874514a9116622c85c8888307e422045c98862179a280c8e3063a0c7c53540af863a0c7c4eb405fa1322b247cf40138b92004c057805f001603dc33b8cad097a0d2ca47800b01ee1a8433b866d111e32b431685ad0b6209fc13e859d0b4e03f469c909f0ade140453888c315ee115caf2909b170a417c8538abb2ab22b4a350c44f1d7502be009834f0b92004c02f879b0c5a540c2c080fd1a72141a02fc345002702bc00985c9216a4a2405d400180be0002178c08701120bc2342c9f913aa27ecabd89f68c7b04ac1f484508b97093c76b438786be019c1c3826a815f004c2e5834d068232b422b85c9097a4c54012802b2512056431682f10e8e03f472c8089041e41ec69c863d2ab202ba31ec6e51c32373a2e5c341069a1e6a2e3c0d92bc2035a2a7c39d074e37722a2c8b709b10a861508d5c8027172c2e4801325124efa220c1ff21b50f8e7818fd9031640ea0a4c3f5293d038631e899901c205241d2820503fe43d21d2c3f71dda023c71e4149a0963a240bd8f7c81c33b24709817b1d41004e00585cb0026110423980fd07c6387410280e111d2039c0a480eb04f61a4c4708ae707560e94125930f00922a8a1d2c00b01ad052607e83e311d2039c23982051c3a15141d2804702922b9c1d58b5d1e49) (ReplayFast.packedGroup 6 0x522401f8001056e424c1a29085053642c47d481858642404a06cc03f270a00041a282b3056e001c18585fb05364214849845109820f6426c85e708ea17f419d818501b20b8c125844b21620b3c7d4418588ce10448588fa9059e1ac2070c9bf1b2611f46f586a1173617ac3a680a9030a2f1a04cc27f1c29010e26680b9099e27f201fc043013200fc9f580010bf603841fc81ad038f2b6c97041ad808616a4070c03f27d6026426680bb0172133c43f4043868a00fc04c80e127d60d048429093040a06b40e380431ec5071e1e99524835b352c10140e1a7d602ec05c92c1004a01fc84283410336424c10282bb027502661a28341007e4fac003800106460c2c2338099235204ac9f580bb0172020403f8027004a07ac09b84110c0a1ac42e48b350d42028c20b8a1d05fe28c2051ca1f05fe28ea04cc425007e02e404c952509ad00fe1a083450002038479c88a50146001c1858f3d007e066423381c70bbe06b416341c7800217ec268848d090a122c2f382910d5500fe79e800106f203842668f390146568445280070616066c01f855f0bbe0b1c26883dd035a03341328175219906b625c870d1e7500fe0008007014603841bc84cd03361604ad088a5061617ec268842f007e1654067856f07a20fac64a8474807f3cf42c08f3909723cec01f86750b260e2c2d940e186f2028c003800106460c2c1a284cf097a18b479c88a500023cf4070819908ce12e479d870d058e0a440ef808503d503863168a9d1b9e2a3c79c8f3d114a0a6c070824b0632112a070ca9d0c423ce479e82051a0a12e479d870d007e0b1c3118291075a18641bb84f28147028c061c62d09ad028e0008379114a001c18585fb05360d041a28f391e7a081426b84bd0146373c54780c30496165413282770ade1acc2bf859f0d8e433431182c70bb20384a76837e81c31b1c1b340c39e7a3ce445284b9102a3cea051c00106f20d1400384671e7a0d0479c88a5061612ec05181cf091a1362051c001068a25d400384671e7a0d0479c88a50536104407080a31ba6176466a403f8e1a2bac9934007800217ec2b580c3000e4fac01f82b3035a111c2f381c7033506b6000803f0566001c9a4807f0ac615ac2ad954f19864fac061856d07fe11240cd8107091a04ea01fc007018600040d685630ad6156caa783f9269201fc9f593c12a160c8c2fd834103360774149803f03bd07762b1856b0ab6553c1fc93eb0bf6077416341df8bf6392a0d6c56b0ab6158c00393c1198615b4aa783ff2692542c0008e5f0682095493e82c7035a140c6804007868a001a0e3c48d2911004e00994eb03523b6c0a68e4f2176418c839825321a613d40e341a9841207ec10090de800f0924061856d0ac615ac2ad8001064617ec00382b705660af4223844f0bce56840d484cf09061234266811d08ae066c1ae8077013600c4114838a8353000414d88170332342c30a850f03c2422c83c8441120e41b412682770d661a8c9ec81df05a606a47d841e18a1e342c04d85630ab60cec14a81e1046614642d987b11b120b9412586c30cb2078c83542338a4e16ac547864083c3342c14a833b0a1e026c2b18259049603541198083005e0e4422b887d03c1096610282e50d86196422593d901c6390a0f0c2950676149c38485ab151e2cbca49404187560e82009d0af029a42a4a7540078002030c1248f3d000e133c2668341114a5684191830b0bf63ce40098291052601041168c950c660dc423b92e08083229411986ab013622ea009cf39085e15ac2fd82c709064e8c0d686ab091a08b400940078682030c00083231e7a229414d8f39040a096414882b1000e066404d8d0b153a08cc14a824b05ca112c36180e30d02385c719804125dd001e5be8f3d1e7208140b688a50312158c2ad89750336078427988c108b2092c13182770d661a9c363869b0caa0bac30c84a10c462d8c32993f90dc6001a12ccf3d1e720814ad0800105360b1c15f81990136342c54e82592c2a0a5479d824b0c2a0b9428789090d850afe00082c7035a3cf479c8205114a56840c4897503361164125822d04c609dc12c86b30d8e0afa22cc205046602341fb8e9284930d140008379057a0acc15b80c30ad60c8c2fd829b210a116423d8db30492135624693a2849342c4849819b1f52342c58c832104920934810447ba912424c84282050ada158c2ad819b0676026c685829505ca1b2435a847b151e1266a2b827888f7066cad08d890ff2134222cc56b08ea158c2ad8f4c84930cec22540c38ac615ac2ad80010bf6030c9e08cc32692553c12482b3057a4e14212844707f2113c2f3850d0102020c72f853f0a3215121c3c5e528e909662b585fb058e1f842f342498492030c00085630ad6156caa783f9269201bc040808319864fac9e0950b0ada0c8c2fd83411cbe0774163850d0bca0a4464a853f04660d7428e826283bb15b42b1856b0ab60774426826284930924061425580de0e1c1b88c948493156c2b1856b084a553a070cf39040a09541b340c38ada158c2b5855b000217ec06180e105660af412482590136135c26c80d3271e020c04080ef1cbe14fc22b940c849300042fd856b0186038415984470bce17f49c282b706460c2c208834508b2098c35882950492422a22cc5630ab6136430994452b164c5c26b8c0d0112)) (q (ReplayFast.packedGroup 6 0x4c0038cad0f36111c22b8051000217ec04b80630b024a24268848b091a20cc2f3871107aa16c420140978026001c656879b088e00042fd8097091a179c061c2af06a1018e03b8007195a018c0098007012f52243cd40778026001c00085fb00ee18bc9c285f50eb901de06180070026038400085fb270a17d48618293026e01fc05d8007000217ec00985f5270a430c1498137010a19ac14885d701c2330402883f91066219401884d72afe025caf4807681c34e143cd40b981e60b0c861811f25ee05d4013821280ef166403d85ce80c7133c266401380264fac0cd8013000e0004031828f2352578a031c063002646a4a8140638026001c9f184110c0a184415d84d727c64a2405c8097039e4262020c5fb00a6213438882c2802701041a5801280bf46cc2084013800e00041248cad088e5674020827d04fe51ec75181830b3a16b4227805f00260ad4386829500c6133c57184570aae1332031c007000217ec26b91b32a3a10442fe861114320c7c36b401383060a6c16194370cce177c2928497052a06a48de92250822298c589801280bf001c0008249195a113c33680410b3a060c751959d04fa0a0403b870d052a017c031819b1cba1342031c67300c5017e0b6835700be234a03bc007000201042ce8ea304fa0b0c2ef8ae309b1018e3ac841102dd0106003800104920d4415c82af05b6567465681b1022617ec14d811d08ae113c2d7866d01fe2a3c12c80e10336568426784cd0b02155c03b85b5080651dc241852b2a1a02743f28041010603540db824b03b20afc0318cfd028e1ffc6ae94df15ba2b643918ae0857f39247cf905f028e0ac611c8d5c81c3001c00085fb09ae46a49c780e1056233f430887b519b2105c546874f15590ac602f8d9b0c2103861ab80e084b3001c000824906a20ae4ace81b109b2001c656844f0cda05b42d4825919fa2a4418b8add093e2afa12cce491ca2028a07fc007195a0924227866d08ae00041a882b902b20abc9ff959d0bf6166c2d285ab0562096426b862d271e54742fe80fe84b356842678e15099903fe0038cad09ae12f42b780ff01de325c95d40ff8362104498b861111a603fc6ea82bb0b92128c12c42bb86260c7c51342b1856218b426842b1800e16ac2d2859b000209241a88159055e4ffcace85fb195a111c2f3861509b2066cad08e1509a2210425e95bb1a1615ba14cc4a105d509663bd869684ab022cadb81ee8493001c3cd423380e64d840cb87f0800f0d1c00341e38aba15541cf41e180ea01cc56641dd859e48420c2cd35028a33c2003c00703ba06140cc834509de13ac41881f306820c2c69e8d351a6212e46974185868a001c2ea8001030a178c1a0855d0bc2155418581e11b3e16cc16396171ad259e424b844f0686371c6bd84b91b490786003818503ba019c1af856500ca0efc0cd93eb01de19c465741dd800e0d0400085e303ba07846cf9385058d07860ee800709ae18f49c28cae83bb001c0c283410002178c0ee8d9f058e0d141a085d50aba17842aa85b31ad2585cb3c84971b822b34227808101ae4b5c5a141dd800e135c0c28065252218f42278cae830b001c00084d109b206140cc83410bc607746cf9489058d077694885650ace16ac09581dd013e006a0c2c345000e13ac27683991a06000426c84d106820c8c033803b06be15742f18555053607846cf85b3058e59e46b4819b25224fac2278b2f1a8e34f444788712c9e0a540c241e1800e000426c84d10682019c1af84e90b56077415e819b27d62cda0eec06706be157449e8089010210841e58cae835b165498b4007868e001a0a1c70d15d607aa06cc1a5034611ac2c988990a45028e051849f15422afc6c68aae81472b7455a8d8d155100fe9dc8142800f000401f82b7057a028c0038345235203640cc8d331a7e344c65f8aed1dd903660008345056e0a6c6998d3f1a2633cc1908d36800f028c000803f057a0acc15b80070bf60d1406c84470bce06b424693e4835b00042fd84470bce3d948d495a10b02113c1ed829b03364fac0ee8483116e047422b812f10fa100c54785b50fca06dc33a914304960e6c57281ad03c241e4848888f15da350c8e141e195ca2a3c43e833b030a0b3c576930f053106b67d0908b028a06b20eec4d10c36483a051c0a30c5a13346a540a3868a000401f82bd05660adc0038323061617ec06c8447099a113c25e85e7023e115c05181dd27d6010c0cd41dd899e52240ee401391f221f400941dd9b9e2cbc43e8a8f03ba41e4848888f15da350ca6b8f9c83bb373c597887d05360cec0d686150b2615bc2cf81dd0a4233fc14a8d05255206142f5804b0092214c40c885710b633dc31c41dd95ae0cec43e8a8f15ca53ac16781e31a3a470a0c2ca8f15da53aa051c0010bf6179c6e79385030a4fac2fd84110bce17f423385c909b2120c0e786b125b2028a0c2c0010bf617f414d84d9090606148459079094e350c30841859b9e2cbc43e8a8f067606b40e781dd03c2061432088150b2a15bc2cf8ad729d60b3c0f1caa505310616102818483c31b645e141dd86662bb4572930f0db5073e2338411064d06b65478fa1215e346c85680490756362c83e4185a9d64c3c1968335145103661a28001007e0acc15b80d900020a6c8429093216206147d484d509a1036601f80d9099e) (ReplayFast.packedGroup 6 0x6e00f800f003a006c0638062803f003c27484eb0f661eb43d387a9003e17ac9a586010a5a1274a324063800e018a00fc4a503c2015402884e909d61e843d687a70f5214b404a401b801e07842ae8555003e113c00d800700ee16ca00dc04f00aa078427484eb0f5a1e9c3d4801b0f3d007e00781e100e2007c039855d0aaa12942d98065058a04842f184e909de0d2c2f6406580aa01c4039807500ce0d7c275800701f658e43d087a90f4a1e7c3ce82590dfd006e296845a801f003c1a780b2801f019400780670b9a006c04b8157015a113c79684cd07b60d3470a84fb03ea36646d48cb71be23784071884e815b006c056409780ca02dca4e80c909de1554033835f0036477422780c309d2075414d81f5039e003c2ae85b301ca13341ed84fb0cc2025c6f240b7803602dc064800f05d502de03284e909de092403285550aba032400785b3089e0d04061801b039e019c05c80b701cb15942f084c88193006c07940b7899a0f6c27d86611bc1006e2ae8555003616cc03280b3068e19bc00784e909de0d34b15831880cb02cc1a780e509d2019407a80c90826085415a85e301920b242b380b7060e03f207ac06501e716ac05640658aba155400d85b3016603c4072800f0baa17842f185cd069a430ca558c85058a0194005869281cb0d1c05940b789d21ffc275891f126624c429693cc8167003c6a6401b81ea006a056c385001e15942f081c280cb159c2f19653060e02ec9f582c900ce0d7c2ae84e30bb613a427585cd07fa0f0ca078acd19b6084448f895712a225344a3894b04ce0c543c189388037003c1fa80b70999003e007834f001e16c405680650036003c059844f2c72030c2f1806706be5324161968f04120d9c079948f002a019c01d806d0dba0d7ca8183db296a0daa059c34b001d02b60078065003658e4033835f00ee178c27482c90696336ca5a895080ef178c27484ef0002084c1644065868a003a00dc5ad001f02b42ae85670bc613ac00d815700ee003c0598415089e03e4947827b069a0c1c0cb806504d205b426f8725237e145494a861d152e087c68282f507e502ce0078668812f019c33081a91b4618646ee400f80ee02b400d844f09d20d342b385e3060e16ac03384ef012e58ac16180b90002523c0b785151a3e0ad443b8d91054a003c651409789d20d34277866f01fe58ac2f182c30ced01de1a3801b815a113c0728351003602b4a4e8669025613a4033835f166d006e07285e309d213bc00d80772c560b0cb2b80b280ef13a42f184ef000258ac161401b89d613a428a85ab0a560394056855d0aca159c2f1949d2a1a020c183818502920e142668c9d1a7206ec94a87750e721c0c0ec807704ca06c404b801b2912027c6c780d683772a5c4988315139506c6033800f1a8906160728063029359e4056949d00ee13a4275950d01064fac90380bb1a6202348d481891a7a0fdc65e40e5815a113c056855d0aaa03942d9812b00ce0d7c2b385e309d2045c15e8b3681cb02b400384d30b560d0406180b90a2a03949f585670bc649c4b2c8d1e81cb159c2f192710362019c01d835f0aba09a4b1e94c501ca52242458d711a6206ec65e40e58ace178c938858b03360392056c185058a02b40af855d0aaa37040f19403038e16cc947814905c5071e2ea855d0bc2159c2f185db09d213ac2e68acd2a1a212410b821126c208cc66d800b29a6235c4ab891f1272252c285894c830b0d1c05640c98bc613a4277834303a902b60568351015a03240e385550aba16cc09580f2819302b416285e309d213ac1e18acd2a1a212410b800119b602ce27484eb12ae25544a88953128a1e5c28a40ad858a02cc1a087911b42001c033803b0baa15742f085e30bb615542e685b303c604ac00a81851a061f7c3f8808d1b5619741ed8651255e02b464e40b3858a0f0c56685e3109202ca03bc077019235521b3c06709d2012c6c08d6d1aa623c46bc4343838e430a19dc19327090bae1758dba864f019c1af8ccb277d0c662f182c3291e358207fc19501fe1342175c06709d237f465b88931ac90b8e2ea85db032e065466f420985c608240fe8d6c85c736b40fd8d80857f019c1af84e91b6e36546fd8d632c6e2b5215ac2370476327a12cc4e909d6014c3d486630f4d092615e81d48353019c33081a91206368a079c06709d203ca10ac06709d2329c6ac897b1b7d073e69880e31939071e033835f0aaa13bc10a91dc836335140738d308353153c033416f80ce0d7c2b28555080613a4b2e8d59131625240e08924817302e4b2681ff1aad030e0618d4681ff17542f0889a81e734ac69c8c9d11263542070d2a90d524ad2061c14d1a6902e6b268d82812f351c0a38cf080ef07fc0fc8d5280c734e464e817f1a21010e009807700a2001c00080630086177c3168d4b099a025c1a580b8812f001c3168d4b099a06640c4800105360d4404b82b91a7634cc65f8d3f04e234b204bc3f9033200042fd81c727c9010e03180432a06160428340438026010c0038001012e123406193a2812f004ca44804380c6004c03b8199000e0004660804307f20fd42c085fb06a2071c0a9864503be04ec30a82c900565594b1593ee8087018c003801300ee33041a881530085018e0098051000e00043cd8cad029e115c031862d099a155c04c84c280c7)))) (q (q (q (ReplayFast.packedGroup 6 0xdd435d421b82da2452106c29b0015077668f893683ab08743e641c98656182cae941798c164e420b7c96d13a626ac4cf878d139503fe11d818128a503f607e80fe825b078c95c4103841a0dfa01fc03f0e7903ce18d811481bb027c4df40d98a6a4b1ca82806a813f027c26780d913862f1c6388c8705e63c4c9b840d985fe2e8c17f84cf05e6546c5e28bb71bae0c5c327409f85e617ac6c94093813e2614005959d01262f6a05fc31723fa0894b1882fd0e3e12d2053c00720a9027e515809f183626146108c2301f6307a04fca2b013e2d5c6118c21130a4ddc3af91bf273e2e6204fcaa11456308404f8bdb17321d342f58c1e813f10c49bc8b11130a308418f82130bfa1d1461140938aa6308a048c331062217041f7875f0ee2476203bc007003901a60a2806905cd0106020809f02fe409c7c68ec51972407a024c0530126117440d401d80860d3c0058043003a014c9bf8195032e06241318049099e05b404880770126028e1c2831f0fdd024e2a6834d085101de437888d12160e14146807681232084411882d09220e146c6404980a6098c2668243104a20841b5882c803b010c1a6801d0086002c0ca819703120124048408f817e03ca024d37f06ae4efc2fd829b069e023c024803502fe06047708093040a08ec13c86b30d8e028c8258f8d029a0a6491040a387f63b24752814d03b9024e770937f05363cbc8138ebf1f1240b48178047059e196c22b90330b560f7c0b78b9c80930a6c2fd808f009238d47378e291c1239cc17a8093020a13346fb84af02f1012614d85fb011e0814051809f1c763a247168e0f10f205f4049804927ee387c745824b08ae1c3445c887d0cb63a3a051c20508560c840a282cf1dc204b4700408f88e60104081808f1c6e39ac7768271067a07e472b8457109a398a047c17f01ba023c811823b04a21abc13a4091808606940d1801d277e06540cb8189069e072426780a3206a39dc77e9155226202441fb8eb703f21a3429d90cd2229028e9df800b0536062406c81d5014639f47158e39064239b2051c00b02da028c0d281a326fe02a4053826329221654226857b0dda1054606958b0a6e2262053d37f0536029a0ead14722e63c2c10283a4814f00d457b80a30152029c2268625278615ec3b3875f0dda46fc8fa83ab03aa0814987883b0c6249bc5f141d59b0a30ec77990251f8a13c4280840b0edd07262668408825b094422541039d8205fc70540d9829a05147ee409f9cde38b47078cb91ccd010673c817f206d0076021815f277e002c9bf8195032e06240d2834d003a0f0caa688990436133c13184cd067a090c5a2871b02d60c7c438401d80860694005815f076a4efc0cb81890082022413f8cb1099e11e4266842101b204b476c8e5f08a6047400e8467013e00c467d871103910106005804302be0ed49df8195032e17ec0c4883907760efcabf8cc90886113c1a78ed91cbe131c00e809f09a21c44020833d03aa090c081871b1b2e14f465a4385862e0c4c406437f8e1a199a153c5f323b60c6c153437792c221cc4d6436b862e3af207fc0ff15d10d9e5aa9329012d0d262f59466818729144c080c317f50cb61968943116a2602196c88112b60cbc49d4045903e0cb40228a28868716342de40b381660cc46058a248667522486141bd837a25c203dc5c32301003e007807a8027003c00941df801e077a021c00f0085080e00782028653003c3224327801e0fb218cc00f1d9d0c260078e5c85df003c47d42eb801e57a2171c00f0a0d0b260078404858b003ca1342bf801e235215ac00f14810a96007834884f7003c2fa4267801e579a12cc00f2a39092600794e28467003c907421f801e46b210ac00f2379084e00786d08413003ca4641fd801e4e8a0f1c00f284902d600780b483c3003c24141d5801e11d20e7c00f0add071e00785e682c704cc08f82ef02c5070e49b91db12b106f64ae82ff131906ee2ff860b12d504fe09f813d004a01fc06940bf862e0c7c54c40af815e02fc4f340af801602ba0d8c37503a106a6014802f07ae1d5a0c2c3230eb905be18f83171519059e77f8eeb05a23ac207ac31f01e905262bd8579124903fe4a089230622247a07dc5ff0bd6472ca6740f5862e276a079cc0f06262b72072d59d001503265e78c90818f4de442840c382ce22ba05cca9526f217a205bc0d308dd02ce512832b142d02b61968a0a812f42cc80a818f1dbd0256194898080ef163c20740678fea0c2200ec029003901963b68704808b0624199401b810e006a011c5ff07710076011882a8037022447340158af61a42007c00f003a006c3d5888708d2078402a8da100a20054029804500ce00ec1af84e909d6341c6bd8ddf1bf607f41aa851111da0e24b1b86ef293a19240a28da480c7375c4df401d803a006c0af849d001e15742aa80631bf60d3c6e085b3082a03e41a68347011635f46d282bf041614546e38d7b2c3a21ec3d782cd09c217fc30b93432551018e007801b003a178c27484eb2cc60f0cb2a950d042e35f428a85ab068e0c9c6db82c32ca203f468f401f81c6197a00ec00f1a91006e2ed81bd001f006c00781e100e201bc039806706be178c2aa84ef003e069c1a6834700164774161401b801e006c0f0805500a217542f084e909d657d44439497119a2324465852d1bf9) (ReplayFast.packedGroup 6 0xb5c000800704364dfc03280f702ca2fbc5c881251fb205fc0be8e2d1e5619bc7d040f780aa0b5c003903b01ee4f8c71d818120160dd479940f780aa0b5c0038001043601942fd89bf04e209d42088509133203dc33785f105ce430c30c85e524fa4144231800f2a9103de02a82d7000e000410d80651f1a09c4208903b1c76060479980f7204e08ec45942d784e2015416b83af0772025c9b0927902a2028c70142758c5e18b413a43b984e20b5c02a93e3114a0b769b0927902a20b749aa43af9da64f8c70142d7a70a2d5467280eb1da5086e02a8001000e086c021938526fe09c467280eb06ae0f8a10dc055008601540008007043509d64508d18843756740f6805504360d5c792421b8bf610bc93c9361077251d49df4063885e125424d84a9072501564e1821b04ea01544a7806324ee265a031c9c10ee2192c8ed892c80ab26fc031897913824de448e896524de1dc432582d708ca269475689c1137e17ac02a84cb2bad0b5e22f8964848b17ecabf81cb0775018e1798062843711444d78271043611644cb83cf138611a44e08625137e17fc04f951b248a25e43b9877113121b0438a864b12ca116c4a79449108a14ac1d7824525a21684185842d038a1c2c44082d688b7265c4e189c1137e546c3b8809f12f2163423289bd125a139c3a195f688b325944e18459123a220422d845f937a076c4e089bf0bd6164464187710a5614b432592fd0489116e10d8ea712ca270c22c8881085e182c3098465129e116c3b986c10e2a26fc16b945f1089116e4b289c31102182cad8899688b33a9c4e19379132e16344e0892d19c615ec0b089be88a3270c138821b03a6018a02ac06306460152122c2451311112e15680150aa111262fc845e802f4cac91280168883219c4af40b981720e8221fc5eb089246dc2958441087d11262f5875524ae192c22489b926a61cd2224c7550c964dac9448990888315e42b9899125f6271a21fc5eb24661da4215c64d0d59086610c89ac882710fc018440f8c8e5362205c1a1033a03ac06a4409a50652042b18304880b24745868b0b07fe2c0c30184050ebe46fc58795ff0c75101658585eb24d629721ffcb0d161e24741ff8b05080a193c18f8a5c87ff2c2c2ff85eb086e10143b987710e2a192c9b58aff09964ce41ff44059616546c58043ffa6962c2201cc0390cb50ff62df84b287ef0cdc9c843f38b2614e40f3938087df421c0718e528743243c48c891b07421d7c8df860b0c76163448943a1922e17ac9c4890c85ef0a3417b43598bd60d62009c01307410876009821c87db004c3fd41a9802606a21f5c01310b90f7e0098ec68133004c04c4255802609520bac01302e90f76009883887ab004c29d40678026019a060c01301810f2e0098e148787004c41443bf802618ca1ddc013106909ce00982728773004cab443b580261d821d6c013100d0e96009880e85f3004c40442d38026200a0e9c0131001064600987fc8233004c3fb40bf80261c42051c01329ed022e009952e80eb004c38c407380261fb2038c0130fd501be00987e880ab004c3f3405380261f92018c01300610146009808a809f05c43af871723ea0be2024c171017d00860c88f948027014c038811900de004c0d3800b2b3a0084038811900de004c0e98051034e0624027834d069e028c0244053868e004e009805311d5004e02780512b4201542378013023101563e380210232013c3dd831f278a1d7c8df886324de1f2411a87bc80a75684027805108221f1c038807300de01d43ee811900aa004c3ec82ff0f92014c45f849324e24d246f740538fb201c4029805100ea1f4c256849f074a3ff4169912e87070c2c6bf433982da09c2010c119075a0394485804f075a08d441687db067224142ff858f101a01540298021076a56ec1c18de72c3214ac47a88d10bb215dc62187750e664e8442583230e6d0ed643787db101a20b447e825711790eb637b890a874b015402891911fd611b48cb438380aa014c29a95ba83a7014c027958282331ecc08c9441023201c4037804f00a21e040d3846e8233074c038806f0232069a0e9c3a50f0204663d287b902321ea494a879f0f5a17ac3b987150eea1ce4303879503a6133c3d1925d0af61e1a0e9c7ad0f4a01c402a805100ea1e84256849f0706183430f82d11fe504663dc805500a656ec2c985290a56074c3d681190bb217ac3ca87a1236e1d4c9d791bf24de24721d2c04f00a210421d0c5fb0e22071a1cfc317155650c21c8ce8b1ce60934734438ba5fa1a743b4438994ca0c545a4438594e60e145ba8b87250a2e221c2cb89070a1d7c1c48b86870b0e144aa438992aa211c00092ff16b215e49d694310616200c5a84385801646fc5a38a0486ff34a4022418ba0a23fb40c58f1a86eb03ac67243318c1e51244a942e7a06e3f4c0c58efe85331c743ba91e484f310bcae84275866e2592096c12d09024d9a138ca4d122a27841388a23137e292c18f85eb26121d9435e8275148e09e44fa8a1504da4de4501427993c2245418f85eb04f24c2213ac9e1122a292c18f89bf0bd64c243af91bf053209d44fa429993c22454525831f137e17ac98487670e7209c4511857f04921654115823504fa48b41328c0d2aca07642958703149109e63af91bf04eb49bc50a42719bb626fa10ec5f70062)) (q (ReplayFast.packedGroup 6 0x9f413f8281023e0474223806f2b7a0464266809901624e141a2834b05c605dc900830303060a56852829506f1046608f806f2b7a047413e834f099206a408c93850ada0f640189201036e0ae415e90a5212a0c0c14a821a842b0e8c2d8834f008609f414082e3033e115c1d78ce70ab2158410a43af8b022c9a1d1c34f008615a46738457023e02641878556873b0d1444a4383869e010c04b818904fa46ca1a1c34719f62cd20dec1bd132103de07b8dc883ef07dc817904d07f63b2a198c6fb07c90c1e49b893502f20c1c3ff8927126617fcaca893125f614ac2f5951b0dea1dcc4948715085e4ce2183c9270b1a24cca1e87710c964d2c49a4267a51226dc495857b132a26e42c6826700e60c6c0b089b484cf26d44ca89b90b1a24ac225857b0c4e16040bc85ff04ce268c97a81610eea1dcc185831512ee18bc9bc941b123a258cb16878d1366164caca89b109f2581429583c70a4e073c996840684cf26e41338977119e258a133d37908ca24744b189b3118e14b41334179899600440bc89b884cf14ac97d89b082f304a4ace801102f201cc49b86d3024a27443b287150d7a099c139c9c704da25ba133d2fb0a5651244b74129825205e600889d2825318a4008805502f21edcb33893713a22684094857b044a17ac9d883cf04ce511c28583a10ece548c4d685c5123a273436686130b2e0fccaca95b7138e236403982ad03fa15ac13e814b14b609a2133c5eb06b251bc29592fb067d05e6008898082e7089418a817323fa11c417e871f0b761da427e412982e64ec48fe875f0e2e11c2008c011099604a449089630af6237a094c011099604a468f892b126617ac2c0817904561654139892707060c1a0bcc91d110249bc0bc8775067e1ce497d95950a5621b2094c60b0022132c2bd8129123a220493787710c964e242db85eb239226d41e7899c8253132c09480110af60a0c27b8976802304a44bf8283123a04a449a8267139e25fc02a8331135625b426589b700221dcc38a87750e720d0c3079449139611940394343899626dc29592fb138a15dc1a1899e866310ac395426784ce04a4141897e84cf22044b6412985e604a4179826706620e4418a87b487230cac146860b09c90cc6133895e853318242a042678996099c4b182f3043635fa133c58d05e6233c68f4073873a0cc414c891d12960e444a6895912ae099c039838326250cc64a4894b072225344ac925f12ad0a664a58391129a25644ab829924be252214cc391129a252c4ac89570532497439c857312a20e14a8d877325f6565438a852b06610e464ab928907210e761d1895887230e144ac894b0b1a17fc2f5934525fa2522198c331128901960f6806486bb44b48a8824f1e310d5621e835c81c30384609421b864e0d520c6c18d04350e364728a6685c7169c171433b8bee0cea057c00b015d0dfe2f7842282c706241bf414b8956058a08dc14b02350e2607586de86f70f44a1c41df8bbe077a00dc08300350d961bd836506360c4453c437b95122e541868b4886f32864505831513b10d961c48b3e86ab256c4b6831512410cf64ad8945062225b219dc37b07aa55fa193c327062e57f2193ca79063e2e5217ac3ff062e05aa174c5a9085e12a41c688b685cb59cc6b880c5037a1a7c4be42d781923232022cd5b0089048e20e812285a34d2419342cd8ba2106a15dc303052e4d5213ac79910c105de2f285d902ee1e22128d3852ac64d52062cded018a59ca11fc2bb13cd08067f09045031a45da0c0c7ff06260c7c6024127806634946a5862f19a215ac2af834f068e37246cb82691b72063c12882f513dd03de69280f71b2d00ce9f5803281ef34241908da6814f022425483a4806700cc07b80a7195903de093819701ed049e0c08375024d07de1a690388333096c8d94141804e1ada093c0f7000e32b207bd0550067049c1a3818100664e140cc90d48067049c1a08127068a03dc093834703023ea48498105194a42c46fb814100661a2435390851b6612620a0c20100664192093c181195a03ac19d812700163392093c29b024e03dc0e1825b0205049e1a68cac81ef03dc1a68181024e03dc19d814105360d3c0e1c33d038606c40bf8cc522e9048e091912a82830d1c07b4123883a3fa4168916281ef049c0c08cad20ea0adc84980f7059a42c207bc14120ea06040938cad057a419415b909304020acc6a5829b02463ea411f80f7219e053417286c30d8a196434c81f7279e0d148428239072108fea4481808247048c003819c828306040938cad056e424c15e906504020a6c9c28ca51f52086c13a41278302523c16b8cad20ea32947d4804b020a049c0a0815b02b2433c849829503f61e2c34486870d960d14a478ca500161f0c8498db30cae0ba42508270824f0604a4782d71f52041483a804b194a32b4005812106aa036c07780ed219642140fc83412126051414a81270f861a1c340823f269e433c22990bc86ab009400580d285af0604005837484eb06041ba90b08387070c717421b820a0b3c0a288dd1bed070e0bf8fde83030de40c08347084e33740bf8e2083033cdc71f811301420604213834706f106c67178e731c7e3a2c1908e7a80a7014ca79416586aa0e741b2401592d225bc4908587002904960e189d281ef12040fe402f805e06c2032c27100aa) (ReplayFast.packedGroup 6 0x2341f985930a7258b42d985df082a080c04d8ded067e012204dc29b069e06c40e181f6809301541838551062a1bb2020c01b099e13340bc81a3034a006c26784cd02ea1604050842f068e4dfc0cb834d001e0d3c02081d9219a0b04161844f08ae177c148849704aa0e049298049067e032467d85930b660b4420a809d01ba026c10d40dd8aea1bb443d40c9899e13342c08c0d07e6105404e9611152e0c5c1c886ed17810276b3386ed01ba300a024c1f5219a07649bf804905960fcc04e857516620b5cb088c8b19250276b33808f2c220322024d0cd19f603840b585930b660b4420a85752cce0d5c2c793c88083068c0d2801b099e13340ba834726fe065c1a6800f069e062423582630092038421480412cce086c0478181025604d2024c26303120cfc04e821b08521534024887081430d1c00d937f032e133c1a6800f069e068c0d28189286e184c0e6920304c602342668179014201040708871067e0c7c04e854d009310140248af28083010421440a18036133c0c4834f001e0d1c1a68197286e184c901808d099a1764861817904c6044c0d181a5039a4dfc050812b0246038421496670436023c0c081358a260d0c0b380c9081a4f52091c33f013a0c649a5821b104e1da204ec45d2cce026e04782f5066a3982046d37f00c7098c5a2812304860cb4954840506d62bca00dc34d068e003c1a781a3034a068404682c1218617642f2849b003611ac04e8063026a539a046c00f05360d34234834f0312026c217808d092904ee14884188137003c0d0834d068e0d3c0d181a5286e184c901809d0136033c91b8229026a0a8c2494135a40633fc31581a126fe17ec14d838127e648944798c0d2afe10541d9884129ca05e409a845d2cce0d5c047818109be0bfc3948a970e721cea09ac32722ee41148ae818d1fc1026e0d2834f001e0d1c1a694370c26480c04e81a1031204d404d840a826b184ca1b85d30bf60a6c1718135092603549128029004e55fc0df8392826b11a4046c44f011902760d0856d013a48dc20540d1937e2a0c17f8a92811b3ffc8cc916b22a60b3c0a280d0808f10bc09792fb0a36006a007c08d03260d3c023800f032a0d1c1268263123a002cace824d123a093417a91271e1e41141de914a8177374480d82531d7d02360c9834f008e098c00781950346093448e800b068e0d340ef4047868e011a044c55f2b65011e023800f032a0d3c0d181a5011207cc0f5808d065a002c0ad85df0e1a21c428b859305a1023618295870ac608c4405813a81131c34675822f125d011e0078193032a0d3c0d181a52922011c02888990fa20794105808d026a02ec044800b0bf6499c1a782cb2506145c75585170ffe52446068467082a108411684df00621c9c1b8864b00c24d2cb3383271b62072454d408984164a0c04482cb0a2d02ee1e69248811b4a0c0078195069e068c09d81df004a54fc00585170111011e0c9834f250606540d1834d008e09a4a47950501fa2162044ca85126d011e0ef8039811256dc0d6400f869a02ec00583470346077c0c9834f007202ec0ca800f209e002cace83ed04c60d74202817115e62cb417f8b28801f064c1a7803904c60d1c05d800b2b3a003c013953f016a06ac0fc808d03120bd481d968d1e05003e0ca9199068e02ec24781350072064c0ca834f0312003c02381aba27e409c0bf8e6e808f011c05a408d816a37441278d0f02fe3c0a023c1f901be13341df808d008d037e0d4954307b200c205ad01f223e05fc733400f868e02ec00585d92186115c24785d3026a064c1a78039032a062415283c3011a003c4799151008f3c641ae93f6807302ec0058347035600e44cd9436807306ac1a380bb001606540d2842f00360b0c2ef8291007211fc023844f0581011e0058383016a586467d4039834606940ca81ab068e02ec005842f00360b0c0d98899069e064c14d8f1922a24594883919d232e011c06f8038836710bc04484a92b7a06ca00dc20b0e1a480c1ee801b2b7906ae1a38195034645948bb81ab04d2077e0ef833283570a6c14f948f1f0104a601d883a817706940d1834f032a064c1a3839d035645441d18e8d0176099c0949198874745dc11d81dc8357567467781ab19d220f21cec193032a0d3c131835d12390e0e8268e8b02fe45d218ccbcb179a1ffc4b393c50ebe46fc5e4951b17490b8e2cc859f039d07360e6833b00a1035e91680ef0492035a126cf1d1dde093477d42b5846200c2151c11d08a60f0a0adc20f04160b0a060c15b0181025654a8094852b1d943b9934084d3002c039420d89ea14ca01fc03f041a042a10fc22d056a087c13442179ba2409a10ad10121ee0a8c8ad408b842e022a0c1d1871f060a7c8b5410982120c0a0bbc0f90d2504e62c08402813302641a783451982010c09c80c102ee523c1f34177869e0a0404c834502720304217827f074a540c656413982ee0d3c0218099068a3304081816d067204e45aa4177869e010c04c83450b6202c41718cac820712ac254806e8133040c04c834f00860e72081c10327d60d3c08cc043033d040e14093492a060e0c1a780430b3a0c641384099870602641a78043015e0d148524099870608541388099027216c41c1834f008609f4058834506960b8c0c1937f02060a5204cc34f00860e0c10a844f04e2))) (q (q (ReplayFast.packedGroup 6 0x419c85f861904ee1ae40e44141a10e1f341d890d9217e186413b86b30de214c40e4850f2406419a076c23b047a03b40a080d4847b02ac11d819321664b9472990870e1a419c11c87e310220cd4008423b809602ac11d819320ed08ee05582dd009641da11bc3a10f6e0cdc3c9422f80ae016402e8e53210e4b74158906682c305844b540f981f21012116c1330339008e6c985eb152e008c64088852865087e7ca8e31003e3f8210cc027037e0d3c0af94032a2e55341a383eb08663b6496f4217869a0d1c1ef4027804e1424a018cb1069a002c0d2815f068e0cec664421590f2038c0cb8e8c841b058c67a420383060c5c22641ff89a245420fcc56d2b5107de18a8db483e705348e14071845208b403841e9947228ec0f483a083d714141d041e9946e17ac2ff82950e2a1af450782ff03d227c4500831d06fe51240dc852b13ba1c4c1368a3483d317ac2ff8335272215ec4ee40f581ea0e820efc7210ed621a20edd51901ee550a0e8c171249a026e918809a838f17dc9808445038d073695f82ff06c906fe0df821883930ea410641c5866e599a02fc34f00bd070e97d873f139506fe0df8933036603140d981bf13a21de44b541bf836637b40ee80c50af606fc0458054837f17ac30182ff0d16257a0d9c98112fe25f42ff8973036619ec4b841b392fe25cc2c6863b0ee2192c0d9897724b24e2449141b3895e099a0d8cc7725fe30aa0d7c31b061a303a096c5fb0259024e4d481af147a319c0498bf10e9231a2049c1b1164606cc3b881bf012506c651e81b10ebe46fc9ce8c68837f4de46338385063a26a2049c64b24ae319c968886918c2315c97c93ad012506ce51e81b318d106be6338c69035e2fc418b8391176106be0058c67037e1dc432581ae837f31a4af69379164506ce9cf8bb08363319c0d7d3c5157903662fb80d8835b495c3258868830314d40c0410b800e0d1c868403d850a476c1538765021600f20d5c335080906562f5860b07ed06361499238830725c45f08183063e2a320c1cbe317b22f842b88bde8303164c2bf85f72afe5794386950f2b71009e13593fb004e110c1a3834f02ae12b4227954d06ee015424e8ed925be131c1f5821909ba1c9c3929257237e022c31d92f50a961cd44ca408b93a610fc4e84027889e4fec672800b0bf6114c0c084010306022ca998401240e009c65881d083070d1c0c08453080253f41a68ce500160b0c2ef82d083031a4c2278033001e06841a3801c82eb00445638a9b03922b8207ac0f5047d059e1db954a82b718b413d84cf065101c631684130025019e038822f00ce49c41eb83d9052e00c20aac9d3138e168c49b4095812e06249f18b55270a1e6c0aa80ed1d7202520aac09703124f8c5aa93850f360d4498d810d0606025604a90b28183055c0604145840a07fc87c413b842a33e207dca09063627a2008ca8300222a0454480fb0ee21ddc325864d027629ec26f934b082a1bcc3ff413b95124dac54340fb951629f4a8d8a8680232a2c00889d915122a1c07d892080232a2c544813b14fe10bc54385eb0bfe0a5438a8a7d1afe497492f833f14f64ce400880e5043504ee234892115162a2453f8a7d25ea1dc4325937702762994ace832682774f0c9d88a86826b04d409d8e6f046e396a09dc23d0476439209ad0fd227e08e473e412b825624a449b89311106249a095c093153e297c5538a7b0f1a2ab2091c007033d0406183892481f3076c54b40f7897e0ed206ec1550589032e11782b524e102ee05d8216819309dc35c8530814f56fca2781e9071d028638a86bd289253d41bf409d863a0e8204dc6350c6e16e42dd854701960bf2046c3c101f20142031c24d06b900863328ed300423b32024cf4b0572419a023c17909990106818914b02fe39d201ec6c105b100e60b68017868e005c0058041099e00e401e8991131e260c4c3814924b900f60058055007a274c4d0838d1b1900f601e899f132a35c44af8cb3181100f68f6869f0e4e26d444489ce807301040cb801704d2002c1a68347001e0d3c0d181a5031200e431783eb2836561c0e28cef06060c14674802908720db448e85d10bb2158c0288373101607d40d7924104ea3264687854d003e02ea01cc055069e37b401c891d065a011c214833d007a32a2023c32d0b0201543868275098a0ba40ba8593113216cc20a80fd067e1bb201ccded0072098c233889903ba03f472f857b082a1bb2020c017001609a41a68347001e010403181c51ae237b42f981dd01fa15ec8ed80490eca27444b786bd08ba09b402389c680c706940d1834f001e0d1c1a6801700162474134818900c602341968b2504990236896917722ca3fac791915102020354a588f8080c71c34031917722ca0a748834063865a0faca0d9587005207cc0f58b390c2636f2020c01704d2002c1a68347001e0d3c0d1804100aa35c46f680fd03ba17cc0a491db0ece1d9437e86bd009226444e8896f18760dfc11c91f0809306ec345404184d2561c0e98121099a060a00dc0d115a1005e14d834d068e003c1a7801b26fe02840208017003a015407b81fd055a0b948ba401780820284217834700364dfc0cb84cf05360d34007834f034606940c4858102ea029c0288017107e36f41bd80f700c633ec0098595043d005e1a6813b0b024dfc2fd834f002e) (ReplayFast.packedGroup 6 0xf642fd80bf058e1d44224409d87a63844029928f012d01fe075805300fe04f426c802081370bfc07c404ba23e45540fd9171223e45bc22e913f22aa2b0c073804b02510246029800507c63be40b58317080901be5aa819d00a5007e00f8053013a01bc04d808480df0274037801f00a6026c0488de2813b026c07e8347208a01bc00f805322ee08040c7948f1e1e4f8c2a4409b800201ba048d48f16a902169f1809680df01cc00f8053036637b404885f30366014c4b7874d126d007e192806f0016005400f805480df002c13481b3062237b200fc00b1bda01bc0058d710136007c1a8800b00de02146b882f1216a4bfc4c88421082e460a04dc2690be6002c0d988670716002c0df945512b901be00581b300de09a2042c00b036609a40df84cf00df01bc4d08441133d01be00f81b300de274c4b6832b213101be03789b906a20b6c0ef86bf010a133485140858efa06e4143812f138e0454183406f9afe219c4b1405380a6286c0428a0900de03ec4f491db0eca1af404d808500a6286c04e806f00a628244f491db0eca1af407d812f14a209b452b409d874201bc0428053141227a48ed87670dfa4b34138409b83720dfc52b40998a561c4a042c053010a5674514408580de014c52b85eb05e6286c1468085018607dc4f4408580de0e840298a57062e4ec43b386fd04e2014c94492cc80a70214029806f0c0a285c2f582f300de0de4008857b0131021602981eb00dd014e042959d010a014c2188a250742026c0c183d325fe132c021936128fa1a4c1d2409b80de19ec0f4405381360274042806f00a6028204dc06f013607ac509409b813a026c03740a19442284c521806f26f227cc93787710c9617ac9c489de813b0214ace80f481331a2c0f4408580de02142f9809d0c6a1d7c8df809903d215c40599276813b01bc04e8084813707441d040998136021404c8a1303d201bc04e8d7e813701bc042827107424ddc3af91bf0ece1c0404d822b046a0bac05e81e90b1a546c9718a2c813701bc04283a126ee1d7c8df81e924ee546caf7409980de02141d093770ebe46fc04c4085810a02bc1d04085870a01bc2b881e880df01bc042959d140d021650c8085145e026c3b987150d8229542c0801514b20a142f782df289214ac97d8a4f04e214b41ad8a53147e164ca8785b303b2035c16a8235066a27e204dca590133182cabc81e8810b296450c860b04e202144fc8335276a1dd437e89e707424a340f440858742279c2be822b0b2a005413293792a0a08d41ed93b71432295450382df015202bc0428a4f0afe17dc286824901420d7c1e38330810b02a40e0851f0682395a035c1d924061c0c295806a810317ac2f9838480f30914389400582c60012037ce0514b101a621a818c807f062401f4037806e103a02fc18906cd01762c082c880b70f3c18b8171013612da02cd375035a1d7c3b8871707fa18ea029cd7f03d101362c6875a809305a40344045825e072c1be85f700a6155c149843503c6044200ac34500920164022801505e20054022808705020cec8f08099069e01cca478454808b09fc140805b00f216b41a78ea300de053c0268049002a026413e83a10bd242c404a8045008e123499891e10c5a071a02dc04900b3026413e805f074101260268015013209f4140834f00b235bc9f48305009101660268103002a026413e834f0336067c099848b099e01bc178947b0b5a0f141b783eb0093011c85190b100924afc0e681ab06c901360268099037e0c0c02d927d02f2016202dc099037e0c142b1855b060617642e8804d002a506c9d3862f00e609f413f834f2aba037402285e9033a066c09d8309008d016604c81bf28360c0c14b83050462005410e85d9009a0ddc13e891d00e60b3402a835f04c20554204858f0c761dc4325891d02de476c095404d813206fc0848099002a06fc13e941b0cfa16b409080870182011c22b937d00620f5c1aa83030bb24b1c1cb401581320054ace81be802b567413e8099123a040c2d6859d0b620d2c13f826f0366013402c90c3028635dc6f680c50bb2149400a83910482273202cc27d01322474140834f023e01bc19d95b708ae435c858832f2c4901360d985fb265605e4a8181bd065a03148f74049809a012202bc2f3018901360d7838480932ffc1c2404584ea0b04039402d832e4eea00fc017037d00668ba8f7f02fa4132004c14d21a1001602280ad0419000e11d8005102a08ec1258019000a06649f180ab0006016c0269385027e007c8c88dcb22ca45447468f81090e123c07f800922ee441c15f9504803f0014055938527c6007c9aa8de3046d007e00280ab270a08ec12f824b003206649f1802d00560094086810f01a65514938808101de07bc30981ed016208bc0099504803308ec002819927c602ac02d931b004a55148438e53202a007c1a090a48013015c02c805d04720a82002c0ab03260134863801921a208ec076825b210e03341258009000a015c02e805b010a083c0a981d50762436485f82770d6619e4373941506d20a6c27a811b009102160558193009a431c00c90d1047603b412d90870496015c02e805b212a05040438085045a482c90d850f21b2186406441418156064c02690c70032434411d80ed04b6033402b805d00b6421c125814103ce0844105922521b2)) (q (ReplayFast.packedGroup 6 0x11e4df8d93062e05b404f93b10ebe1c5c97f85eb111600fc17f8045851a3c4c0fb801a807f57245db403d8c5a01d2011cd9300460c5c54b402380462f041468a96807700a401083df001500de01487b5063e0c4c5f6402b805600a4ace803180020082015c0e5005300a44e9803100a600dc018803b00aa00a44e989cf0bfe014c4cf858d24861dd4380802b123a4db4997402b8052274c4e785ff133e163492187750e0200ec015822b046a0bac05e92e3131d00ee018803c806f0cdc4b64031805237b401489cf0052274c4b6860b006226ac0e989b7133e0f3cabc8775006e00ec141891c807700a44cf896d13a6189c49a824b2c0a27140c081c2806f00a44e980550d3e263a018c02912da015424f80310ee61c54422803a806300a44e9951b133d00ae6f68029805606fc018892900520c6c01d4029805600c4494857b012617ac01489610d16264a018c02b037e00a402a8031248e4bd42c7891d26f201cc040899d124e476c3b2895f0e2a0d6a018c031005606fcace808080631dc432593890ee2192c018402b805600dc01481bb007e55e46b8403f83661dc402b81ac806f00ac2578037007b135c0104037806e00eeace8072806f00ac014803706160c6c9418011020222046044037805600a40dd85f3267a4e1c2588189002a11a46bf80590b0a163c48e807d03b2257c493899d05be00f2015c02b006e074c4b1959d00e626d449591db06361d9435e871504da0dfca2489b10372026201bc0290366015c0ee857b1ae2163446781608057015401480530056258c01b81b3152a06ec31f877111b6077201bc0110052014c2bd803700e6476ca608769123a19342ca822b046625748f6895e806f00a405c8e6112d500ae0148053273e1dc48ea802b036600dc0399379123a099c232803b1266272412b899c807705240ca8028806f00a4029939f0ee2192c2f991db00634bf4080402b80520bfc9f38932805327442f5802b139a00a449b93890eca1af40188613006e01cc1c680d904e500de17985fb0aa20c8c0c8403180aa022c4d64029805627344e885eb005226e400a801f036606fcadb89372cce4e2411281730ebe014c8fa896f05ee052c19682ad07e651dc02880cd011100ae4e886010a1e00a44dc89370af600ac4e396250dc201cc2fd8055008e0d6440e834904f226b2015c02b024a1d9c1c6801f0afe143c00a8031123a08ac91b873124e100c601489370af626e41119535134100ae49b857b13a217ac01489b900624de448e9233044600aa018c9370af627442f58029137206cc11284fd00571d9c43a89a0805300ac02a801513a217ac265899126d61d943b487150c9a00c40df89ad093e46dc29584db082a397c9a38028806300c40ee80310366007c4b789d10056132c4c8936b0ebe15e42f5874d00a60be492489cd078e0d8c4d0403193a200ac02a84cb13224dac3b287150ece1ce437e8579086224dc0188037138e00ec4b78535289227340638072806f1b84039828f0646084c2fe84f8806300ac02a89d10062128c49b84cb13224dac3b286bd0ece1bf42bc85eb0f6e14ac30c803b138e589423289a100e60e348f883e101e6070415580a506c20a2c1448036807715fc47793008063274401584cb13224dac3b287150af217ac018852b2a0e187c16d896f108a01cc147832308ca061493d80792c4900c6a838348805300a4039402b93a217ac4d0805500560f4c1c58990805700ac21b84c68057019c0df4029908a25ba009c5390a6e0142006d199001a133467383d907ae0084123801f00d200c425f85690026068403780eb01aa01141a794210c29003601092ff034206241ed8045233201bc0558feb209e465c0828147001a4644a08846d0d0600fc3478f8102ca115c8c6400da32e03ac1ed932d231a0d3c0d181ff00be00a41a980d504ba092c37586dd0d4e00341fa802b042a09da006d197265a46341d3803b115a039c006806d233a0d349f9814480bf555c1cc94cd0b02164c2d940458042005c037402b83ea081c046919c804300ac010938500be014c0228047010a378a022d0d5005700840158347057500ae010804502a20b749b09279003e028c1a7938500a604f409b802b021a51dc0f7826300c624740b18e02808b017c31785dd003e021c0228d4e810f18bc02f80b11146349a03ac4cd024d01162fd928f02ee047c231804508c100860378087003e017c03a8021251e05dc08f815d218649f4166804587e21332010c07500de4d84043801f00be014c1a6802101d60dd49f1869321860b042ec927d099a01140eb4087810e014c037802101d60dd4349843b09fe4f4c065408780ea4a0c0298095004201fc91a4075868e01ba02fd543014201bc02f80a100a604fc04b405f83520f6405083ad003e02fc2fd8075013a15842b6862d00a651dc12c80151db2059c2499385010e2124015813103de4a4c02f40a180ea02741ec81a90c5a014c9b0834f24f255141d69519003e03dc15280bf014206d4a3b848f270a021c01581ef03f2058c96d8e8d1f0212446b8817b017502861ec9545277a0084029407587b2028403a805304d6142405b40758ada01d491180a1089e085c03740a18c5a0eb4096801e813b48b404e408783520f6401893850ada4c6c09b92b9010e028403ac01f05a601d408b40a187a6) (ReplayFast.packedGroup 6 0xa400d83470002001c18080110006002c0028017004e00340b6800f03460d34004401180160014015801c801b000c003800500164efc00b80270bf60d341c390c280170014001879b00860c3a002c0050042001c008800d0afe002c25e84d6802300140298001000e0c0400184270032071410d400d800600143cd800726c20d34664400b802a000c3cd802100020c04005805f007a073c2ca8593005a33ec011400b80061e6c0108001069a430c2ef801100b9001601080530002001c18085fb0006015c9df80f1000a086cb33833700320fe434992e109b1001600a800100ae54fc012935501e24fac003830100a60f8c1658004800f002c018400180260004003801b0ada000c1a690c30bca0034263801e801b004c0008003000e006c1a6875d001a0054019801d26c20944664802f034e4a3c075956513c6008a017c01b069a000c0098001000e00cc00e93611992094426690c30bb20b043ae800d002a158c2ad815f059a140c01785b300e24fb495d80908067004c00d802ba512007a011c00304c6024200fc06709ad004e00d800d0006008400581a3002e003cace816d04320d341a38009834200ec01980130012152200dc0430006378c1878020801b03c49a44003800600840218003007e008400680118996135a006c003007e339403f8053270a00841c4844f1332001c1a6802b01b64d840ab928f069e19bc01e800d1e2a001417383e30046062a006c03f08ae007c08e8053270a0aa44cc83ab156617ec01084470b32003424481e105de0a4443e93f9083e2b14131800505ce04d40f9400d80a6266400f829b116e326c0f88005009602d4047821b0136599a001c003069a00340058003055e056402a803f2b3a0bb400d819d29120fb40fe84cd079602c2006c00b00060abc15c82b702b200fc02a844f0bf6174c22b85af002a0bb4006819d033e52242479477002254342cc808305a223fa008ced9078a339c0748138801b002c001959d00aa0bb400a82b90bf600fc22b85af055e0adc0ac82db07961334673804f0ada0fa40db851703b216ac3ff819d29120be400680610406599c01b867b0e460b5a006c08f00c1000e02a8003001e00fc227800d006a055c00880130016567401c8017002a0a6c023804100920026b338037008a37e424f800917e501267f0904506424572023c003002e003c02a800b002a550c0ed804f07b21854a10840a806b0d1c0014013868e005c049800b2b3a0694007801505360624047807b034200346828013099a339c42081a9299a3b62009d32d0b2a160401a81390b66004c8da4035aaae19fc1e581a903ea079c023845d0082087c822804922b9004602a8003001e3582004c317063e2a42001c11927d600240268055022623fc18593b10ed21a540c3804d0012002cace803f00aa113c00d88ff06164ec43b4864d002a0af45768119006a004425084a300060fbc84388ab20cd004647f800b057a567400a829b007e420c84884e120c6038c8598239002221c422b82e104962c746ae400980165674026801b0232015400a803f089e016412580cd033a0d44a44814f020e0af4159845727d621f4004924901be15b40db81e500a20e6c9f5801500060fbc02d9087028a4c3a02dc4a302150026005801500b20d4415e8055033a00fc22b811927d621f41598107029e522406780cd0496113c2fd84cd000600246a78209077e08a40f281b6801300541e58051212a421c547839b040a002498740598016567402a80e12165013608c80550016567400a803f0bf6047c08e845700ca018c0348059019a033c0ce835129120c2c15e85af067e18dc3b3804d00b6004c053404d98222fac54c860b0099016e312850518a232246478adf00b61624112942f0361016602c840480d300541a8830b1926303c3bc8adc80cb2f4c02a800b002a06741a88ba729120c2c5ea8d7f0b1a00445dc875b0bfa0fb2031c06300ca304493787710c964f1454c4065873e14142bd8ade80c7324c607858f044e023c36a40599676141457c4055808601a403b403f807e0154337801700b213445a5803e80b3015401f866f001e00cc0d0405580ae010c02a403f807e0164032403f807e019400b806925120d1c0314069a512019e00b84d080cb00fc2128020807f01949c2803f00a501960198065024632b2032c01700ee00cca4481a080c70e54748817f20a9017e015801f0bf609449de848d02b6135a02cccad000e0156019819e809f047406f404788ba2e3c5c68b9505322e5a022c313062e05d201fc0331b99008e30c808e8037015419c8053008e26fc00f8d93173617ac01f857925fa300c3af8045188e0f2400d836305f2008a022c9bf1b2617ac01f8c03008a2f1a01fc05f137e016418b93b10ebe1c5c17f804f007e222a02fc0550672007c4df805905fe014c18b93b10ebe2e8c0238b9b0af20be402389bf17360f24011836301a101664df804700aa0ce42f5818325fa1d9c3af8059003e2e443218053080a2f9c1e487390af217ec00a82f91722189c54b87410f2e08845df806b246d0166023818317ee497c5f340578086008202ac18900c9011e4df8d93008e300c9448bf717ce0d5c6bf404f937e364c18b8bdd009e4ec2023c9bf1b260c5c032816d013e4bfc9d8875f0e2e47d402382fb17b9))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31017 : (runProg 6 (evenMask 217) (s31017,get4 s31017 0) p31017).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3931 := (m.poolC true [38] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4075 := (m.poolC true [14, 37] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4123 := (m.poolC true [21, 22] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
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
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6181 := (m.poolC false [10, 18] [48] 0 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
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
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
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
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  intro h16 h46 h47 h56 h64 h77 h78 h86 h91 h95 h96 h103 h106 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u128 (R u120 (R u96 Z3299 96) 120) 128)
  have u126 := (R u128 (R u120 (R u96 Z3305 96) 120) 128)
  have u112 := (R u128 (R u120 (R u96 Z3310 96) 120) 128)
  have good : Claims4 f s31017 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4170 u86 86),(R Z7290 u47 47),(R u1 Z4 1)⟩,⟨(R u4 Z984 4),(R Z4941 u103 103),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1972,(R (R Z5570 u112 112) u126 126),Z1972,Z1972⟩,⟨(R u57 Z3001 57),(R Z6715 u77 77),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z169 68),Z4390,(R Z7428 u16 16),(R u68 Z169 68)⟩,⟨(R u120 (R u96 Z1228 96) 120),(R (R Z5094 u86 86) u91 91),(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨Z2225,(R (R Z5846 u112 112) u127 127),Z2225,Z2225⟩,⟨Z3422,Z6843,Z3422,Z3422⟩⟩,⟨⟨(R u1 Z389 1),(R Z4708 u127 127),(R Z7527 u46 46),(R u1 Z389 1)⟩,⟨(R Z1495 u95 95),(R Z5224 u103 103),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2601,Z6202,Z2601,Z2601⟩,⟨Z3684,Z6985,Z3684,Z3684⟩⟩,⟨⟨Z669,(R (R Z4825 u78 78) u127 127),(R Z7751 u47 47),Z669⟩,⟨Z1765,(R (R Z5402 u112 112) u127 127),Z1765,Z1765⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6442,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,⟨(R Z3976 u78 78),(R (R Z7142 u47 47) u95 95),(R Z3976 u78 78),(R Z3976 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4200,(R (R Z7328 u46 46) u77 77),(R u65 Z26 65)⟩,⟨Z1023,Z4971,Z1023,Z1023⟩,⟨(R (R Z2078 u103 103) u112 112),(R Z5678 u126 126),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R Z3077 u64 64),(R Z6744 u46 46),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z228,(R Z4506 u126 126),(R Z7448 u16 16),Z228⟩,⟨Z1302,(R Z5129 u86 86),Z1302,Z1302⟩,⟨Z2259,Z5978,Z2259,Z2259⟩,⟨Z3500,Z6896,Z3500,Z3500⟩⟩,⟨⟨(R Z487 u78 78),(R (R (R Z4753 u78 78) u86 86) u91 91),Z7591,(R Z487 u78 78)⟩,⟨(R Z1521 u32 32),(R Z5278 u112 112),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨Z2659,(R Z6274 u77 77),Z2659,Z2659⟩,⟨Z3741,(R Z7024 u47 47),Z3741,Z3741⟩⟩,⟨⟨(R (R Z757 u77 77) u95 95),(R (R (R Z4858 u78 78) u103 103) u127 127),Z7801,(R (R Z757 u77 77) u95 95)⟩,⟨(R u4 Z1827 4),(R (R Z5455 u91 91) u103 103),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u120 Z2897 120),Z6502,(R u120 Z2897 120),(R u120 Z2897 120)⟩,⟨(R Z4016 u78 78),(R (R Z7193 u16 16) u95 95),(R Z4016 u78 78),(R Z4016 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4290,(R Z7357 u77 77),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1097,(R Z5029 u112 112),Z1097,Z1097⟩,⟨(R u106 Z2164 106),(R (R Z5732 u103 103) u112 112),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z6779 u16 16),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z291,(R (R Z4551 u103 103) u127 127),(R Z7466 u16 16),Z291⟩,⟨Z1335,(R (R Z5164 u86 86) u127 127),Z1335,Z1335⟩,⟨Z2332,Z6050,Z2332,Z2332⟩,⟨Z3575,(R Z6921 u77 77),Z3575,Z3575⟩⟩,⟨⟨Z546,(R (R Z4782 u78 78) u126 126),Z7644,Z546⟩,⟨(R u128 (R u96 Z1645 96) 128),(R (R Z5316 u91 91) u103 103),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R u53 Z2721 53),(R Z6318 u16 16),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3801,(R Z7072 u16 16),Z3801,Z3801⟩⟩,⟨⟨Z882,(R (R (R Z4887 u78 78) u112 112) u126 126),Z882,Z882⟩,⟨(R u68 Z1863 68),(R (R Z5489 u91 91) u112 112),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u57 Z2922 57),(R Z6570 u95 95),(R u57 Z2922 57),(R u57 Z2922 57)⟩,⟨Z4060,(R Z7224 u47 47),Z4060,Z4060⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4340 u91 91),(R (R Z7402 u16 16) u95 95),(R u4 Z152 4)⟩,⟨Z1174,(R (R Z5070 u86 86) u124 124),Z1174,Z1174⟩,⟨(R u106 Z2185 106),(R Z5804 u124 124),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z3375,(R Z6803 u47 47),Z3375,Z3375⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4666 u112 112) u126 126),Z7501,(R u4 Z341 4)⟩,⟨Z1404,(R (R (R Z5192 u86 86) u126 126) u127 127),Z1404,Z1404⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6138,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3625,Z6949,Z3625,Z3625⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4804 u78 78) u91 91),(R Z7699 u95 95),(R u68 Z592 68)⟩,⟨Z1718,(R (R Z5366 u103 103) u112 112),Z1718,Z1718⟩,⟨(R u117 Z2744 117),Z6382,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3874,Z7113,Z3874,Z3874⟩⟩,⟨⟨Z941,(R (R Z4914 u86 86) u112 112),Z941,Z941⟩,⟨(R Z1945 u46 46),(R Z5530 u126 126),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2942 121),(R Z6642 u47 47),(R u121 Z2942 121),(R u121 Z2942 121)⟩,⟨(R Z4122 u86 86),(R Z7254 u47 47),(R Z4122 u86 86),(R Z4122 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4182 u86 86) u126 126),(R (R Z7297 u16 16) u77 77),(R u1 Z11 1)⟩,⟨(R u4 Z990 4),(R Z4951 u127 127),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1976,(R Z5578 u124 124),Z1976,Z1976⟩,⟨(R u57 Z3011 57),Z6719,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4412 u124 124),(R Z7434 u16 16),(R u68 Z173 68)⟩,⟨(R u57 Z1244 57),(R (R (R Z5100 u86 86) u91 91) u126 126),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2232,(R Z5856 u127 127),Z2232,Z2232⟩,⟨Z3428,(R Z6851 u95 95),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4730 u126 126) u127 127),(R (R Z7561 u46 46) u47 47),(R u65 Z421 65)⟩,⟨(R (R Z1499 u77 77) u95 95),Z5229,(R (R Z1499 u77 77) u95 95),(R (R Z1499 u77 77) u95 95)⟩,⟨Z2609,(R Z6220 u46 46),Z2609,Z2609⟩,⟨Z3719,Z6995,Z3719,Z3719⟩⟩,⟨⟨Z705,(R (R Z4842 u78 78) u112 112),(R Z7764 u46 46),Z705⟩,⟨Z1789,(R (R Z5416 u124 124) u127 127),Z1789,Z1789⟩,⟨(R u53 Z2818 53),Z6456,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨(R Z3982 u78 78),(R Z7176 u77 77),(R Z3982 u78 78),(R Z3982 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4230,(R Z7335 u77 77),(R u65 Z30 65)⟩,⟨(R u117 Z1062 117),(R Z4978 u127 127),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u57 Z2099 57),(R (R Z5705 u124 124) u126 126),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6752,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z248,(R Z4518 u103 103),(R (R Z7453 u16 16) u95 95),Z248⟩,⟨Z1313,(R (R Z5135 u86 86) u124 124),Z1313,Z1313⟩,⟨(R u106 Z2270 106),(R Z5994 u95 95),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3527,Z6903,Z3527,Z3527⟩⟩,⟨⟨Z515,(R (R Z4759 u78 78) u86 86),(R Z7599 u95 95),Z515⟩,⟨Z1565,(R Z5289 u124 124),Z1565,Z1565⟩,⟨Z2665,(R Z6286 u77 77),Z2665,Z2665⟩,⟨Z3761,Z7043,Z3761,Z3761⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4873 u78 78) u124 124),(R Z7824 u47 47),(R u1 Z814 1)⟩,⟨(R u4 Z1834 4),(R (R (R Z5462 u91 91) u103 103) u126 126),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u120 Z2901 120),(R Z6522 u47 47),(R u120 Z2901 120),(R u120 Z2901 120)⟩,⟨(R Z4032 u78 78),(R (R Z7198 u16 16) u46 46),(R Z4032 u78 78),(R Z4032 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4306 u126 126),(R (R Z7364 u77 77) u95 95),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1102,(R Z5037 u112 112),Z1102,Z1102⟩,⟨(R u106 Z2171 106),(R (R Z5740 u103 103) u124 124),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3327,(R Z6783 u16 16),Z3327,Z3327⟩⟩,⟨⟨Z304,Z4600,(R Z7474 u16 16),Z304⟩,⟨Z1339,(R (R Z5172 u86 86) u112 112),Z1339,Z1339⟩,⟨(R Z2347 u77 77),(R Z6066 u95 95),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3585,(R Z6927 u77 77),Z3585,Z3585⟩⟩,⟨⟨(R u4 Z560 4),(R Z4787 u78 78),(R Z7648 u46 46),(R u4 Z560 4)⟩,⟨(R u96 Z1649 96),(R (R Z5325 u91 91) u126 126),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u53 Z2726 53),(R (R Z6334 u16 16) u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3830,(R (R Z7078 u16 16) u46 46),Z3830,Z3830⟩⟩,⟨⟨Z892,(R (R Z4895 u78 78) u124 124),Z892,Z892⟩,⟨(R u53 Z1874 53),(R (R Z5496 u91 91) u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u121 Z2930 121),(R (R Z6588 u46 46) u95 95),(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨Z4068,Z7230,Z4068,Z4068⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4360 u91 91) u124 124),(R Z7409 u16 16),(R u4 Z156 4)⟩,⟨(R Z1179 u95 95),(R Z5076 u86 86),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2189,(R (R Z5815 u124 124) u127 127),Z2189,Z2189⟩,⟨Z3382,(R Z6814 u46 46),Z3382,Z3382⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4671 u112 112) u127 127),(R Z7508 u46 46),(R u68 Z361 68)⟩,⟨(R Z1419 u32 32),(R Z5206 u126 126),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6158 u47 47),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3637,Z6961,Z3637,Z3637⟩⟩,⟨⟨Z605,(R (R Z4808 u78 78) u91 91),(R Z7723 u46 46),Z605⟩,⟨(R Z1736 u42 42),(R Z5383 u112 112),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u117 Z2749 117),Z6394,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3878,(R Z7124 u46 46),Z3878,Z3878⟩⟩,⟨⟨Z956,(R (R Z4920 u86 86) u127 127),Z956,Z956⟩,⟨Z1954,(R Z5537 u103 103),Z1954,Z1954⟩,⟨Z2946,(R Z6662 u47 47),Z2946,Z2946⟩,⟨(R Z4128 u86 86),(R (R Z7261 u46 46) u95 95),(R Z4128 u86 86),(R Z4128 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4187 u86 86) u127 127),(R (R Z7302 u16 16) u77 77),(R u1 Z15 1)⟩,⟨(R u68 Z1006 68),(R Z4957 u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1999 u47 47),(R (R Z5585 u124 124) u127 127),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u57 Z3015 57),Z6724,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4420 u127 127),(R Z7439 u16 16),(R u1 Z180 1)⟩,⟨(R u121 Z1270 121),(R Z5106 u86 86),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2236,(R (R Z5868 u126 126) u127 127),Z2236,Z2236⟩,⟨Z3445,(R (R Z6878 u46 46) u47 47),Z3445,Z3445⟩⟩,⟨⟨(R Z436 u77 77),(R Z4737 u78 78),(R Z7575 u47 47),(R Z436 u77 77)⟩,⟨Z1507,Z5249,Z1507,Z1507⟩,⟨Z2623,(R (R Z6234 u16 16) u77 77),Z2623,Z2623⟩,⟨Z3729,Z6999,Z3729,Z3729⟩⟩,⟨⟨Z722,(R (R Z4848 u78 78) u127 127),(R (R Z7779 u47 47) u95 95),Z722⟩,⟨(R Z1813 u103 103),(R (R Z5424 u91 91) u112 112),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2822 53),Z6470,(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨(R Z3988 u78 78),(R Z7183 u77 77),(R Z3988 u78 78),(R Z3988 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4252 u127 127),(R (R Z7340 u47 47) u77 77),(R u65 Z34 65)⟩,⟨(R u117 Z1069 117),(R Z5001 u127 127),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5719 u103 103),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6761 u47 47),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z254,(R (R Z4528 u103 103) u112 112),(R (R (R Z7457 u16 16) u46 46) u95 95),Z254⟩,⟨Z1319,(R (R (R Z5141 u86 86) u103 103) u112 112),Z1319,Z1319⟩,⟨Z2313,Z6010,Z2313,Z2313⟩,⟨Z3546,(R Z6908 u95 95),Z3546,Z3546⟩⟩,⟨⟨Z523,(R (R Z4763 u78 78) u86 86),Z7633,Z523⟩,⟨Z1569,(R (R Z5296 u112 112) u126 126),Z1569,Z1569⟩,⟨(R Z2691 u56 56),(R Z6302 u16 16),(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3778,(R Z7057 u77 77),Z3778,Z3778⟩⟩,⟨⟨(R u65 Z849 65),(R Z4877 u78 78),(R (R Z7837 u46 46) u47 47),(R u65 Z849 65)⟩,⟨(R u68 Z1848 68),(R (R Z5478 u91 91) u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u128 (R u120 Z2905 120) 128),Z6538,(R u128 (R u120 Z2905 120) 128),(R u128 (R u120 Z2905 120) 128)⟩,⟨(R (R Z4043 u78 78) u126 126),Z7204,(R (R Z4043 u78 78) u126 126),(R (R Z4043 u78 78) u126 126)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4314 u91 91),(R (R Z7368 u77 77) u95 95),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1137,(R Z5046 u127 127),Z1137,Z1137⟩,⟨(R u106 Z2176 106),(R (R (R Z5751 u103 103) u124 124) u127 127),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3351,(R (R Z6789 u16 16) u46 46),Z3351,Z3351⟩⟩,⟨⟨Z328,(R Z4616 u126 126),(R (R Z7480 u16 16) u47 47),Z328⟩,⟨Z1349,(R (R (R Z5177 u86 86) u112 112) u127 127),Z1349,Z1349⟩,⟨(R (R (R Z2448 u103 103) u112 112) u127 127),(R Z6088 u46 46),(R (R (R Z2448 u103 103) u112 112) u127 127),(R (R (R Z2448 u103 103) u112 112) u127 127)⟩,⟨Z3594,(R Z6934 u16 16),Z3594,Z3594⟩⟩,⟨⟨(R u68 Z577 68),(R Z4793 u78 78),(R (R Z7657 u47 47) u95 95),(R u68 Z577 68)⟩,⟨(R u96 (R Z1653 u95 95) 96),(R Z5337 u124 124),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R u53 Z2736 53),(R Z6342 u16 16),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3854,Z7085,Z3854,Z3854⟩⟩,⟨⟨(R Z913 u86 86),(R (R (R Z4902 u78 78) u124 124) u127 127),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u117 Z1903 117),(R (R Z5502 u91 91) u127 127),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2934 121),Z6610,(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨(R Z4080 u103 103),Z7238,(R Z4080 u103 103),(R Z4080 u103 103)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4366 u91 91) u127 127),(R (R Z7414 u16 16) u95 95),(R u68 Z161 68)⟩,⟨(R Z1203 u32 32),(R Z5082 u86 86),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2212 u47 47),(R (R Z5822 u112 112) u127 127),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3388,Z6824,Z3388,Z3388⟩⟩,⟨⟨(R u68 Z371 68),(R Z4683 u124 124),(R Z7513 u95 95),(R u68 Z371 68)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5213 u91 91),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2560,(R Z6174 u16 16),Z2560,Z2560⟩,⟨Z3645,Z6971,Z3645,Z3645⟩⟩,⟨⟨Z609,(R Z4814 u78 78),(R Z7735 u95 95),Z609⟩,⟨(R u106 Z1743 106),(R Z5390 u112 112),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2753,(R Z6414 u95 95),Z2753,Z2753⟩,⟨Z3882,Z7131,Z3882,Z3882⟩⟩,⟨⟨(R Z968 u91 91),(R Z4926 u103 103),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1961,(R Z5556 u124 124),Z1961,Z1961⟩,⟨(R u57 Z2951 57),(R Z6678 u47 47),(R u57 Z2951 57),(R u57 Z2951 57)⟩,⟨(R Z4142 u86 86),Z7272,(R Z4142 u86 86),(R Z4142 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4195 u91 91),(R Z7310 u77 77),(R u65 Z21 65)⟩,⟨(R u68 Z1013 68),(R (R Z4964 u91 91) u126 126),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2045,(R (R Z5661 u103 103) u126 126),Z2045,Z2045⟩,⟨Z3072,Z6734,Z3072,Z3072⟩⟩,⟨⟨(R u65 Z208 65),Z4490,(R (R Z7444 u16 16) u95 95),(R u65 Z208 65)⟩,⟨(R Z1282 u91 91),(R (R Z5112 u86 86) u124 124),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2240,Z5962,Z2240,Z2240⟩,⟨Z3489,Z6891,Z3489,Z3489⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4749 u78 78) u126 126),Z7582,(R Z462 u42 42)⟩,⟨Z1517,(R Z5263 u103 103),Z1517,Z1517⟩,⟨Z2647,(R (R Z6260 u77 77) u95 95),Z2647,Z2647⟩,⟨Z3735,(R (R Z7006 u47 47) u95 95),Z3735,Z3735⟩⟩,⟨⟨Z749,(R (R Z4853 u78 78) u103 103),(R (R (R Z7791 u46 46) u47 47) u95 95),Z749⟩,⟨(R Z1817 u103 103),(R Z5445 u91 91),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u128 (R u120 Z2890 120) 128),(R Z6482 u47 47),(R u128 (R u120 Z2890 120) 128),(R u128 (R u120 Z2890 120) 128)⟩,⟨(R Z3995 u78 78),(R Z7189 u16 16),(R Z3995 u78 78),(R Z3995 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4270 u103 103),(R (R Z7349 u46 46) u77 77),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1088,(R (R Z5010 u103 103) u126 126),Z1088,Z1088⟩,⟨(R u121 Z2123 121),(R (R Z5724 u103 103) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3183 u46 46),(R Z6769 u77 77),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R (R Z4544 u103 103) u124 124),(R Z7462 u16 16),(R (R Z279 u78 78) u86 86)⟩,⟨Z1328,(R (R Z5158 u86 86) u112 112),Z1328,Z1328⟩,⟨(R Z2320 u46 46),(R Z6020 u47 47),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3551,(R Z6914 u47 47),Z3551,Z3551⟩⟩,⟨⟨Z541,(R Z4768 u78 78),Z7637,Z541⟩,⟨Z1573,(R (R Z5310 u124 124) u126 126),Z1573,Z1573⟩,⟨(R u120 Z2699 120),(R Z6310 u16 16),(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3789,(R Z7068 u16 16),Z3789,Z3789⟩⟩,⟨⟨Z864,(R (R Z4882 u78 78) u127 127),Z864,Z864⟩,⟨(R u68 Z1857 68),(R (R Z5485 u91 91) u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u57 Z2917 57),(R Z6556 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨(R (R Z4048 u78 78) u127 127),Z7219,(R (R Z4048 u78 78) u127 127),(R (R Z4048 u78 78) u127 127)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4326 u91 91) u103 103),(R Z7398 u16 16),(R u4 Z145 4)⟩,⟨Z1158,(R (R Z5056 u126 126) u127 127),Z1158,Z1158⟩,⟨(R u106 Z2181 106),(R Z5794 u126 126),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3357,Z6796,Z3357,Z3357⟩⟩,⟨⟨(R Z333 u103 103),(R Z4638 u124 124),(R (R Z7486 u16 16) u47 47),(R Z333 u103 103)⟩,⟨Z1365,(R (R Z5185 u86 86) u126 126),Z1365,Z1365⟩,⟨(R (R (R Z2452 u103 103) u112 112) u127 127),(R Z6110 u16 16),(R (R (R Z2452 u103 103) u112 112) u127 127),(R (R (R Z2452 u103 103) u112 112) u127 127)⟩,⟨Z3610,(R Z6940 u16 16),Z3610,Z3610⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4798 u78 78) u127 127),Z7692,(R u68 Z586 68)⟩,⟨(R u65 Z1689 65),(R Z5360 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2740 117),Z6362,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3861,(R Z7098 u95 95),Z3861,Z3861⟩⟩,⟨⟨Z917,(R (R Z4906 u86 86) u91 91),Z917,Z917⟩,⟨(R u117 Z1917 117),(R Z5521 u103 103),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u121 Z2938 121),Z6622,(R u121 Z2938 121),(R u121 Z2938 121)⟩,⟨(R Z4112 u124 124),(R Z7248 u95 95),(R Z4112 u124 124),(R Z4112 u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4378 u103 103),(R Z7423 u16 16),(R u68 Z165 68)⟩,⟨(R (R Z1208 u32 32) u56 56),(R (R Z5088 u86 86) u91 91),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2221,(R (R Z5837 u126 126) u127 127),Z2221,Z2221⟩,⟨Z3415,(R Z6830 u95 95),Z3415,Z3415⟩⟩,⟨⟨(R u68 Z378 68),(R Z4692 u127 127),(R Z7519 u47 47),(R u68 Z378 68)⟩,⟨Z1470,(R (R Z5219 u91 91) u124 124),Z1470,Z1470⟩,⟨Z2582,Z6182,Z2582,Z2582⟩,⟨Z3672,(R Z6978 u46 46),Z3672,Z3672⟩⟩,⟨⟨Z625,(R (R Z4819 u78 78) u112 112),(R Z7739 u95 95),Z625⟩,⟨Z1750,(R Z5396 u127 127),Z1750,Z1750⟩,⟨(R u53 Z2761 53),Z6430,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3886,Z7135,Z3886,Z3886⟩⟩,⟨⟨(R u4 Z976 4),(R Z4935 u126 126),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1968,(R Z5564 u126 126),Z1968,Z1968⟩,⟨(R u121 Z2981 121),(R (R Z6692 u46 46) u47 47),(R u121 Z2981 121),(R u121 Z2981 121)⟩,⟨(R (R Z4162 u86 86) u112 112),(R Z7279 u46 46),(R (R Z4162 u86 86) u112 112),(R (R Z4162 u86 86) u112 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4171 u86 86),(R (R Z7294 u16 16) u77 77),(R u1 Z8 1)⟩,⟨(R u4 Z986 4),(R Z4945 u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1973,(R (R Z5571 u112 112) u127 127),Z1973,Z1973⟩,⟨(R u57 Z3002 57),(R Z6716 u16 16),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z170 68),(R Z4396 u112 112),(R Z7429 u16 16),(R u68 Z170 68)⟩,⟨Z1235,(R (R (R Z5095 u86 86) u91 91) u112 112),Z1235,Z1235⟩,⟨Z2226,(R (R (R Z5850 u112 112) u124 124) u126 126),Z2226,Z2226⟩,⟨Z3424,(R Z6844 u46 46),Z3424,Z3424⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4722 u124 124) u126 126),(R Z7528 u47 47),(R u1 Z392 1)⟩,⟨(R (R Z1496 u77 77) u95 95),Z5226,(R (R Z1496 u77 77) u95 95),(R (R Z1496 u77 77) u95 95)⟩,⟨Z2602,Z6206,Z2602,Z2602⟩,⟨Z3686,(R Z6992 u95 95),Z3686,Z3686⟩⟩,⟨⟨(R (R Z675 u16 16) u46 46),(R (R Z4838 u78 78) u103 103),(R Z7756 u47 47),(R (R Z675 u16 16) u46 46)⟩,⟨Z1782,(R Z5407 u127 127),Z1782,Z1782⟩,⟨(R u117 Z2785 117),Z6450,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨(R (R Z3978 u78 78) u86 86),(R (R Z7167 u46 46) u47 47),(R (R Z3978 u78 78) u86 86),(R (R Z3978 u78 78) u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4208,(R Z7332 u77 77),(R u65 Z27 65)⟩,⟨(R u53 Z1027 53),(R Z4972 u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2083,(R Z5679 u127 127),Z2083,Z2083⟩,⟨(R Z3078 u64 64),(R Z6748 u77 77),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z236,(R Z4508 u126 126),(R (R Z7449 u16 16) u46 46),Z236⟩,⟨Z1305,(R (R Z5131 u86 86) u112 112),Z1305,Z1305⟩,⟨Z2261,Z5982,Z2261,Z2261⟩,⟨Z3501,(R Z6897 u46 46),Z3501,Z3501⟩⟩,⟨⟨Z493,(R (R Z4754 u78 78) u86 86),Z7592,Z493⟩,⟨(R u96 Z1527 96),(R Z5282 u124 124),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2660,(R (R Z6278 u46 46) u77 77),Z2660,Z2660⟩,⟨Z3756,(R Z7028 u47 47),Z3756,Z3756⟩⟩,⟨⟨(R u96 Z790 96),(R Z4868 u78 78),Z7803,(R u96 Z790 96)⟩,⟨(R u4 Z1828 4),(R (R (R Z5457 u91 91) u103 103) u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u120 Z2898 120),Z6506,(R u120 Z2898 120),(R u120 Z2898 120)⟩,⟨(R Z4020 u78 78),(R Z7195 u16 16),(R Z4020 u78 78),(R Z4020 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4292,(R (R Z7358 u46 46) u77 77),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1098,(R Z5033 u124 124),Z1098,Z1098⟩,⟨(R u106 Z2166 106),(R (R (R Z5735 u103 103) u112 112) u124 124),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R Z3237 u47 47),(R Z6780 u16 16),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z301,(R (R Z4552 u103 103) u127 127),(R Z7468 u16 16),Z301⟩,⟨Z1336,(R (R Z5165 u86 86) u112 112),Z1336,Z1336⟩,⟨(R Z2344 u77 77),Z6054,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3581,(R Z6922 u77 77),Z3581,Z3581⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4783 u78 78) u127 127),Z7645,(R u4 Z548 4)⟩,⟨(R u96 Z1646 96),(R Z5319 u91 91),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u53 Z2722 53),(R Z6322 u16 16),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3803,(R (R Z7073 u16 16) u95 95),Z3803,Z3803⟩⟩,⟨⟨Z885,(R (R (R Z4888 u78 78) u112 112) u127 127),Z885,Z885⟩,⟨(R u68 Z1864 68),(R (R (R Z5491 u91 91) u112 112) u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 Z2926 57),(R Z6574 u95 95),(R u57 Z2926 57),(R u57 Z2926 57)⟩,⟨(R Z4061 u91 91),Z7227,(R Z4061 u91 91),(R Z4061 u91 91)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4343 u91 91) u112 112),(R Z7406 u16 16),(R u4 Z153 4)⟩,⟨(R Z1176 u95 95),(R (R Z5072 u86 86) u127 127),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u106 Z2186 106),(R Z5805 u126 126),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3376,Z6807,Z3376,Z3376⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4668 u112 112) u126 126),Z7502,(R u4 Z346 4)⟩,⟨Z1410,(R Z5193 u91 91),Z1410,Z1410⟩,⟨Z2507,Z6142,Z2507,Z2507⟩,⟨Z3632,(R Z6950 u95 95),Z3632,Z3632⟩⟩,⟨⟨Z595,(R (R Z4805 u78 78) u91 91),(R (R Z7701 u46 46) u95 95),Z595⟩,⟨Z1724,(R (R Z5370 u103 103) u124 124),Z1724,Z1724⟩,⟨(R u117 Z2745 117),(R Z6386 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3875,(R Z7114 u46 46),Z3875,Z3875⟩⟩,⟨⟨Z942,(R Z4915 u86 86),Z942,Z942⟩,⟨(R Z1948 u46 46),(R Z5531 u127 127),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2943 121),(R Z6644 u47 47),(R u121 Z2943 121),(R u121 Z2943 121)⟩,⟨(R Z4123 u86 86),Z7255,(R Z4123 u86 86),(R Z4123 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4183 u86 86) u126 126),(R (R (R Z7298 u16 16) u77 77) u95 95),(R u1 Z12 1)⟩,⟨(R u68 Z999 68),(R Z4952 u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1981,(R Z5579 u126 126),Z1981,Z1981⟩,⟨(R u57 Z3012 57),Z6720,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4414 u126 126),(R (R Z7435 u16 16) u95 95),(R u68 Z174 68)⟩,⟨(R u57 Z1245 57),(R (R (R Z5101 u86 86) u91 91) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2233,(R (R Z5862 u126 126) u127 127),Z2233,Z2233⟩,⟨Z3430,(R (R Z6852 u46 46) u95 95),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4732 u126 126) u127 127),Z7567,(R u65 Z422 65)⟩,⟨Z1500,(R Z5232 u124 124),Z1500,Z1500⟩,⟨Z2610,(R Z6222 u47 47),Z2610,Z2610⟩,⟨Z3725,Z6996,Z3725,Z3725⟩⟩,⟨⟨Z716,(R Z4843 u78 78),(R Z7766 u47 47),Z716⟩,⟨Z1790,(R (R Z5417 u126 126) u127 127),Z1790,Z1790⟩,⟨(R u53 Z2819 53),(R Z6458 u95 95),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨(R Z3984 u78 78),(R Z7178 u77 77),(R Z3984 u78 78),(R Z3984 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4246 u126 126),(R Z7337 u77 77),(R u65 Z31 65)⟩,⟨(R u117 Z1064 117),Z4993,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u57 Z2100 57),(R (R Z5706 u124 124) u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6754,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z249,(R Z4520 u103 103),(R (R Z7454 u16 16) u95 95),Z249⟩,⟨Z1314,(R (R Z5136 u86 86) u126 126),Z1314,Z1314⟩,⟨(R u106 Z2272 106),Z5998,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3531,Z6904,Z3531,Z3531⟩⟩,⟨⟨Z517,(R (R Z4760 u78 78) u86 86),(R (R Z7601 u46 46) u95 95),Z517⟩,⟨Z1566,(R Z5290 u126 126),Z1566,Z1566⟩,⟨Z2666,(R Z6294 u16 16),Z2666,Z2666⟩,⟨Z3762,(R Z7044 u95 95),Z3762,Z3762⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4874 u78 78) u126 126),(R (R Z7827 u46 46) u47 47),(R u65 Z840 65)⟩,⟨(R u4 Z1836 4),(R (R (R Z5463 u91 91) u103 103) u127 127),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u128 (R u120 Z2902 120) 128),(R Z6524 u47 47),(R u128 (R u120 Z2902 120) 128),(R u128 (R u120 Z2902 120) 128)⟩,⟨(R (R Z4038 u78 78) u124 124),(R (R Z7199 u16 16) u47 47),(R (R Z4038 u78 78) u124 124),(R (R Z4038 u78 78) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4308 u126 126),(R (R Z7365 u77 77) u95 95),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1129,(R (R Z5040 u112 112) u126 126),Z1129,Z1129⟩,⟨(R u106 Z2173 106),(R (R Z5741 u103 103) u126 126),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z3331,(R (R Z6784 u16 16) u95 95),Z3331,Z3331⟩⟩,⟨⟨Z306,Z4604,(R (R Z7475 u16 16) u46 46),Z306⟩,⟨Z1340,(R (R Z5173 u86 86) u112 112),Z1340,Z1340⟩,⟨(R u106 Z2379 106),Z6070,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3586,(R (R Z6928 u46 46) u77 77),Z3586,Z3586⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4788 u78 78) u103 103),(R Z7649 u47 47),(R u4 Z561 4)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R Z5326 u91 91) u127 127),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u53 Z2728 53),(R (R Z6336 u16 16) u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3833,(R (R Z7079 u16 16) u47 47),Z3833,Z3833⟩⟩,⟨⟨Z899,(R (R Z4896 u78 78) u126 126),Z899,Z899⟩,⟨(R u53 Z1877 53),(R (R Z5497 u91 91) u126 126),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u121 Z2931 121),(R (R Z6592 u47 47) u95 95),(R u121 Z2931 121),(R u121 Z2931 121)⟩,⟨Z4075,Z7231,Z4075,Z4075⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4361 u91 91) u126 126),(R Z7411 u16 16),(R u4 Z157 4)⟩,⟨(R Z1180 u95 95),(R (R Z5077 u86 86) u103 103),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2191,(R (R Z5816 u126 126) u127 127),Z2191,Z2191⟩,⟨Z3384,Z6818,Z3384,Z3384⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4672 u112 112) u127 127),(R Z7509 u47 47),(R u68 Z365 68)⟩,⟨(R Z1420 u32 32),(R Z5207 u127 127),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6160 u47 47),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3639,(R Z6962 u95 95),Z3639,Z3639⟩⟩,⟨⟨Z606,(R (R (R Z4810 u78 78) u91 91) u124 124),(R (R Z7727 u46 46) u47 47),Z606⟩,⟨(R Z1738 u42 42),(R Z5387 u124 124),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u117 Z2750 117),Z6402,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3879,Z7126,Z3879,Z3879⟩⟩,⟨⟨(R Z964 u91 91),Z4921,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1955,(R (R Z5539 u103 103) u124 124),Z1955,Z1955⟩,⟨(R u57 Z2947 57),(R Z6664 u47 47),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R Z4130 u86 86) u91 91),(R (R Z7262 u47 47) u95 95),(R (R Z4130 u86 86) u91 91),(R (R Z4130 u86 86) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4190,(R (R (R Z7303 u16 16) u46 46) u77 77),(R u1 Z17 1)⟩,⟨(R u68 Z1008 68),(R Z4958 u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z2001 u47 47),(R (R Z5586 u126 126) u127 127),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u121 Z3039 121),Z6726,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4470 u103 103),(R (R Z7440 u16 16) u46 46),(R u1 Z186 1)⟩,⟨(R u121 Z1271 121),(R (R Z5108 u86 86) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2237,(R (R (R Z5872 u124 124) u126 126) u127 127),Z2237,Z2237⟩,⟨Z3446,(R Z6886 u16 16),Z3446,Z3446⟩⟩,⟨⟨Z440,(R (R Z4740 u78 78) u103 103),Z7576,Z440⟩,⟨Z1508,(R Z5251 u112 112),Z1508,Z1508⟩,⟨Z2634,(R (R Z6236 u16 16) u77 77),Z2634,Z2634⟩,⟨Z3730,(R Z7003 u95 95),Z3730,Z3730⟩⟩,⟨⟨Z736,(R (R Z4850 u78 78) u103 103),(R (R Z7783 u46 46) u95 95),Z736⟩,⟨(R Z1814 u103 103),(R (R Z5428 u91 91) u124 124),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6474,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,⟨(R (R Z3991 u78 78) u91 91),(R (R Z7184 u46 46) u77 77),(R (R Z3991 u78 78) u91 91),(R (R Z3991 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨Z35,(R Z4254 u91 91),(R Z7341 u77 77),Z35⟩,⟨(R Z1070 u86 86),(R (R Z5005 u103 103) u112 112),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5720 u103 103),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R Z3180 u64 64),(R (R Z6764 u16 16) u77 77),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z258,(R Z4530 u103 103),(R (R (R Z7458 u16 16) u47 47) u95 95),Z258⟩,⟨Z1320,(R (R Z5142 u86 86) u103 103),Z1320,Z1320⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z6014 u46 46),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3547,Z6911,Z3547,Z3547⟩⟩,⟨⟨Z526,(R (R (R Z4765 u78 78) u86 86) u124 124),(R Z7634 u95 95),Z526⟩,⟨Z1570,(R (R Z5297 u112 112) u127 127),Z1570,Z1570⟩,⟨(R Z2692 u56 56),(R Z6304 u16 16),(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3780,(R (R Z7059 u77 77) u95 95),Z3780,Z3780⟩⟩,⟨⟨(R u65 Z851 65),(R Z4878 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1851 68),(R (R Z5479 u91 91) u126 126),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u120 Z2908 120),Z6542,(R u120 Z2908 120),(R u120 Z2908 120)⟩,⟨(R (R Z4044 u78 78) u126 126),(R Z7206 u95 95),(R (R Z4044 u78 78) u126 126),(R (R Z4044 u78 78) u126 126)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4315 u91 91),(R (R Z7384 u46 46) u77 77),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1146,(R Z5049 u126 126),Z1146,Z1146⟩,⟨(R u106 Z2177 106),(R (R (R Z5752 u103 103) u126 126) u127 127),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3352,(R (R Z6790 u16 16) u47 47),Z3352,Z3352⟩⟩,⟨⟨(R Z329 u103 103),(R Z4622 u112 112),(R Z7481 u16 16),(R Z329 u103 103)⟩,⟨Z1358,(R (R Z5180 u86 86) u124 124),Z1358,Z1358⟩,⟨(R (R Z2449 u103 103) u112 112),(R Z6092 u47 47),(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩,⟨Z3595,(R Z6935 u16 16),Z3595,Z3595⟩⟩,⟨⟨(R u68 Z580 68),(R Z4794 u78 78),(R (R Z7682 u46 46) u47 47),(R u68 Z580 68)⟩,⟨Z1659,(R Z5338 u126 126),Z1659,Z1659⟩,⟨(R u117 Z2737 117),Z6350,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3858,(R Z7086 u95 95),Z3858,Z3858⟩⟩,⟨⟨Z914,(R (R (R Z4903 u78 78) u126 126) u127 127),Z914,Z914⟩,⟨(R u117 Z1905 117),(R (R (R Z5506 u91 91) u124 124) u126 126),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2935 121),(R Z6614 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩,⟨Z4088,(R Z7239 u95 95),Z4088,Z4088⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4368 u91 91) u127 127),(R Z7418 u16 16),(R u68 Z162 68)⟩,⟨(R Z1205 u56 56),(R (R Z5085 u86 86) u124 124),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2214 u47 47),(R Z5826 u126 126),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3390,(R Z6825 u46 46),Z3390,Z3390⟩⟩,⟨⟨(R u68 Z372 68),(R Z4686 u126 126),Z7516,(R u68 Z372 68)⟩,⟨Z1447,(R Z5214 u91 91),Z1447,Z1447⟩,⟨Z2572,(R Z6176 u16 16),Z2572,Z2572⟩,⟨Z3647,Z6972,Z3647,Z3647⟩⟩,⟨⟨Z615,(R (R Z4815 u78 78) u103 103),(R Z7736 u95 95),Z615⟩,⟨Z1744,Z5391,Z1744,Z1744⟩,⟨(R u53 Z2758 53),Z6418,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3883,Z7132,Z3883,Z3883⟩⟩,⟨⟨(R Z969 u91 91),Z4929,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1963,(R Z5557 u126 126),Z1963,Z1963⟩,⟨(R u57 Z2953 57),(R Z6680 u47 47),(R u57 Z2953 57),(R u57 Z2953 57)⟩,⟨(R Z4143 u86 86),Z7273,(R Z4143 u86 86),(R Z4143 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4196 u91 91),(R Z7320 u77 77),(R u65 Z22 65)⟩,⟨(R u68 Z1015 68),(R (R Z4965 u91 91) u127 127),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2056 u56 56),Z5672,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R Z3073 u64 64),Z6737,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u65 Z213 65),Z4491,(R Z7445 u16 16),(R u65 Z213 65)⟩,⟨Z1288,(R (R Z5113 u86 86) u126 126),Z1288,Z1288⟩,⟨Z2241,(R Z5966 u77 77),Z2241,Z2241⟩,⟨Z3491,(R Z6892 u95 95),Z3491,Z3491⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4750 u78 78) u127 127),(R Z7584 u46 46),(R Z464 u42 42)⟩,⟨Z1518,(R (R Z5265 u103 103) u124 124),Z1518,Z1518⟩,⟨Z2648,(R Z6262 u77 77),Z2648,Z2648⟩,⟨Z3737,(R Z7007 u95 95),Z3737,Z3737⟩⟩,⟨⟨(R (R Z752 u77 77) u95 95),(R (R Z4854 u78 78) u103 103),(R (R Z7792 u46 46) u95 95),(R (R Z752 u77 77) u95 95)⟩,⟨Z1818,(R (R Z5447 u91 91) u112 112),Z1818,Z1818⟩,⟨(R u128 (R u120 Z2893 120) 128),(R Z6484 u47 47),(R u128 (R u120 Z2893 120) 128),(R u128 (R u120 Z2893 120) 128)⟩,⟨(R Z3996 u78 78),(R Z7190 u16 16),(R Z3996 u78 78),(R Z3996 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4272 u103 103),(R (R Z7353 u77 77) u95 95),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1090,(R (R Z5011 u103 103) u127 127),Z1090,Z1090⟩,⟨(R u121 Z2125 121),(R Z5727 u103 103),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z6770 u77 77) u95 95),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R (R Z4546 u103 103) u126 126),(R Z7463 u16 16),(R (R Z280 u78 78) u86 86)⟩,⟨Z1329,(R Z5159 u86 86),Z1329,Z1329⟩,⟨Z2322,Z6022,Z2322,Z2322⟩,⟨Z3564,(R (R Z6917 u16 16) u77 77),Z3564,Z3564⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4769 u78 78) u91 91),(R Z7639 u46 46),(R Z543 u91 91)⟩,⟨(R Z1574 u32 32),(R (R Z5311 u124 124) u127 127),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u120 Z2704 120),(R Z6312 u16 16),(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3795,(R Z7069 u16 16),Z3795,Z3795⟩⟩,⟨⟨Z869,(R (R Z4883 u78 78) u112 112),Z869,Z869⟩,⟨(R u68 Z1859 68),(R (R Z5486 u91 91) u126 126),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 Z2918 57),(R Z6558 u47 47),(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨(R Z4052 u86 86),Z7220,(R Z4052 u86 86),(R Z4052 u86 86)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z4327 u91 91) u103 103),(R Z7399 u16 16),(R u4 Z146 4)⟩,⟨Z1161,(R (R Z5058 u86 86) u91 91),Z1161,Z1161⟩,⟨(R u106 Z2182 106),(R Z5795 u127 127),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3359,(R Z6797 u95 95),Z3359,Z3359⟩⟩,⟨⟨Z334,(R Z4640 u124 124),Z7490,Z334⟩,⟨Z1394,(R (R Z5186 u86 86) u127 127),Z1394,Z1394⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6114,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3611,(R Z6941 u16 16),Z3611,Z3611⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4799 u78 78) u91 91),(R Z7693 u46 46),(R u68 Z587 68)⟩,⟨(R u65 Z1698 65),(R Z5361 u126 126),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2741 117),(R Z6366 u95 95),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3866,Z7107,Z3866,Z3866⟩⟩,⟨⟨Z935,(R Z4907 u86 86),Z935,Z935⟩,⟨Z1924,Z5523,Z1924,Z1924⟩,⟨(R u121 Z2939 121),Z6630,(R u121 Z2939 121),(R u121 Z2939 121)⟩,⟨(R Z4116 u126 126),Z7251,(R Z4116 u126 126),(R Z4116 u126 126)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4379 u103 103),(R Z7424 u16 16),(R u68 Z166 68)⟩,⟨(R u96 Z1216 96),(R (R Z5090 u86 86) u91 91),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2222,(R (R Z5841 u112 112) u126 126),Z2222,Z2222⟩,⟨Z3417,(R Z6835 u46 46),Z3417,Z3417⟩⟩,⟨⟨(R u68 Z379 68),(R Z4702 u126 126),Z7520,(R u68 Z379 68)⟩,⟨Z1471,(R (R Z5220 u91 91) u126 126),Z1471,Z1471⟩,⟨Z2585,Z6186,Z2585,Z2585⟩,⟨Z3674,(R Z6979 u47 47),Z3674,Z3674⟩⟩,⟨⟨Z657,(R Z4820 u78 78),Z7743,Z657⟩,⟨(R u106 Z1752 106),(R Z5397 u112 112),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u53 Z2762 53),(R Z6434 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3907,(R Z7137 u95 95),Z3907,Z3907⟩⟩,⟨⟨(R u4 Z978 4),(R Z4936 u127 127),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1969,(R Z5565 u127 127),Z1969,Z1969⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z6694 u46 46),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩,⟨(R Z4166 u86 86),(R Z7280 u47 47),(R Z4166 u86 86),(R Z4166 u86 86)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4172 u86 86),(R (R Z7295 u16 16) u77 77),(R u1 Z9 1)⟩,⟨(R u4 Z987 4),(R Z4949 u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1974,(R Z5575 u126 126),Z1974,Z1974⟩,⟨(R u57 Z3003 57),Z6717,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z171 68),Z4398,(R (R Z7430 u16 16) u46 46),(R u68 Z171 68)⟩,⟨(R u57 Z1239 57),(R (R Z5096 u86 86) u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2228,(R (R (R Z5851 u112 112) u124 124) u127 127),Z2228,Z2228⟩,⟨Z3425,(R Z6845 u47 47),Z3425,Z3425⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4724 u124 124) u126 126),Z7529,(R u1 Z398 1)⟩,⟨(R (R Z1497 u77 77) u95 95),Z5227,(R (R Z1497 u77 77) u95 95),(R (R Z1497 u77 77) u95 95)⟩,⟨Z2607,Z6210,Z2607,Z2607⟩,⟨Z3689,Z6993,Z3689,Z3689⟩⟩,⟨⟨(R Z677 u46 46),(R Z4840 u78 78),(R Z7760 u47 47),(R Z677 u46 46)⟩,⟨Z1787,(R Z5411 u127 127),Z1787,Z1787⟩,⟨Z2806,Z6453,Z2806,Z2806⟩,⟨(R (R Z3979 u78 78) u86 86),(R Z7168 u46 46),(R (R Z3979 u78 78) u86 86),(R (R Z3979 u78 78) u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4224,(R Z7333 u77 77),(R u65 Z28 65)⟩,⟨(R u53 Z1032 53),(R Z4976 u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u57 Z2095 57),(R (R Z5691 u112 112) u126 126),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6749 u16 16),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z238,(R Z4510 u127 127),(R (R Z7450 u16 16) u47 47),Z238⟩,⟨Z1310,(R Z5132 u86 86),Z1310,Z1310⟩,⟨(R Z2264 u42 42),Z5986,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3503,(R Z6901 u77 77),Z3503,Z3503⟩⟩,⟨⟨Z512,(R (R Z4756 u78 78) u86 86),(R Z7593 u46 46),Z512⟩,⟨(R (R (R Z1551 u78 78) u86 86) u126 126),(R Z5283 u126 126),(R (R (R Z1551 u78 78) u86 86) u126 126),(R (R (R Z1551 u78 78) u86 86) u126 126)⟩,⟨Z2661,(R (R Z6280 u46 46) u77 77),Z2661,Z2661⟩,⟨Z3758,(R (R Z7031 u46 46) u47 47),Z3758,Z3758⟩⟩,⟨⟨(R u96 Z792 96),(R (R Z4869 u78 78) u112 112),Z7806,(R u96 Z792 96)⟩,⟨(R u4 Z1831 4),(R (R Z5458 u91 91) u103 103),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u128 (R u120 Z2899 120) 128),(R Z6518 u46 46),(R u128 (R u120 Z2899 120) 128),(R u128 (R u120 Z2899 120) 128)⟩,⟨(R (R Z4024 u78 78) u112 112),(R Z7196 u16 16),(R (R Z4024 u78 78) u112 112),(R (R Z4024 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨Z88,(R Z4302 u124 124),(R (R Z7359 u47 47) u77 77),Z88⟩,⟨Z1100,(R Z5035 u127 127),Z1100,Z1100⟩,⟨(R u106 Z2167 106),(R (R (R Z5736 u103 103) u112 112) u126 126),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3319,(R Z6781 u16 16),Z3319,Z3319⟩⟩,⟨⟨Z302,Z4590,(R (R Z7470 u16 16) u46 46),Z302⟩,⟨Z1337,(R Z5166 u86 86),Z1337,Z1337⟩,⟨(R Z2345 u77 77),Z6058,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3582,(R (R Z6923 u77 77) u95 95),Z3582,Z3582⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4784 u78 78) u91 91),Z7646,(R u4 Z554 4)⟩,⟨(R u128 (R u96 Z1647 96) 128),(R (R Z5320 u91 91) u112 112),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R u53 Z2724 53),(R Z6326 u16 16),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3806,(R Z7076 u16 16),Z3806,Z3806⟩⟩,⟨⟨Z887,(R (R Z4892 u78 78) u126 126),Z887,Z887⟩,⟨Z1865,(R (R (R Z5492 u91 91) u112 112) u126 126),Z1865,Z1865⟩,⟨(R u57 Z2928 57),(R Z6578 u95 95),(R u57 Z2928 57),(R u57 Z2928 57)⟩,⟨(R Z4063 u91 91),Z7228,(R Z4063 u91 91),(R Z4063 u91 91)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4346 u91 91),(R (R Z7407 u16 16) u46 46),(R u4 Z154 4)⟩,⟨(R Z1177 u95 95),(R (R Z5073 u86 86) u91 91),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u106 Z2187 106),(R Z5806 u127 127),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3378,Z6808,Z3378,Z3378⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4669 u112 112) u127 127),(R Z7503 u95 95),(R u4 Z347 4)⟩,⟨(R Z1415 u32 32),Z5194,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6146,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3633,Z6952,Z3633,Z3633⟩⟩,⟨⟨Z602,(R (R (R Z4806 u78 78) u91 91) u112 112),(R (R Z7702 u47 47) u95 95),Z602⟩,⟨(R Z1734 u42 42),(R (R Z5371 u103 103) u126 126),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u117 Z2747 117),(R Z6390 u47 47),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3876,Z7118,Z3876,Z3876⟩⟩,⟨⟨Z944,(R (R Z4918 u86 86) u124 124),Z944,Z944⟩,⟨(R Z1949 u46 46),(R Z5533 u103 103),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2944 121),Z6646,(R u121 Z2944 121),(R u121 Z2944 121)⟩,⟨(R Z4124 u86 86),(R Z7259 u95 95),(R Z4124 u86 86),(R Z4124 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4184 u86 86) u126 126),(R (R Z7300 u16 16) u77 77),(R u1 Z13 1)⟩,⟨(R u68 Z1002 68),(R Z4954 u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1984,(R Z5580 u127 127),Z1984,Z1984⟩,⟨(R u57 Z3013 57),Z6721,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z175,(R Z4416 u126 126),(R Z7436 u16 16),Z175⟩,⟨(R u57 Z1248 57),(R Z5103 u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2234,(R (R Z5866 u124 124) u126 126),Z2234,Z2234⟩,⟨Z3441,(R (R Z6853 u47 47) u95 95),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4733 u78 78) u86 86),Z7568,(R u65 Z427 65)⟩,⟨Z1505,(R Z5233 u126 126),Z1505,Z1505⟩,⟨Z2611,(R Z6224 u47 47),Z2611,Z2611⟩,⟨Z3726,(R Z6997 u46 46),Z3726,Z3726⟩⟩,⟨⟨Z717,(R (R Z4846 u78 78) u124 124),(R (R Z7773 u47 47) u95 95),Z717⟩,⟨Z1799,(R Z5422 u91 91),Z1799,Z1799⟩,⟨(R u53 Z2820 53),Z6462,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨(R Z3986 u78 78),(R (R Z7179 u77 77) u95 95),(R Z3986 u78 78),(R Z3986 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4248 u126 126),(R Z7338 u77 77),(R u65 Z32 65)⟩,⟨(R u117 Z1065 117),(R Z4999 u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u57 Z2102 57),(R (R Z5707 u126 126) u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6755 u95 95),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z250,(R Z4522 u103 103),(R (R Z7455 u16 16) u95 95),Z250⟩,⟨Z1316,(R (R Z5137 u86 86) u127 127),Z1316,Z1316⟩,⟨(R (R Z2293 u112 112) u124 124),Z6002,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3540,Z6905,Z3540,Z3540⟩⟩,⟨⟨Z518,(R (R (R Z4761 u78 78) u86 86) u112 112),(R (R Z7602 u47 47) u95 95),Z518⟩,⟨Z1567,(R Z5291 u127 127),Z1567,Z1567⟩,⟨Z2668,(R Z6296 u16 16),Z2668,Z2668⟩,⟨Z3763,(R (R Z7053 u16 16) u77 77),Z3763,Z3763⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4875 u78 78) u127 127),(R Z7834 u47 47),(R u65 Z843 65)⟩,⟨(R u4 Z1837 4),(R (R Z5474 u91 91) u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u128 (R u120 Z2903 120) 128),Z6526,(R u128 (R u120 Z2903 120) 128),(R u128 (R u120 Z2903 120) 128)⟩,⟨(R (R Z4040 u78 78) u124 124),(R Z7200 u16 16),(R (R Z4040 u78 78) u124 124),(R (R Z4040 u78 78) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4310 u127 127),(R (R (R Z7366 u46 46) u77 77) u95 95),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1134,(R (R Z5041 u112 112) u127 127),Z1134,Z1134⟩,⟨(R u106 Z2174 106),(R (R Z5745 u103 103) u126 126),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z3337,(R Z6787 u16 16),Z3337,Z3337⟩⟩,⟨⟨Z315,(R Z4612 u124 124),(R Z7477 u16 16),Z315⟩,⟨Z1346,(R (R (R Z5175 u86 86) u112 112) u124 124),Z1346,Z1346⟩,⟨(R (R (R Z2398 u78 78) u112 112) u126 126),Z6078,(R (R (R Z2398 u78 78) u112 112) u126 126),(R (R (R Z2398 u78 78) u112 112) u126 126)⟩,⟨Z3589,(R (R Z6929 u47 47) u77 77),Z3589,Z3589⟩⟩,⟨⟨(R u4 Z566 4),(R Z4791 u78 78),Z7650,(R u4 Z566 4)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5329 u103 103),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u53 Z2729 53),(R (R Z6338 u16 16) u47 47),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3835,(R Z7080 u16 16),Z3835,Z3835⟩⟩,⟨⟨Z905,(R (R Z4897 u78 78) u127 127),Z905,Z905⟩,⟨(R u53 Z1879 53),(R (R Z5498 u91 91) u127 127),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u121 Z2932 121),Z6602,(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨Z4076,Z7232,Z4076,Z4076⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4362 u91 91) u126 126),(R Z7412 u16 16),(R u4 Z158 4)⟩,⟨(R Z1181 u95 95),(R Z5079 u86 86),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2198,(R Z5818 u112 112),Z2198,Z2198⟩,⟨Z3385,Z6819,Z3385,Z3385⟩⟩,⟨⟨(R u68 Z366 68),Z4676,Z7510,(R u68 Z366 68)⟩,⟨(R u96 Z1431 96),(R Z5208 u91 91),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6162,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3641,(R Z6967 u46 46),Z3641,Z3641⟩⟩,⟨⟨Z607,(R (R (R Z4811 u78 78) u91 91) u126 126),(R Z7728 u46 46),Z607⟩,⟨Z1739,(R Z5388 u126 126),Z1739,Z1739⟩,⟨(R u117 Z2751 117),Z6406,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3880,(R Z7128 u95 95),Z3880,Z3880⟩⟩,⟨⟨Z966,(R Z4922 u91 91),Z966,Z966⟩,⟨Z1957,(R (R Z5540 u103 103) u126 126),Z1957,Z1957⟩,⟨(R u57 Z2948 57),Z6666,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨(R Z4134 u86 86),(R Z7263 u95 95),(R Z4134 u86 86),(R Z4134 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4192,(R (R (R Z7304 u16 16) u47 47) u77 77),(R u1 Z18 1)⟩,⟨(R u68 Z1010 68),(R (R Z4959 u91 91) u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2030,(R Z5654 u103 103),Z2030,Z2030⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),(R Z6727 u46 46),(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4472 u103 103),(R (R Z7441 u16 16) u47 47),(R u65 Z202 65)⟩,⟨(R u121 Z1279 121),(R Z5109 u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2238,Z5954,Z2238,Z2238⟩,⟨Z3456,Z6887,Z3456,Z3456⟩⟩,⟨⟨Z452,(R (R Z4744 u78 78) u112 112),Z7578,Z452⟩,⟨Z1509,(R Z5259 u103 103),Z1509,Z1509⟩,⟨Z2635,(R Z6250 u77 77),Z2635,Z2635⟩,⟨Z3732,(R Z7004 u95 95),Z3732,Z3732⟩⟩,⟨⟨Z738,(R (R Z4851 u78 78) u103 103),(R (R Z7784 u47 47) u95 95),Z738⟩,⟨Z1815,(R (R Z5429 u91 91) u126 126),Z1815,Z1815⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z6478 u46 46),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩,⟨(R (R Z3992 u78 78) u91 91),(R (R Z7185 u47 47) u77 77),(R (R Z3992 u78 78) u91 91),(R (R Z3992 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4266,(R Z7343 u77 77),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1082,(R Z5006 u103 103),Z1082,Z1082⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z5722 u103 103) u124 124),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z6767 u77 77),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4534 u103 103),(R (R Z7459 u16 16) u95 95),(R (R Z275 u78 78) u86 86)⟩,⟨Z1322,(R (R (R Z5145 u86 86) u103 103) u124 124),Z1322,Z1322⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z6016 u46 46),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3548,Z6912,Z3548,Z3548⟩⟩,⟨⟨Z532,(R (R (R Z4766 u78 78) u86 86) u126 126),Z7635,Z532⟩,⟨Z1571,(R Z5302 u127 127),Z1571,Z1571⟩,⟨(R u120 Z2693 120),(R Z6306 u16 16),(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3784,(R Z7060 u77 77),Z3784,Z3784⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4880 u78 78) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1853 68),(R (R Z5480 u91 91) u127 127),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u57 Z2914 57),Z6546,(R u57 Z2914 57),(R u57 Z2914 57)⟩,⟨(R (R Z4046 u78 78) u127 127),(R Z7212 u47 47),(R (R Z4046 u78 78) u127 127),(R (R Z4046 u78 78) u127 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4322 u91 91),(R (R (R Z7392 u46 46) u47 47) u77 77),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1151,(R (R Z5054 u124 124) u126 126),Z1151,Z1151⟩,⟨(R u106 Z2178 106),(R Z5789 u112 112),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3353,(R Z6791 u16 16),Z3353,Z3353⟩⟩,⟨⟨(R Z330 u103 103),Z4626,(R (R (R Z7483 u16 16) u46 46) u47 47),(R Z330 u103 103)⟩,⟨Z1363,(R (R Z5181 u86 86) u126 126),Z1363,Z1363⟩,⟨(R (R Z2450 u112 112) u127 127),Z6094,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,⟨Z3596,(R Z6936 u16 16),Z3596,Z3596⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4796 u78 78) u124 124),(R Z7688 u95 95),(R u68 Z581 68)⟩,⟨(R u1 Z1663 1),(R Z5339 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2738 117),Z6354,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3859,(R Z7091 u46 46),Z3859,Z3859⟩⟩,⟨⟨(R Z915 u86 86),(R Z4904 u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u117 Z1907 117),(R (R (R Z5507 u91 91) u124 124) u127 127),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u121 Z2936 121),(R Z6618 u47 47),(R u121 Z2936 121),(R u121 Z2936 121)⟩,⟨(R Z4095 u112 112),Z7242,(R Z4095 u112 112),(R Z4095 u112 112)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4374,(R (R Z7419 u16 16) u46 46),(R u68 Z163 68)⟩,⟨(R (R Z1206 u32 32) u56 56),(R (R Z5086 u86 86) u126 126),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨Z2216,(R (R Z5835 u124 124) u126 126),Z2216,Z2216⟩,⟨Z3412,(R Z6826 u47 47),Z3412,Z3412⟩⟩,⟨⟨(R u68 Z373 68),(R Z4688 u126 126),Z7517,(R u68 Z373 68)⟩,⟨Z1450,(R (R Z5215 u91 91) u112 112),Z1450,Z1450⟩,⟨Z2576,Z6178,Z2576,Z2576⟩,⟨Z3651,(R Z6973 u95 95),Z3651,Z3651⟩⟩,⟨⟨Z621,(R Z4817 u78 78),(R (R Z7737 u46 46) u95 95),Z621⟩,⟨(R u106 Z1746 106),(R Z5394 u124 124),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2759 53),Z6422,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3884,(R Z7133 u46 46),Z3884,Z3884⟩⟩,⟨⟨Z970,(R Z4930 u112 112),Z970,Z970⟩,⟨Z1965,(R Z5558 u127 127),Z1965,Z1965⟩,⟨(R u57 Z2955 57),Z6682,(R u57 Z2955 57),(R u57 Z2955 57)⟩,⟨(R (R Z4146 u86 86) u103 103),(R Z7274 u46 46),(R (R Z4146 u86 86) u103 103),(R (R Z4146 u86 86) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4197,(R Z7322 u77 77),(R u65 Z24 65)⟩,⟨(R u68 Z1016 68),Z4967,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u120 Z2068 120),(R Z5673 u112 112),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R Z3074 u64 64),Z6738,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u65 Z214 65),Z4496,(R Z7446 u16 16),(R u65 Z214 65)⟩,⟨Z1299,(R (R Z5114 u86 86) u127 127),Z1299,Z1299⟩,⟨Z2242,(R Z5970 u16 16),Z2242,Z2242⟩,⟨Z3496,Z6893,Z3496,Z3496⟩⟩,⟨⟨(R u106 Z476 106),(R (R Z4751 u78 78) u86 86),Z7586,(R u106 Z476 106)⟩,⟨Z1519,(R (R Z5266 u103 103) u126 126),Z1519,Z1519⟩,⟨Z2649,(R Z6266 u77 77),Z2649,Z2649⟩,⟨Z3738,(R Z7018 u46 46),Z3738,Z3738⟩⟩,⟨⟨(R (R Z754 u77 77) u95 95),(R (R (R Z4856 u78 78) u103 103) u124 124),(R (R Z7794 u47 47) u95 95),(R (R Z754 u77 77) u95 95)⟩,⟨(R u4 Z1822 4),(R (R Z5452 u91 91) u126 126),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u128 (R u120 Z2894 120) 128),Z6486,(R u128 (R u120 Z2894 120) 128),(R u128 (R u120 Z2894 120) 128)⟩,⟨(R Z4004 u78 78),(R Z7191 u16 16),(R Z4004 u78 78),(R Z4004 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4282,(R Z7354 u77 77),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1093,(R Z5026 u124 124),Z1093,Z1093⟩,⟨(R u121 Z2126 121),(R (R Z5729 u103 103) u124 124),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3233 u64 64),(R Z6774 u77 77),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z281,(R (R Z4548 u103 103) u126 126),(R (R Z7464 u16 16) u46 46),Z281⟩,⟨Z1331,(R (R Z5162 u86 86) u124 124),Z1331,Z1331⟩,⟨Z2323,(R Z6042 u16 16),Z2323,Z2323⟩,⟨Z3566,(R Z6919 u77 77),Z3566,Z3566⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4773 u78 78) u103 103),Z7641,(R Z544 u91 91)⟩,⟨(R Z1576 u32 32),(R (R Z5312 u126 126) u127 127),(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨(R u120 Z2705 120),(R (R Z6314 u16 16) u95 95),(R u120 Z2705 120),(R u120 Z2705 120)⟩,⟨Z3799,(R Z7070 u16 16),Z3799,Z3799⟩⟩,⟨⟨Z871,(R (R Z4884 u78 78) u112 112),Z871,Z871⟩,⟨(R u68 Z1860 68),(R (R Z5487 u91 91) u127 127),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u57 Z2920 57),(R Z6560 u47 47),(R u57 Z2920 57),(R u57 Z2920 57)⟩,⟨Z4056,Z7221,Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4328 u91 91) u103 103),(R Z7400 u16 16),(R u4 Z147 4)⟩,⟨Z1165,(R Z5059 u86 86),Z1165,Z1165⟩,⟨(R u106 Z2183 106),(R (R Z5800 u112 112) u126 126),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z3372,Z6798,Z3372,Z3372⟩⟩,⟨⟨(R u4 Z335 4),(R Z4642 u126 126),(R Z7492 u95 95),(R u4 Z335 4)⟩,⟨Z1396,(R (R (R Z5190 u86 86) u124 124) u126 126),Z1396,Z1396⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64),Z6126,(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3613,(R (R Z6942 u16 16) u46 46),Z3613,Z3613⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4801 u78 78) u91 91),(R Z7694 u47 47),(R u68 Z589 68)⟩,⟨Z1706,(R Z5362 u127 127),Z1706,Z1706⟩,⟨(R u117 Z2742 117),Z6370,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3868,Z7108,Z3868,Z3868⟩⟩,⟨⟨Z938,(R (R Z4910 u86 86) u103 103),Z938,Z938⟩,⟨Z1931,(R Z5525 u112 112),Z1931,Z1931⟩,⟨(R u121 Z2940 121),Z6634,(R u121 Z2940 121),(R u121 Z2940 121)⟩,⟨(R Z4118 u127 127),Z7252,(R Z4118 u127 127),(R Z4118 u127 127)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4380 u103 103),(R (R Z7425 u16 16) u95 95),(R u68 Z167 68)⟩,⟨(R u120 (R u96 Z1217 96) 120),(R (R (R Z5091 u86 86) u91 91) u103 103),(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨Z2223,(R (R Z5842 u112 112) u127 127),Z2223,Z2223⟩,⟨Z3418,(R Z6839 u95 95),Z3418,Z3418⟩⟩,⟨⟨Z384,(R Z4704 u126 126),(R Z7522 u95 95),Z384⟩,⟨Z1472,(R (R Z5221 u91 91) u127 127),Z1472,Z1472⟩,⟨Z2598,Z6190,Z2598,Z2598⟩,⟨Z3675,Z6982,Z3675,Z3675⟩⟩,⟨⟨Z658,(R (R Z4823 u78 78) u124 124),(R Z7745 u47 47),Z658⟩,⟨(R u106 Z1755 106),(R (R Z5400 u112 112) u124 124),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u53 Z2763 53),(R Z6438 u47 47),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨(R Z3931 u103 103),(R Z7140 u95 95),(R Z3931 u103 103),(R Z3931 u103 103)⟩⟩,⟨⟨(R u4 Z980 4),(R Z4937 u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1970,(R Z5566 u112 112),Z1970,Z1970⟩,⟨Z2999,(R Z6702 u47 47),Z2999,Z2999⟩,⟨(R Z4167 u86 86),(R Z7284 u47 47),(R Z4167 u86 86),(R Z4167 u86 86)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4178 u86 86) u124 124),(R (R Z7296 u16 16) u77 77),(R u1 Z10 1)⟩,⟨(R u4 Z989 4),(R Z4950 u126 126),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1975,(R Z5576 u127 127),Z1975,Z1975⟩,⟨(R u57 Z3010 57),Z6718,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z172 68),Z4400,(R (R Z7431 u16 16) u47 47),(R u68 Z172 68)⟩,⟨(R u57 Z1242 57),(R (R (R Z5099 u86 86) u91 91) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2230,(R (R (R Z5852 u112 112) u126 126) u127 127),Z2230,Z2230⟩,⟨Z3427,Z6846,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4726 u124 124) u127 127),(R (R Z7536 u47 47) u95 95),(R u65 Z415 65)⟩,⟨(R Z1498 u77 77),(R Z5228 u112 112),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨Z2608,(R Z6218 u46 46),Z2608,Z2608⟩,⟨Z3691,Z6994,Z3691,Z3691⟩⟩,⟨⟨(R (R Z678 u16 16) u46 46),(R Z4841 u78 78),(R (R Z7763 u46 46) u47 47),(R (R Z678 u16 16) u46 46)⟩,⟨Z1788,(R (R Z5415 u124 124) u126 126),Z1788,Z1788⟩,⟨(R u53 Z2817 53),Z6454,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨(R (R Z3980 u78 78) u86 86),(R (R Z7173 u16 16) u77 77),(R (R Z3980 u78 78) u86 86),(R (R Z3980 u78 78) u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4226 u112 112),(R (R Z7334 u77 77) u95 95),(R u65 Z29 65)⟩,⟨(R u53 Z1038 53),(R Z4977 u126 126),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u57 Z2097 57),(R (R Z5692 u112 112) u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6751,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z242,(R Z4512 u127 127),(R Z7451 u16 16),Z242⟩,⟨Z1311,(R Z5133 u86 86),Z1311,Z1311⟩,⟨(R Z2266 u42 42),Z5990,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3505,(R Z6902 u16 16),Z3505,Z3505⟩⟩,⟨⟨Z514,(R (R (R Z4757 u78 78) u86 86) u103 103),(R Z7594 u47 47),Z514⟩,⟨Z1564,(R Z5285 u112 112),Z1564,Z1564⟩,⟨Z2662,(R (R Z6284 u47 47) u77 77),Z2662,Z2662⟩,⟨Z3759,(R Z7038 u16 16),Z3759,Z3759⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R Z4871 u78 78),Z7810,(R (R Z806 u78 78) u112 112)⟩,⟨(R u4 Z1833 4),(R (R (R Z5461 u91 91) u103 103) u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u128 (R u120 Z2900 120) 128),(R Z6520 u46 46),(R u128 (R u120 Z2900 120) 128),(R u128 (R u120 Z2900 120) 128)⟩,⟨(R Z4028 u78 78),(R Z7197 u16 16),(R Z4028 u78 78),(R Z4028 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4304 u124 124),(R Z7360 u77 77),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1101,(R Z5036 u112 112),Z1101,Z1101⟩,⟨(R u106 Z2169 106),(R (R (R Z5737 u103 103) u112 112) u127 127),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3323,(R Z6782 u16 16),Z3323,Z3323⟩⟩,⟨⟨Z303,Z4592,(R (R Z7471 u16 16) u47 47),Z303⟩,⟨Z1338,(R (R Z5170 u86 86) u126 126),Z1338,Z1338⟩,⟨(R Z2346 u77 77),Z6062,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3583,(R Z6926 u77 77),Z3583,Z3583⟩⟩,⟨⟨(R u4 Z555 4),(R Z4785 u78 78),Z7647,(R u4 Z555 4)⟩,⟨(R u128 (R u96 Z1648 96) 128),(R (R Z5324 u91 91) u124 124),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R u53 Z2725 53),(R Z6330 u16 16),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3823,(R Z7077 u16 16),Z3823,Z3823⟩⟩,⟨⟨Z888,(R (R Z4893 u78 78) u127 127),Z888,Z888⟩,⟨Z1871,(R (R (R Z5493 u91 91) u112 112) u127 127),Z1871,Z1871⟩,⟨(R u57 Z2929 57),(R (R Z6586 u46 46) u95 95),(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨(R Z4064 u91 91),(R Z7229 u95 95),(R Z4064 u91 91),(R Z4064 u91 91)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4359 u91 91) u124 124),(R (R Z7408 u16 16) u47 47),(R u4 Z155 4)⟩,⟨Z1178,(R Z5074 u86 86),Z1178,Z1178⟩,⟨(R u106 Z2188 106),(R (R Z5814 u124 124) u126 126),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z3380,(R Z6809 u95 95),Z3380,Z3380⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4670 u112 112) u127 127),Z7507,(R u4 Z353 4)⟩,⟨(R Z1417 u32 32),(R Z5201 u112 112),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6154 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3635,Z6960,Z3635,Z3635⟩⟩,⟨⟨Z603,(R (R Z4807 u78 78) u91 91),(R Z7714 u46 46),Z603⟩,⟨Z1735,(R (R Z5372 u103 103) u127 127),Z1735,Z1735⟩,⟨(R u117 Z2748 117),(R Z6392 u47 47),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3877,(R Z7119 u95 95),Z3877,Z3877⟩⟩,⟨⟨Z950,(R (R Z4919 u86 86) u126 126),Z950,Z950⟩,⟨Z1952,(R (R Z5535 u103 103) u112 112),Z1952,Z1952⟩,⟨(R u121 Z2945 121),(R Z6658 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩,⟨(R Z4126 u86 86),(R Z7260 u95 95),(R Z4126 u86 86),(R Z4126 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4186 u86 86) u127 127),(R (R Z7301 u16 16) u77 77),(R u1 Z14 1)⟩,⟨(R u68 Z1004 68),(R (R Z4955 u91 91) u103 103),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1998 u47 47),(R (R Z5584 u124 124) u126 126),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z3014 57),(R Z6722 u95 95),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4418 u127 127),(R Z7438 u16 16),(R u1 Z176 1)⟩,⟨(R u121 Z1268 121),(R (R Z5104 u86 86) u103 103),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2235,(R (R Z5867 u124 124) u127 127),Z2235,Z2235⟩,⟨Z3443,(R Z6854 u95 95),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4736 u78 78) u91 91),(R Z7574 u46 46),(R u65 Z428 65)⟩,⟨Z1506,(R Z5234 u127 127),Z1506,Z1506⟩,⟨Z2613,Z6226,Z2613,Z2613⟩,⟨Z3727,(R Z6998 u47 47),Z3727,Z3727⟩⟩,⟨⟨Z719,(R (R Z4847 u78 78) u126 126),(R (R Z7778 u46 46) u95 95),Z719⟩,⟨Z1805,(R Z5423 u91 91),Z1805,Z1805⟩,⟨(R u53 Z2821 53),Z6466,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨(R Z3987 u78 78),(R Z7182 u77 77),(R Z3987 u78 78),(R Z3987 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4250 u127 127),(R (R Z7339 u46 46) u77 77),(R u65 Z33 65)⟩,⟨(R u117 Z1067 117),(R Z5000 u126 126),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z5718 u103 103) u112 112),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6760 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z251,(R (R Z4526 u103 103) u112 112),(R (R Z7456 u16 16) u95 95),Z251⟩,⟨Z1317,(R (R Z5139 u86 86) u103 103),Z1317,Z1317⟩,⟨Z2295,Z6006,Z2295,Z2295⟩,⟨Z3545,Z6907,Z3545,Z3545⟩⟩,⟨⟨Z519,(R (R Z4762 u78 78) u86 86),(R Z7624 u47 47),Z519⟩,⟨Z1568,(R (R Z5295 u112 112) u124 124),Z1568,Z1568⟩,⟨Z2675,(R Z6298 u16 16),Z2675,Z2675⟩,⟨Z3764,(R Z7056 u77 77),Z3764,Z3764⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4876 u78 78) u112 112),Z7835,(R u65 Z845 65)⟩,⟨(R u4 Z1838 4),(R Z5476 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u120 Z2904 120),(R Z6534 u95 95),(R u120 Z2904 120),(R u120 Z2904 120)⟩,⟨(R (R Z4042 u78 78) u126 126),Z7202,(R (R Z4042 u78 78) u126 126),(R (R Z4042 u78 78) u126 126)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4313 u91 91),(R (R (R Z7367 u47 47) u77 77) u95 95),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1135,(R Z5045 u126 126),Z1135,Z1135⟩,⟨(R u106 Z2175 106),(R (R (R Z5750 u103 103) u124 124) u126 126),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3341,(R Z6788 u16 16),Z3341,Z3341⟩⟩,⟨⟨Z321,(R Z4614 u126 126),(R (R Z7479 u16 16) u46 46),Z321⟩,⟨Z1347,(R (R (R Z5176 u86 86) u112 112) u126 126),Z1347,Z1347⟩,⟨Z2440,(R Z6086 u46 46),Z2440,Z2440⟩,⟨Z3591,(R Z6933 u16 16),Z3591,Z3591⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4792 u78 78) u112 112),(R (R Z7656 u46 46) u95 95),(R u68 Z574 68)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5333 u112 112),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u53 Z2735 53),(R (R Z6340 u16 16) u47 47),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3837,Z7083,Z3837,Z3837⟩⟩,⟨⟨(R Z911 u86 86),(R (R (R Z4901 u78 78) u124 124) u126 126),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u53 Z1885 53),(R (R Z5501 u91 91) u126 126),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u121 Z2933 121),Z6606,(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨(R Z4079 u103 103),(R Z7235 u47 47),(R Z4079 u103 103),(R Z4079 u103 103)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4364 u91 91) u126 126),(R Z7413 u16 16),(R u68 Z160 68)⟩,⟨Z1182,(R (R Z5081 u86 86) u112 112),Z1182,Z1182⟩,⟨Z2204,(R (R Z5821 u112 112) u126 126),Z2204,Z2204⟩,⟨Z3386,(R Z6820 u95 95),Z3386,Z3386⟩⟩,⟨⟨(R u68 Z367 68),(R Z4682 u124 124),Z7512,(R u68 Z367 68)⟩,⟨(R u96 Z1432 96),(R (R Z5211 u91 91) u103 103),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6170 u77 77),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3642,(R Z6968 u47 47),Z3642,Z3642⟩⟩,⟨⟨Z608,(R (R (R Z4812 u78 78) u91 91) u127 127),(R Z7733 u95 95),Z608⟩,⟨(R u106 Z1740 106),(R Z5389 u127 127),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u117 Z2752 117),Z6410,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3881,Z7129,Z3881,Z3881⟩⟩,⟨⟨(R Z967 u91 91),Z4923,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1959,(R Z5552 u112 112),Z1959,Z1959⟩,⟨(R u57 Z2950 57),(R Z6674 u46 46),(R u57 Z2950 57),(R u57 Z2950 57)⟩,⟨(R Z4136 u86 86),(R Z7269 u47 47),(R Z4136 u86 86),(R Z4136 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4194 u91 91),(R (R Z7305 u16 16) u77 77),(R u65 Z20 65)⟩,⟨(R u68 Z1012 68),(R (R Z4963 u91 91) u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2032,(R (R Z5660 u103 103) u124 124),Z2032,Z2032⟩,⟨Z3067,(R Z6733 u16 16),Z3067,Z3067⟩⟩,⟨⟨(R u65 Z207 65),(R Z4488 u112 112),(R Z7442 u16 16),(R u65 Z207 65)⟩,⟨(R u121 Z1280 121),(R Z5110 u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2239,Z5958,Z2239,Z2239⟩,⟨Z3458,Z6888,Z3458,Z3458⟩⟩,⟨⟨Z461,(R (R Z4748 u78 78) u124 124),(R Z7579 u95 95),Z461⟩,⟨Z1510,(R (R Z5261 u103 103) u112 112),Z1510,Z1510⟩,⟨Z2639,(R Z6254 u77 77),Z2639,Z2639⟩,⟨Z3733,(R (R Z7005 u46 46) u95 95),Z3733,Z3733⟩⟩,⟨⟨Z740,(R (R (R Z4852 u78 78) u103 103) u112 112),(R (R Z7788 u47 47) u95 95),Z740⟩,⟨(R Z1816 u103 103),(R (R Z5430 u91 91) u127 127),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2845 117),(R Z6480 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨(R Z3994 u78 78),(R Z7188 u16 16),(R Z3994 u78 78),(R Z3994 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4268,(R (R Z7344 u77 77) u95 95),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1087,(R (R Z5009 u103 103) u124 124),Z1087,Z1087⟩,⟨(R u121 Z2121 121),(R (R Z5723 u103 103) u126 126),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z6768 u77 77),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R Z277 u86 86),(R (R Z4542 u103 103) u124 124),(R Z7461 u16 16),(R Z277 u86 86)⟩,⟨Z1326,(R (R (R Z5146 u86 86) u103 103) u126 126),Z1326,Z1326⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z6018 u47 47),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3550,(R Z6913 u46 46),Z3550,Z3550⟩⟩,⟨⟨(R Z540 u91 91),(R (R (R Z4767 u78 78) u86 86) u127 127),Z7636,(R Z540 u91 91)⟩,⟨Z1572,(R Z5306 u127 127),Z1572,Z1572⟩,⟨(R u120 Z2698 120),(R Z6308 u16 16),(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3787,(R (R Z7064 u46 46) u77 77),Z3787,Z3787⟩⟩,⟨⟨Z859,(R (R Z4881 u78 78) u126 126),Z859,Z859⟩,⟨(R u68 Z1854 68),(R (R Z5481 u91 91) u112 112),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u57 Z2916 57),(R Z6554 u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨(R (R Z4047 u78 78) u127 127),Z7217,(R (R Z4047 u78 78) u127 127),(R (R Z4047 u78 78) u127 127)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4323 u91 91),(R (R Z7393 u46 46) u77 77),(R u4 Z144 4)⟩,⟨Z1155,(R (R Z5055 u124 124) u127 127),Z1155,Z1155⟩,⟨(R u106 Z2180 106),(R Z5793 u124 124),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3355,Z6795,Z3355,Z3355⟩⟩,⟨⟨(R Z332 u103 103),Z4630,(R (R Z7484 u16 16) u46 46),(R Z332 u103 103)⟩,⟨Z1364,(R (R Z5182 u86 86) u127 127),Z1364,Z1364⟩,⟨(R (R (R Z2451 u103 103) u112 112) u127 127),(R Z6106 u77 77),(R (R (R Z2451 u103 103) u112 112) u127 127),(R (R (R Z2451 u103 103) u112 112) u127 127)⟩,⟨Z3603,(R (R Z6937 u16 16) u95 95),Z3603,Z3603⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4797 u78 78) u126 126),Z7691,(R u68 Z583 68)⟩,⟨Z1680,Z5354,Z1680,Z1680⟩,⟨(R u117 Z2739 117),Z6358,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3860,Z7097,Z3860,Z3860⟩⟩,⟨⟨(R Z916 u86 86),(R Z4905 u86 86),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u117 Z1914 117),(R (R (R Z5508 u91 91) u126 126) u127 127),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2937 121),(R Z6620 u47 47),(R u121 Z2937 121),(R u121 Z2937 121)⟩,⟨(R Z4111 u124 124),(R Z7244 u46 46),(R Z4111 u124 124),(R Z4111 u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4376,(R (R Z7420 u16 16) u47 47),(R u68 Z164 68)⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R Z5087 u86 86) u127 127),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2220,(R (R Z5836 u124 124) u127 127),Z2220,Z2220⟩,⟨Z3413,Z6829,Z3413,Z3413⟩⟩,⟨⟨(R u68 Z377 68),(R Z4690 u127 127),(R Z7518 u46 46),(R u68 Z377 68)⟩,⟨Z1469,(R Z5216 u91 91),Z1469,Z1469⟩,⟨Z2581,Z6181,Z2581,Z2581⟩,⟨Z3671,Z6975,Z3671,Z3671⟩⟩,⟨⟨Z624,(R Z4818 u78 78),(R (R Z7738 u47 47) u95 95),Z624⟩,⟨(R u106 Z1749 106),(R Z5395 u126 126),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u53 Z2760 53),Z6426,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3885,(R Z7134 u47 47),Z3885,Z3885⟩⟩,⟨⟨(R u4 Z973 4),(R Z4934 u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1966,(R Z5559 u112 112),Z1966,Z1966⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R Z6690 u46 46) u47 47),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩,⟨(R Z4158 u86 86),(R Z7275 u47 47),(R Z4158 u86 86),(R Z4158 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4198,(R (R Z7323 u77 77) u95 95),(R u65 Z25 65)⟩,⟨Z1018,(R Z4968 u103 103),Z1018,Z1018⟩,⟨(R u120 Z2072 120),(R Z5677 u124 124),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R Z3075 u64 64),(R Z6739 u95 95),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z225 u77 77),(R Z4502 u124 124),(R Z7447 u16 16),(R Z225 u77 77)⟩,⟨Z1300,(R (R Z5127 u86 86) u103 103),Z1300,Z1300⟩,⟨Z2248,Z5974,Z2248,Z2248⟩,⟨Z3498,Z6894,Z3498,Z3498⟩⟩,⟨⟨(R u106 Z482 106),(R (R Z4752 u78 78) u86 86),(R Z7588 u95 95),(R u106 Z482 106)⟩,⟨Z1520,(R (R Z5267 u103 103) u127 127),Z1520,Z1520⟩,⟨Z2658,(R Z6270 u77 77),Z2658,Z2658⟩,⟨Z3739,(R Z7023 u46 46),Z3739,Z3739⟩⟩,⟨⟨(R (R Z755 u77 77) u95 95),(R (R (R Z4857 u78 78) u103 103) u126 126),Z7797,(R (R Z755 u77 77) u95 95)⟩,⟨(R u4 Z1825 4),(R (R Z5453 u91 91) u127 127),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u128 (R u120 Z2896 120) 128),Z6494,(R u128 (R u120 Z2896 120) 128),(R u128 (R u120 Z2896 120) 128)⟩,⟨(R (R Z4008 u78 78) u103 103),(R Z7192 u16 16),(R (R Z4008 u78 78) u103 103),(R (R Z4008 u78 78) u103 103)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4286 u112 112),(R Z7356 u77 77),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1095,(R Z5027 u126 126),Z1095,Z1095⟩,⟨(R u121 Z2128 121),(R (R Z5730 u103 103) u126 126),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z6775 u46 46) u77 77),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z290,(R (R Z4550 u103 103) u127 127),(R (R Z7465 u16 16) u47 47),Z290⟩,⟨Z1334,(R (R Z5163 u86 86) u126 126),Z1334,Z1334⟩,⟨Z2326,(R Z6044 u16 16),Z2326,Z2326⟩,⟨Z3570,(R Z6920 u77 77),Z3570,Z3570⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4781 u78 78) u124 124),(R Z7643 u95 95),(R Z545 u91 91)⟩,⟨(R u96 Z1644 96),(R Z5313 u91 91),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2716 u124 124),(R (R Z6316 u16 16) u95 95),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3800,(R Z7071 u16 16),Z3800,Z3800⟩⟩,⟨⟨Z877,(R (R (R Z4886 u78 78) u112 112) u124 124),Z877,Z877⟩,⟨(R u68 Z1862 68),(R (R Z5488 u91 91) u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u57 Z2921 57),Z6562,(R u57 Z2921 57),(R u57 Z2921 57)⟩,⟨Z4059,(R Z7223 u46 46),Z4059,Z4059⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z4338 u91 91),(R Z7401 u16 16),(R u4 Z150 4)⟩,⟨Z1167,(R Z5061 u86 86),Z1167,Z1167⟩,⟨(R u106 Z2184 106),(R (R Z5801 u112 112) u127 127),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z3373,Z6801,Z3373,Z3373⟩⟩,⟨⟨(R u4 Z340 4),(R Z4646 u127 127),Z7499,(R u4 Z340 4)⟩,⟨Z1398,(R (R (R Z5191 u86 86) u124 124) u127 127),Z1398,Z1398⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64),Z6130,(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3620,(R (R Z6943 u16 16) u47 47),Z3620,Z3620⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4802 u78 78) u91 91) u103 103),Z7695,(R u68 Z590 68)⟩,⟨Z1712,(R Z5364 u103 103),Z1712,Z1712⟩,⟨(R u117 Z2743 117),Z6374,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3873,(R Z7109 u95 95),Z3873,Z3873⟩⟩,⟨⟨Z940,(R Z4913 u86 86),Z940,Z940⟩,⟨Z1937,(R Z5529 u124 124),Z1937,Z1937⟩,⟨(R u121 Z2941 121),(R Z6638 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩,⟨(R Z4120 u127 127),(R Z7253 u46 46),(R Z4120 u127 127),(R Z4120 u127 127)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4388,(R Z7427 u16 16),(R u68 Z168 68)⟩,⟨(R u120 (R u96 Z1226 96) 120),(R (R Z5093 u86 86) u91 91),(R u120 (R u96 Z1226 96) 120),(R u120 (R u96 Z1226 96) 120)⟩,⟨Z2224,(R (R Z5845 u112 112) u126 126),Z2224,Z2224⟩,⟨Z3420,Z6842,Z3420,Z3420⟩⟩,⟨⟨Z387,(R Z4706 u127 127),Z7526,Z387⟩,⟨Z1473,Z5223,Z1473,Z1473⟩,⟨Z2600,Z6194,Z2600,Z2600⟩,⟨Z3683,(R Z6983 u95 95),Z3683,Z3683⟩⟩,⟨⟨Z660,(R (R Z4824 u78 78) u126 126),Z7746,Z660⟩,⟨Z1761,(R (R Z5401 u112 112) u126 126),Z1761,Z1761⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z6440 u47 47),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,⟨(R Z3971 u127 127),(R (R Z7141 u46 46) u95 95),(R Z3971 u127 127),(R Z3971 u127 127)⟩⟩,⟨⟨(R u4 Z982 4),Z4940,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1971,(R (R Z5569 u112 112) u124 124),Z1971,Z1971⟩,⟨(R u57 Z3000 57),Z6714,(R u57 Z3000 57),(R u57 Z3000 57)⟩,⟨(R Z4168 u86 86),(R (R Z7287 u46 46) u47 47),(R Z4168 u86 86),(R Z4168 u86 86)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31017 ok31017)
