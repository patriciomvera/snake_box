import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s37553 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260753) (lf 6936804525309719674918) (lf 90117)) (node (lf 7046897705) (lf 1135006073821823022) (lf 7046897705) (lf 7046897705)) (node (lf 51132458639373) (lf 124805575901210) (lf 51132458639373) (lf 51132458639373)) (node (lf 1859787) (lf 1153030365788028942) (lf 1859787) (lf 1859787))) (node (node (lf 1006739467) (lf 3473789) (lf 1153030368606601272) (lf 1006739467)) (node (lf 97318524510375) (lf 16912908412) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912791199888) (lf 1022420481854636088) (lf 114912791199888) (lf 114912791199888)) (node (lf 1859795) (lf 972878680487821332) (lf 1859795) (lf 1859795))) (node (node (lf 1812111379) (lf 1035930177802911802) (lf 1812111379) (lf 1812111379)) (node (lf 1116994424494424216) (lf 9150611993433217990732) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 122610245066955) (lf 882782497342128140) (lf 122610245066955) (lf 122610245066955)) (node (lf 1139548160517701820) (lf 972874286602321942) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 122606218043535) (lf 12483543098) (lf 122606218043535) (lf 122606218043535)) (node (lf 13624713411) (lf 124806382059532) (lf 13624713411) (lf 13624713411)) (node (lf 1062977070778040516) (lf 675618010907705358) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3162395) (lf 828759099197292576) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1204359) (lf 3342685) (lf 891813893100847160) (lf 1204359)) (node (lf 3020251147) (lf 119858445107246) (lf 3020251147) (lf 3020251147)) (node (lf 8707800064226900869260) (lf 846764697520144416) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315497005) (lf 140747554865172) (lf 7315497005) (lf 7315497005))) (node (node (lf 81000834017446539126980612) (lf 783720902088310828) (lf 1153049060572987452) (lf 81000834017446539126980612)) (node (lf 8781505959783715651750) (lf 13825065014) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14564352197) (lf 1022431477239513148) (lf 14564352197) (lf 14564352197)) (node (lf 7986798647) (lf 990906273405468692) (lf 7986798647) (lf 7986798647))) (node (node (lf 118208171548823) (lf 14630469637) (lf 118208171548823) (lf 118208171548823)) (node (lf 1126003273486450858) (lf 125358687682646) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 16980353243) (lf 828739301008424972) (lf 16980353243) (lf 16980353243)) (node (lf 140203773386943) (lf 7674737329858134196246) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 11476967587) (lf 16644292728) (lf 11476967587) (lf 11476967587)) (node (lf 1630279) (lf 124804099424270) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394310) (lf 7231799294908138962958) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3309863) (lf 1153022670414479392) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1613957) (lf 3178857) (lf 882809992380973118) (lf 1613957)) (node (lf 11068316684945203691532) (lf 126455917625398) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 114912858300615) (lf 1022420480512458788) (lf 114912858300615) (lf 114912858300615)) (node (lf 8523735119) (lf 936836688792256532) (lf 8523735119) (lf 8523735119))) (node (node (lf 96216999387275) (lf 1035923580733145134) (lf 1153042464174211142) (lf 96216999387275)) (node (lf 12148170915) (lf 1117019159478976566) (lf 12148170915) (lf 12148170915)) (node (lf 103367511432038389123694614) (lf 1022431477776384068) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 136905775456473) (lf 1044917583901573142) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 5972959257) (lf 16644087928) (lf 5972959257) (lf 5972959257)) (node (lf 1135011022429913260) (lf 15301738596) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 140202699612367) (lf 7674593209172499939340) (lf 140202699612367) (lf 140202699612367)) (node (lf 3416479) (lf 103365904662554) (lf 3416479) (lf 3416479))) (node (node (lf 125906229436579) (lf 1144013272942362668) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486466157489704943750) (lf 140752723230734) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108807751456828358694338600) (lf 8560009904213916385294) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3391803) (lf 1153040262600785952) (lf 3391803) (lf 3391803)))) (node (node (node (lf 598033) (lf 3391859) (lf 1044949474571255888) (lf 598033)) (node (lf 130304007577741) (lf 1117005969366122574) (lf 130304007577741) (lf 130304007577741)) (node (lf 8781650092566125297806) (lf 1022439172344627238) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 958563) (lf 140748628738068) (lf 958563) (lf 958563))) (node (node (lf 2214731789) (lf 139650057412734) (lf 2214731789) (lf 2214731789)) (node (lf 31339772698647) (lf 136351925076026) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076770979996205891734) (lf 639588114242846732) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2072827) (lf 7674584207470803320854) (lf 2072827) (lf 2072827))) (node (node (lf 14832377997) (lf 11544018988) (lf 14832377997) (lf 14832377997)) (node (lf 105015844126878) (lf 9371981942711529554020) (lf 105015844126878) (lf 105015844126878)) (node (lf 1876195) (lf 1153024868095590412) (lf 1876195) (lf 1876195)) (node (lf 3211535) (lf 140752387293210) (lf 3211535) (lf 3211535))) (node (node (lf 88859811120685952419553286) (lf 126455380754476) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13893214411) (lf 17181925396) (lf 13893214411) (lf 13893214411)) (node (lf 909411) (lf 891809492772634638) (lf 909411) (lf 909411)) (node (lf 3342661) (lf 1153022670682914852) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 286727) (lf 3178841) (lf 7674692302657953431590) (lf 286727)) (node (lf 15637749927) (lf 1135002771930923054) (lf 15637749927) (lf 15637749927)) (node (lf 114912724082829) (lf 124807186710554) (lf 114912724082829) (lf 114912724082829)) (node (lf 1663147) (lf 1153040261392826382) (lf 1663147) (lf 1663147))) (node (node (lf 1812062219) (lf 3383707) (lf 1153043562746331192) (lf 1812062219)) (node (lf 97318524477583) (lf 1135032462503542884) (lf 97318524477583) (lf 97318524477583)) (node (lf 6107619411) (lf 1044959920468590648) (lf 6107619411) (lf 6107619411)) (node (lf 8389599349) (lf 882808885621522452) (lf 8389599349) (lf 8389599349))) (node (node (lf 14161207443) (lf 13691297868) (lf 14161207443) (lf 14161207443)) (node (lf 34638710399003) (lf 8412679181188222074958) (lf 34638710399003) (lf 34638710399003)) (node (lf 1126020867820241098) (lf 1044912086343385100) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 14093884496544902529118) (lf 7231952421693516349462) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 999887088878010510) (lf 13825720398) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 1613893) (lf 1022421578413490188) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 747675606019375118) (lf 1892455) (lf 1892455)) (node (lf 3178785) (lf 891809493980594208) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1335435) (lf 3342687) (lf 999900284157935672) (lf 1335435)) (node (lf 11611234467) (lf 11677859886) (lf 11611234467) (lf 11611234467)) (node (lf 1695823) (lf 1022425977802244128) (lf 1695823) (lf 1695823)) (node (lf 16980484301) (lf 101158828064788) (lf 16980484301) (lf 16980484301))) (node (node (lf 13758472331) (lf 837764097616855084) (lf 1153035866567475262) (lf 13758472331)) (node (lf 8781505959233624260750) (lf 14630469686) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14765719762) (lf 999902478013808700) (lf 14765719762) (lf 14765719762)) (node (lf 16712130775) (lf 140751984590868) (lf 16712130775) (lf 16712130775))) (node (node (lf 963853893275631750) (lf 1026940570868416602) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8389107771) (lf 138552827412566) (lf 8389107771) (lf 8389107771)) (node (lf 16980353229) (lf 6789122472035066576908) (lf 16980353229) (lf 16980353229)) (node (lf 9445881521099197104318) (lf 1153035863883120662) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 12013887651) (lf 1117019162029260902) (lf 12013887651) (lf 12013887651)) (node (lf 98531217785703672605851654) (lf 124806382075918) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 1153003977508569102) (lf 1908841) (lf 1908841)) (node (lf 3457325) (lf 7305793446681575456800) (lf 3457325) (lf 3457325)))) (node (node (node (lf 319495) (lf 3342697) (lf 140750240481342) (lf 319495)) (node (lf 11068532865973856010252) (lf 963872586918969402) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 114912858267791) (lf 1022431475628900388) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040911055) (lf 1044923081459761172) (lf 16040911055) (lf 16040911055))) (node (node (lf 96217938911371) (lf 1474565) (lf 1153043564356943952) (lf 96217938911371)) (node (lf 837768498751226002) (lf 113262180548666) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 122610110881991) (lf 140752723673156) (lf 122610110881991) (lf 122610110881991)) (node (lf 141303956185273) (lf 792721505414021142) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14563877015) (lf 16912539772) (lf 14563877015) (lf 14563877015)) (node (lf 8523341883) (lf 15435956326) (lf 8523341883) (lf 8523341883)) (node (lf 122609976598687) (lf 882802293383659532) (lf 122609976598687) (lf 122609976598687)) (node (lf 3178761) (lf 118759067680794) (lf 3178761) (lf 3178761))) (node (node (lf 125906229502117) (lf 1144008871808253996) (lf 125906229502117) (lf 125906229502117)) (node (lf 7047028807) (lf 124805575901204) (lf 7047028807) (lf 7047028807)) (node (lf 136904835915945) (lf 7674584203072756809742) (lf 136904835915945) (lf 136904835915945)) (node (lf 3350935) (lf 6936723459416915230756) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79791760605869320014184452) (lf 3252619) (lf 1044956071641022556) (lf 79791760605869320014184452)) (node (lf 130304812884109) (lf 117659824685142) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535523156041) (lf 103365904982076) (lf 44535523156041) (lf 44535523156041)) (node (lf 974931) (lf 107763951239188) (lf 974931) (lf 974931))) (node (node (lf 10805715087) (lf 112159246352438) (lf 10805715087) (lf 10805715087)) (node (lf 93696104730988573316399126) (lf 1026922977138868282) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1549304248486510616) (lf 792711609138135052) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 2072701) (lf 6789149499130388987926) (lf 2072701) (lf 2072701))) (node (node (lf 14765260940) (lf 95668115734574) (lf 14765260940) (lf 14765260940)) (node (lf 139650795946142) (lf 9298276032309361573990) (lf 139650795946142) (lf 139650795946142)) (node (lf 1876069) (lf 1153029266142167052) (lf 1876069) (lf 1876069)) (node (lf 3178773) (lf 7231862355198526914592) (lf 3178773) (lf 3178773))) (node (node (lf 127005338427555) (lf 139649520484396) (lf 127005338427555) (lf 127005338427555)) (node (lf 13893198019) (lf 1022408384944848918) (lf 13893198019) (lf 13893198019)) (node (lf 811051) (lf 999895883829723150) (lf 811051) (lf 811051)) (node (lf 3260743) (lf 7674728330355460833316) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548875) (lf 3293529) (lf 7674728331454972461094) (lf 548875)) (node (lf 12416589993) (lf 9297996778346138517550) (lf 12416589993) (lf 12416589993)) (node (lf 114912724033677) (lf 124808529051674) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389533805) (lf 82465117093908) (lf 8389533805) (lf 8389533805))) (node (node (lf 11476770955) (lf 3506559) (lf 8560172059089269456956) (lf 11476770955)) (node (lf 131403519221903) (lf 139650057355376) (lf 131403519221903) (lf 131403519221903)) (node (lf 1728707) (lf 140754334187576) (lf 1728707) (lf 1728707)) (node (lf 8523817079) (lf 936853181466918932) (lf 8523817079) (lf 8523817079))) (node (node (lf 151734215417860) (lf 1117004866700378188) (lf 151734215417860) (lf 151734215417860)) (node (lf 94905178124557991190806554) (lf 136353267253326) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 191321265094732) (lf 6051207673089068548108) (lf 191321265094732) (lf 191321265094732)) (node (lf 141304358953199) (lf 7010609507207108591638) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1318945) (lf 14362591318) (lf 1318945) (lf 1318945)) (node (lf 11953940559313576148996) (lf 1022435872064864268) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108203214782563297027211302) (lf 936826793187508238) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3326241) (lf 999895885037682720) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1597603) (lf 3424613) (lf 882808892869345340) (lf 1597603)) (node (lf 12550791339) (lf 9371972905825460846638) (lf 12550791339) (lf 12550791339)) (node (lf 44535523106831) (lf 1022439171941974048) (lf 44535523106831) (lf 44535523106831)) (node (lf 1957999) (lf 17180082196) (lf 1957999) (lf 1957999))) (node (node (lf 13758734477) (lf 94566926385196) (lf 8560181070686570725444) (lf 13758734477)) (node (lf 97318457409704) (lf 917558) (lf 97318457409704) (lf 97318457409704)) (node (lf 1761367) (lf 140750105632828) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 140753058463764) (lf 2039929) (lf 2039929))) (node (node (lf 1677910037) (lf 15301910628) (lf 1677910037) (lf 1677910037)) (node (lf 12685107381) (lf 126458467762266) (lf 12685107381) (lf 12685107381)) (node (lf 69825364451407) (lf 8560009903114404757516) (lf 69825364451407) (lf 69825364451407)) (node (lf 141304291885304) (lf 747685501624123418) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 88255274378863047984037892) (lf 783720900679024684) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 118211393151171) (lf 1022421578547707918) (lf 118211393151171) (lf 118211393151171)) (node (lf 62129454243913) (lf 936826793187557390) (lf 62129454243913) (lf 62129454243913)) (node (lf 3457327) (lf 7674737335355692335136) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1368199) (lf 3285391) (lf 1044942877501489220) (lf 1368199)) (node (lf 103915460059301) (lf 102266661896250) (lf 103915460059301) (lf 103915460059301)) (node (lf 113813078204559) (lf 124806382272550) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040714415) (lf 882795691481792532) (lf 16040714415) (lf 16040714415))) (node (node (lf 6420178585566483398790) (lf 125356406251620) (lf 1153049062854688862) (lf 6420178585566483398790)) (node (lf 103916265447589) (lf 963872582355566650) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441649815) (lf 140752723689542) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153058410315186360) (lf 7674566193072293806102) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 972878685320454294) (lf 1035953267681312868) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 34638576148527) (lf 16643981424) (lf 34638576148527) (lf 34638576148527)) (node (lf 1004422578034032798) (lf 990888684440748044) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3293449) (lf 140750105313306) (lf 3293449) (lf 3293449))) (node (node (lf 8412526040113556504708) (lf 112161729380396) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5973352521) (lf 103360737280020) (lf 5973352521) (lf 5973352521)) (node (lf 1117020816129425576) (lf 792724803412082702) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3522881) (lf 855780697230000164) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1187973) (lf 3449251) (lf 7010609525898806263864) (lf 1187973)) (node (lf 8707709976289488486540) (lf 14631207002) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62127843418185) (lf 124807724531780) (lf 62127843418185) (lf 62127843418185)) (node (lf 111830139851395718072385586) (lf 120958090969108) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11879456909) (lf 8926396470) (lf 11879456909) (lf 11879456909)) (node (lf 8120639543) (lf 119860458373196) (lf 8120639543) (lf 8120639543)) (node (lf 14564384921) (lf 675616911396077580) (lf 14564384921) (lf 14564384921)) (node (lf 14020088513050138345532) (lf 7674593214670058078230) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 120958896832652) (lf 1474718) (lf 120958896832652) (lf 120958896832652)) (node (lf 4094107681) (lf 1022395190134030348) (lf 4094107681) (lf 4094107681)) (node (lf 64328208785445) (lf 7969930265536739541004) (lf 64328208785445) (lf 64328208785445)) (node (lf 3293461) (lf 1153011675298037792) (lf 3293461) (lf 3293461))) (node (node (lf 1035923583082487942) (lf 837768498414829614) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14698504331) (lf 1022420479572934678) (lf 14698504331) (lf 14698504331)) (node (lf 1941731) (lf 8560117990604973473806) (lf 1941731) (lf 1941731)) (node (lf 3391821) (lf 8560226089090658467876) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1204357) (lf 3440987) (lf 1153040263003439142) (lf 1204357)) (node (lf 1400875) (lf 8486430111093989425198) (lf 1400875) (lf 1400875)) (node (lf 121509793800333) (lf 1022407286104293408) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315693645) (lf 828744798566531092) (lf 7315693645) (lf 7315693645))) (node (node (lf 909820592747806859) (lf 1294469) (lf 1153035866433257532) (lf 909820592747806859)) (node (lf 105015105872015) (lf 12482723894) (lf 105015105872015) (lf 105015105872015)) (node (lf 14430134419) (lf 1022424880169648188) (lf 14430134419) (lf 14430134419)) (node (lf 8523800679) (lf 936857579513495572) (lf 8523800679) (lf 8523800679))) (node (node (lf 84023517546404981246148614) (lf 1035941173053407310) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015911276715) (lf 1035941171509903438) (lf 105015911276715) (lf 105015911276715)) (node (lf 16980353243) (lf 8559964867118130970636) (lf 16980353243) (lf 16980353243)) (node (lf 141304358887615) (lf 7674701301061115166742) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 88521290481808) (lf 1135026963469008986) (lf 88521290481808) (lf 88521290481808)) (node (lf 125907840311491) (lf 140752723214348) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805324288167) (lf 140747017977870) (lf 135805324288167) (lf 135805324288167)) (node (lf 3260709) (lf 7231952427191074488352) (lf 3260709) (lf 3260709)))) (node (node (node (lf 303109) (lf 3408231) (lf 990895283926433852) (lf 303109)) (node (lf 6862972516324592599178) (lf 117659824472118) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 100949364644900102929465414) (lf 1022408385884373028) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584210991) (lf 828750296124751892) (lf 7584210991) (lf 7584210991))) (node (node (lf 9961593089371192508422) (lf 918829990421299246) (lf 1153042464039993412) (lf 9961593089371192508422)) (node (lf 97318323159184) (lf 1035953265466703926) (lf 97318323159184) (lf 97318323159184)) (node (lf 52232641470535) (lf 1022431477373730878) (lf 52232641470535) (lf 52232641470535)) (node (lf 13872496543863466033208) (lf 828744798566563862) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 2214797333) (lf 15436144742) (lf 2214797333) (lf 2214797333)) (node (lf 12685058221) (lf 139652607492186) (lf 12685058221) (lf 12685058221)) (node (lf 1576329145188270158) (lf 7969732107153134878732) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 3162371) (lf 140748226035738) (lf 3162371) (lf 3162371))) (node (node (lf 99517145063587) (lf 927840490828185644) (lf 99517145063587) (lf 99517145063587)) (node (lf 963883583311200390) (lf 1022435872199081998) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 62129454227497) (lf 792721504877150222) (lf 62129454227497) (lf 62129454227497)) (node (lf 3178809) (lf 7969930276531855818784) (lf 3178809) (lf 3178809)))) (node (node (node (lf 598023) (lf 3457393) (lf 140750777352262) (lf 598023)) (node (lf 97318390243469) (lf 981897980544761934) (lf 97318390243469) (lf 97318390243469)) (node (lf 131406606491791) (lf 1022421580158320678) (lf 131406606491791) (lf 131406606491791)) (node (lf 1657386792662171728) (lf 828753594659684372) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1187857) (lf 12080685168) (lf 1187857) (lf 1187857)) (node (lf 103366241173668) (lf 9298140900131284402234) (lf 103366241173668) (lf 103366241173668)) (node (lf 135804653068439) (lf 140752723771472) (lf 135804653068439) (lf 135804653068439)) (node (lf 1024123) (lf 792723704437309462) (lf 1024123) (lf 1024123))) (node (node (lf 1270064574753816586) (lf 1117019159478976519) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 105015911243935) (lf 139654620758136) (lf 105015911243935) (lf 105015911243935)) (node (lf 827491) (lf 7674674273965792755724) (lf 827491) (lf 827491)) (node (lf 3244301) (lf 1044949469739221018) (lf 3244301) (lf 3244301))) (node (node (lf 56628540203047) (lf 8486430109994477797420) (lf 56628540203047) (lf 56628540203047)) (node (lf 5302231115) (lf 124808529051668) (lf 5302231115) (lf 5302231115)) (node (lf 893027) (lf 828759097989333006) (lf 893027) (lf 893027)) (node (lf 3195205) (lf 1044931881579905060) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1384593) (lf 3375485) (lf 1153025970560024632) (lf 1384593)) (node (lf 34637770711055) (lf 15302295652) (lf 34637770711055) (lf 34637770711055)) (node (lf 12396716465226540187664) (lf 127558583976040) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2023603) (lf 846777889042399252) (lf 2023603) (lf 2023603))) (node (node (lf 14027202705) (lf 918836587625283642) (lf 14027202705) (lf 14027202705)) (node (lf 136901614280857) (lf 136353133035596) (lf 136901614280857) (lf 136901614280857)) (node (lf 52233044189211) (lf 747674506507747340) (lf 52233044189211) (lf 52233044189211)) (node (lf 1153060609606910172) (lf 855780696290476054) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 105014166282383) (lf 113260301500470) (lf 105014166282383) (lf 105014166282383)) (node (lf 1597507) (lf 1022405085738827788) (lf 1597507) (lf 1597507)) (node (lf 107598678076771388835266596) (lf 1153040261258608652) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227927) (lf 7305658338692754096160) (lf 3227927) (lf 3227927))) (node (node (lf 3825541159) (lf 12081020974) (lf 3825541159) (lf 3825541159)) (node (lf 51132458688525) (lf 1022431474689376278) (lf 51132458688525) (lf 51132458688525)) (node (lf 1958115) (lf 1153025967741452302) (lf 1958115) (lf 1958115)) (node (lf 3457359) (lf 891809494383247398) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 548869) (lf 3342673) (lf 7674674288259443916838) (lf 548869)) (node (lf 11342766245) (lf 1144013273076580398) (lf 11342766245) (lf 11342766245)) (node (lf 100344827939109294114947140) (lf 124805710135322) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1859755) (lf 7969930266636251168782) (lf 1859755) (lf 1859755))) (node (node (lf 1812045835) (lf 3506557) (lf 8560226100085774745656) (lf 1812045835)) (node (lf 105015240155307) (lf 17047126142) (lf 105015240155307) (lf 105015240155307)) (node (lf 14027440272) (lf 1022421581366280248) (lf 14027440272) (lf 14027440272)) (node (lf 1859763) (lf 1044936275599491092) (lf 1859763) (lf 1859763))) (node (node (lf 1812127763) (lf 102263507779642) (lf 1812127763) (lf 1812127763)) (node (lf 136351858360472) (lf 9298185946023162839116) (lf 136351858360472) (lf 136351858360472)) (node (lf 9224371956933029675210) (lf 891789696731086860) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2089087) (lf 1044931880640380950) (lf 2089087) (lf 2089087))) (node (node (lf 122608365592727) (lf 102265185501242) (lf 122608365592727) (lf 122608365592727)) (node (lf 13624729795) (lf 1022418279878557708) (lf 13624729795) (lf 13624729795)) (node (lf 1062977070778040484) (lf 78067070566414) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3195163) (lf 846773497706807328) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335431) (lf 3162463) (lf 936849889374634040) (lf 1335431)) (node (lf 3959808043) (lf 8486484154289517969454) (lf 3959808043) (lf 3959808043)) (node (lf 8707854109071898132620) (lf 1022420480244023328) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16980484325) (lf 87963077918740) (lf 16980484325) (lf 16980484325))) (node (node (lf 9887797121270329483268) (lf 98967590314028) (lf 7674737351848366751806) (lf 9887797121270329483268)) (node (lf 8781442908838841073806) (lf 981902372551442486) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14832787653) (lf 972880880249536572) (lf 14832787653) (lf 14832787653)) (node (lf 7986667575) (lf 999913472794427412) (lf 7986667575) (lf 7986667575))) (node (node (lf 118208171532435) (lf 14630821978) (lf 118208171532435) (lf 118208171532435)) (node (lf 1126004372998078634) (lf 126458199326806) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16980353229) (lf 140746883809292) (lf 16980353229) (lf 16980353229)) (node (lf 9445881521099734106334) (lf 1153030366324899862) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 12013838499) (lf 16912728188) (lf 12013838499) (lf 12013838499)) (node (lf 47834058006599) (lf 1022405085873045518) (lf 47834058006599) (lf 47834058006599)) (node (lf 9076870068535266394278) (lf 7305586271203111387150) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3326247) (lf 8560136014899087638560) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1105927) (lf 3211625) (lf 891817191635730494) (lf 1105927)) (node (lf 11068532865973856059428) (lf 138550545711158) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 114912858300559) (lf 1022421580024102948) (lf 114912858300559) (lf 114912858300559)) (node (lf 8523735087) (lf 972865486348091412) (lf 8523735087) (lf 8523735087))) (node (node (lf 96217938927759) (lf 95666438012974) (lf 1153043563685855302) (lf 96217938927759)) (node (lf 12148170899) (lf 112162668904506) (lf 12148170899) (lf 12148170899)) (node (lf 122610110882003) (lf 1022435875822960708) (lf 122610110882003) (lf 122610110882003)) (node (lf 136905775456441) (lf 140747554897942) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5973155865) (lf 16643981319) (lf 5973155865) (lf 5973155865)) (node (lf 1564735) (lf 136354743648356) (lf 1564735) (lf 1564735)) (node (lf 122610245034143) (lf 828759097855115276) (lf 122610245034143) (lf 122610245034143)) (node (lf 3514795) (lf 104465416306714) (lf 3514795) (lf 3514795))) (node (node (lf 99517413531813) (lf 837764092583657516) (lf 99517413531813) (lf 99517413531813)) (node (lf 4899528773) (lf 140754333843470) (lf 4899528773) (lf 4899528773)) (node (lf 108807751488355205353373736) (lf 1153009475066789902) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3440955) (lf 1153042461624074272) (lf 3440955) (lf 3440955)))) (node (node (node (lf 335897) (lf 3424627) (lf 140751448440912) (lf 335897)) (node (lf 103915460010125) (lf 1135020367875637326) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781650092566125265038) (lf 1044959919260631078) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 958547) (lf 101166881374228) (lf 958547) (lf 958547))) (node (node (lf 5435957261) (lf 139650057355271) (lf 5435957261) (lf 5435957261)) (node (lf 34638307581975) (lf 138550948364346) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798001593970114710) (lf 5534662810227242549260) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2089211) (lf 8560027923010472411158) (lf 2089211) (lf 2089211))) (node (node (lf 14832607393) (lf 1135001674701570092) (lf 14832607393) (lf 14832607393)) (node (lf 139650796044462) (lf 9298276031209849946212) (lf 139650796044462) (lf 139650796044462)) (node (lf 1892579) (lf 7674701295563557027852) (lf 1892579) (lf 1892579)) (node (lf 3244303) (lf 140753058463770) (lf 3244303) (lf 3244303))) (node (node (lf 96218610196643) (lf 11543642156) (lf 96218610196643) (lf 96218610196643)) (node (lf 13758980291) (lf 124804636295190) (lf 13758980291) (lf 13758980291)) (node (lf 909387) (lf 936845489046421518) (lf 909387) (lf 909387)) (node (lf 3162439) (lf 7231970443788607258660) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548871) (lf 3211609) (lf 1153024869840420902) (lf 548871)) (node (lf 11879653541) (lf 1144009971319881774) (lf 11879653541) (lf 11879653541)) (node (lf 112713566560397) (lf 124807320944666) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224444023323630321834) (lf 1153042460416114702) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 2885902347) (lf 3408255) (lf 1153049060304551992) (lf 2885902347)) (node (lf 131403519221927) (lf 1144039661758300260) (lf 131403519221927) (lf 131403519221927)) (node (lf 5839151171) (lf 140749837197368) (lf 5839151171) (lf 5839151171)) (node (lf 8121131109) (lf 936852081955274772) (lf 8121131109) (lf 8121131109))) (node (node (lf 115460667523219) (lf 13691314252) (lf 115460667523219) (lf 115460667523219)) (node (lf 34638576115739) (lf 119860592590926) (lf 34638576115739) (lf 34638576115739)) (node (lf 1126021967331868874) (lf 140746883760140) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 14093884496544902529086) (lf 7674674279463350894614) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 999903581619609750) (lf 1035941174596911182) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 55530505183301) (lf 1022424876948422668) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731273252903) (lf 96766552866830) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211553) (lf 936845490254381088) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597579) (lf 3514795) (lf 1044936280431722552) (lf 1597579)) (node (lf 12550774955) (lf 136351119769646) (lf 12550774955) (lf 12550774955)) (node (lf 52232238784587) (lf 1022431475360464928) (lf 52232238784587) (lf 52232238784587)) (node (lf 16980484269) (lf 108856348983316) (lf 16980484269) (lf 16980484269))) (node (node (lf 112711552835723) (lf 918828891043889196) (lf 1153042463637340222) (lf 112711552835723)) (node (lf 97318524526761) (lf 1035947767908483126) (lf 97318524526761) (lf 97318524526761)) (node (lf 14497235140) (lf 1022439173821022268) (lf 14497235140) (lf 14497235140)) (node (lf 17114783975) (lf 1044956066809085972) (lf 17114783975) (lf 17114783975))) (node (node (lf 963857191877664902) (lf 1035947770123173978) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 68723570860077) (lf 139652339056726) (lf 68723570860077) (lf 68723570860077)) (node (lf 1826911) (lf 7010483400919983849484) (lf 1826911) (lf 1826911)) (node (lf 9408965512754617893054) (lf 1153040261929697302) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8338730055520019054755) (lf 810743601981407276) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821732469624815622) (lf 1022418280012775438) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454243941) (lf 747675606019424270) (lf 62129454243941) (lf 62129454243941)) (node (lf 3522861) (lf 7674728328156437577760) (lf 3522861) (lf 3522861)))) (node (node (node (lf 581639) (lf 3359083) (lf 936856486444400708) (lf 581639)) (node (lf 97318390292645) (lf 981886985428484154) (lf 97318390292645) (lf 97318390292645)) (node (lf 122609573945487) (lf 1022439172210409508) (lf 122609573945487) (lf 122609573945487)) (node (lf 16040911023) (lf 140748226035732) (lf 16040911023) (lf 16040911023))) (node (node (lf 113810124955787) (lf 1474693) (lf 1153049061915164752) (lf 113810124955787)) (node (lf 103916265447603) (lf 8412643141396086767674) (lf 103916265447603) (lf 103916265447603)) (node (lf 135804653084887) (lf 1022431477910601798) (lf 135804653084887) (lf 135804653084887)) (node (lf 141303956054201) (lf 6789122477532624715798) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12416458905) (lf 17046741118) (lf 12416458905) (lf 12416458905)) (node (lf 4228309039) (lf 136354877866086) (lf 4228309039) (lf 4228309039)) (node (lf 140202699579551) (lf 891809492638416908) (lf 140202699579551) (lf 140202699579551)) (node (lf 3211529) (lf 127555160834074) (lf 3211529) (lf 3211529))) (node (node (lf 6641602578041397330052) (lf 7527109346167288709164) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5436416069) (lf 124805710135316) (lf 5436416069) (lf 5436416069)) (node (lf 136904835899561) (lf 7969732108252646506510) (lf 136904835899561) (lf 136904835899561)) (node (lf 3375425) (lf 1153012775078117412) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1187975) (lf 3375481) (lf 140752253747292) (lf 1187975)) (node (lf 6936768500368374268044) (lf 1117010367412633686) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62127843434573) (lf 124807187660860) (lf 62127843434573) (lf 62127843434573)) (node (lf 974899) (lf 108863462883348) (lf 974899) (lf 974899))) (node (node (lf 11879456911) (lf 1089590) (lf 11879456911) (lf 11879456911)) (node (lf 1515577) (lf 9298185936127558189114) (lf 1515577) (lf 1515577)) (node (lf 12691900403601495359512) (lf 6789041407241773760524) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 14020088513050675347548) (lf 6936723451720333836310) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14765490336) (lf 12080889910) (lf 14765490336) (lf 14765490336)) (node (lf 4228358201) (lf 9372081023002843512934) (lf 4228358201) (lf 4228358201)) (node (lf 59930430971973) (lf 7674737324360576057356) (lf 59930430971973) (lf 59930430971973)) (node (lf 3195157) (lf 7305649331493499338784) (lf 3195157) (lf 3195157))) (node (node (lf 783718705347707014) (lf 9298185928430976794668) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14698537163) (lf 124806382141462) (lf 14698537163) (lf 14698537163)) (node (lf 614443) (lf 1044931880103510030) (lf 614443) (lf 614443)) (node (lf 3293511) (lf 7674737337554715590692) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 548899) (lf 3342681) (lf 1153030367398641702) (lf 548899)) (node (lf 15637815465) (lf 9371783754641110941742) (lf 15637815465) (lf 15637815465)) (node (lf 130306960662733) (lf 124809468690458) (lf 130306960662733) (lf 130306960662733)) (node (lf 7584194637) (lf 720658405899026452) (lf 7584194637) (lf 7584194637))) (node (node (lf 13624254603) (lf 3539327) (lf 1153029269363392572) (lf 13624254603)) (node (lf 105015105904807) (lf 1144052855897833596) (lf 105015105904807) (lf 105015105904807)) (node (lf 1728659) (lf 855787289937690684) (lf 1728659) (lf 1728659)) (node (lf 8121147495) (lf 140750239547412) (lf 8121147495) (lf 8121147495))) (node (node (lf 1237015) (lf 1117004866834595916) (lf 1237015) (lf 1237015)) (node (lf 105016045559987) (lf 138552290541646) (lf 105016045559987) (lf 105016045559987)) (node (lf 191323345494106) (lf 792716007184711692) (lf 191323345494106) (lf 191323345494106)) (node (lf 141304358953183) (lf 7674692293861860409366) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 158331889188880) (lf 1117010365936238678) (lf 158331889188880) (lf 158331889188880)) (node (lf 11953940561512599404548) (lf 1022438071088152588) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 131407277777095) (lf 972855590743343118) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178789) (lf 1044931881311469600) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7158066364012550996100) (lf 3457381) (lf 891816092124102716) (lf 7158066364012550996100)) (node (lf 11745452171) (lf 9372080992216517935150) (lf 11745452171) (lf 11745452171)) (node (lf 52232238784527) (lf 1044959918857977888) (lf 52232238784527) (lf 52232238784527)) (node (lf 7584211047) (lf 738678302235164692) (lf 7584211047) (lf 7584211047))) (node (node (lf 7527046280383705464964) (lf 98967724548142) (lf 1153030369411907652) (lf 7527046280383705464964)) (node (lf 797232803100295312) (lf 16643981366) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 52232775721031) (lf 140752723607612) (lf 52232775721031) (lf 52232775721031)) (node (lf 66527500640313) (lf 720658405899059222) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 2214797335) (lf 15301640199) (lf 2214797335) (lf 2214797335)) (node (lf 139100906021045) (lf 14630649946) (lf 139100906021045) (lf 139100906021045)) (node (lf 69825364418639) (lf 1153009474932572172) (lf 69825364418639) (lf 69825364418639)) (node (lf 17249059068) (lf 96767760924698) (lf 17249059068) (lf 17249059068))) (node (node (lf 10773348921001831055364) (lf 9297942734051098345516) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 127007486173379) (lf 1022424877082640398) (lf 127007486173379) (lf 127007486173379)) (node (lf 62129454243881) (lf 140747018027022) (lf 62129454243881) (lf 62129454243881)) (node (lf 3522863) (lf 7969885240535582031904) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1630343) (lf 3375473) (lf 140750643134532) (lf 1630343)) (node (lf 95119232770189) (lf 1135009372759359546) (lf 95119232770189) (lf 95119232770189)) (node (lf 122609439694991) (lf 1022418281623388198) (lf 122609439694991) (lf 122609439694991)) (node (lf 62129722695761) (lf 936838887815544852) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7600770206283894702214) (lf 125356405981191) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 846777897163571364) (lf 9298122885732774887482) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 135804250415255) (lf 1022438075651555408) (lf 135804250415255) (lf 135804250415255)) (node (lf 1153058410315055288) (lf 7969714098252183502870) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 50031738707987) (lf 125353251962980) (lf 50031738707987) (lf 50031738707987)) (node (lf 69823216705591) (lf 16912449648) (lf 69823216705591) (lf 69823216705591)) (node (lf 1144036915530088606) (lf 999895883695505420) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3326217) (lf 140750239547418) (lf 3326217) (lf 3326217))) (node (node (lf 8412526040113757855876) (lf 918828889500385324) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7047094345) (lf 124807186710548) (lf 7047094345) (lf 7047094345)) (node (lf 136355080093864) (lf 7305658328797149446158) (lf 136355080093864) (lf 136355080093864)) (node (lf 3547567) (lf 891809494249029668) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1253509) (lf 3473785) (lf 7674692312553558081592) (lf 1253509)) (node (lf 8707709974640019669132) (lf 1026940573888315482) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62127843418129) (lf 124807858749510) (lf 62127843418129) (lf 62127843418129)) (node (lf 2056439) (lf 122057602613268) (lf 2056439) (lf 2056439))) (node (node (lf 14026940557) (lf 136347495350279) (lf 14026940557) (lf 14026940557)) (node (lf 66524279136297) (lf 125358016593996) (lf 66524279136297) (lf 66524279136297)) (node (lf 16711884953) (lf 76967558938636) (lf 16711884953) (lf 16711884953)) (node (lf 114852565098911132447113276) (lf 1153012774138593302) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 88521357582479) (lf 125356406456420) (lf 88521357582479) (lf 88521357582479)) (node (lf 175926021685304) (lf 124803965157388) (lf 175926021685304) (lf 175926021685304)) (node (lf 107598678076773038304280644) (lf 8560226075896518934540) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326229) (lf 792724804620042272) (lf 3326229) (lf 3326229))) (node (node (lf 1035923583015338118) (lf 927840490962403374) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8043708269824413548682) (lf 1022421579084578838) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056429) (lf 1153022669206519822) (lf 2056429) (lf 2056429)) (node (lf 3440973) (lf 1153040262869221412) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1335429) (lf 3473755) (lf 1153049059096592422) (lf 1335429)) (node (lf 3154485291) (lf 9371873826633658515502) (lf 3154485291) (lf 3154485291)) (node (lf 130305886822541) (lf 1022408385615937568) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315693613) (lf 882787994900283412) (lf 7315693613) (lf 7315693613))) (node (node (lf 1155085) (lf 1294471) (lf 1153040264479834172) (lf 1155085)) (node (lf 131403384938639) (lf 102262098051126) (lf 131403384938639) (lf 131403384938639)) (node (lf 14698569923) (lf 891816086956720188) (lf 14698569923) (lf 14698569923)) (node (lf 8523800663) (lf 990900775847247892) (lf 8523800663) (lf 8523800663))) (node (node (lf 10256777044238889312262) (lf 14362386518) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 9224227824150620029098) (lf 9298194954321929224270) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1810651) (lf 1153003977374351372) (lf 1810651) (lf 1810651)) (node (lf 141304358756543) (lf 1153025968278323222) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1335331) (lf 15302115428) (lf 1335331) (lf 1335331)) (node (lf 15369543875) (lf 140754333827084) (lf 15369543875) (lf 15369543875)) (node (lf 128108608413863) (lf 5903633721598635327502) (lf 128108608413863) (lf 128108608413863)) (node (lf 3309861) (lf 7305739403486046912544) (lf 3309861) (lf 3309861)))) (node (node (node (lf 565253) (lf 3424615) (lf 999902483181191228) (lf 565253)) (node (lf 1417261) (lf 119858847760438) (lf 1417261) (lf 1417261)) (node (lf 100949364581849158054887438) (lf 124806382256164) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8523735143) (lf 855771894291628052) (lf 8523735143) (lf 8523735143))) (node (node (lf 81605370723237347941498886) (lf 981880385338818606) (lf 1153043563551637572) (lf 81605370723237347941498886)) (node (lf 1466419) (lf 1117018059967332406) (lf 1466419) (lf 1466419)) (node (lf 47834326425623) (lf 1044959920871243838) (lf 47834326425623) (lf 47834326425623)) (node (lf 13872496543862660726840) (lf 882787994900316182) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 3825410069) (lf 1089648) (lf 3825410069) (lf 3825410069)) (node (lf 139100905971885) (lf 8486529214475047567450) (lf 139100905971885) (lf 139100905971885)) (node (lf 122610245099727) (lf 8560027917512914272268) (lf 122610245099727) (lf 122610245099727)) (node (lf 3195139) (lf 96768029392922) (lf 3195139) (lf 3195139))) (node (node (lf 125905424130211) (lf 981883686356729900) (lf 125905424130211) (lf 125905424130211)) (node (lf 1035941177349128326) (lf 1022438071222370318) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66527500738633) (lf 6789122473134578204686) (lf 66527500738633) (lf 66527500738633)) (node (lf 3277113) (lf 8560226086891635212320) (lf 3277113) (lf 3277113)))) (node (node (node (lf 204805) (lf 3482023) (lf 972891880533196880) (lf 204805)) (node (lf 130304007577765) (lf 13825900622) (lf 130304007577765) (lf 130304007577765)) (node (lf 8781650092566125297862) (lf 1022424878693253158) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1657386792662138960) (lf 846767993437601812) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1140973581) (lf 136351522529400) (lf 1140973581) (lf 1140973581)) (node (lf 103366442524836) (lf 125356808634426) (lf 103366442524836) (lf 103366442524836)) (node (lf 135804116066455) (lf 140754334384208) (lf 135804116066455) (lf 135804116066455)) (node (lf 1040507) (lf 6789140491931134230550) (lf 1040507) (lf 1040507))) (node (node (lf 1270064576834265106) (lf 138547391594608) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 140200551866543) (lf 139654889193596) (lf 140200551866543) (lf 140200551866543)) (node (lf 843875) (lf 8560117989505461846028) (lf 843875) (lf 843875)) (node (lf 3260685) (lf 140751447654426) (lf 3260685) (lf 3260685))) (node (node (lf 88858040197222780681601030) (lf 117659287601196) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5167996995) (lf 124809468690452) (lf 5167996995) (lf 5167996995)) (node (lf 1007725) (lf 846773496498847758) (lf 1007725) (lf 1007725)) (node (lf 3227973) (lf 140749300858916) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1384601) (lf 3391869) (lf 7674728341350577111096) (lf 1384601)) (node (lf 11142328850567594852390) (lf 15436513382) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 114912858316945) (lf 17181728944) (lf 114912858316945) (lf 114912858316945)) (node (lf 2056419) (lf 882806686598234132) (lf 2056419) (lf 2056419))) (node (node (lf 7674638256168252850316) (lf 12483338298) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 101716906541208) (lf 138552156323916) (lf 101716906541208) (lf 101716906541208)) (node (lf 51133398212635) (lf 96766418649100) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153060609606910140) (lf 882802294054748182) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 122606352326799) (lf 117658348077110) (lf 122606352326799) (lf 122606352326799)) (node (lf 4765294659) (lf 1022407284762116108) (lf 4765294659) (lf 4765294659)) (node (lf 130307766132933) (lf 1153042460281896972) (lf 130307766132933) (lf 130307766132933)) (node (lf 3277079) (lf 7674593220167616217120) (lf 3277079) (lf 3277079))) (node (node (lf 7046766631) (lf 1026919682764734510) (lf 7046766631) (lf 7046766631)) (node (lf 51132727140421) (lf 1022439171270885398) (lf 51132727140421) (lf 51132727140421)) (node (lf 2056431) (lf 7674728318260832927758) (lf 2056431) (lf 2056431)) (node (lf 3490127) (lf 936845490657034278) (lf 3490127) (lf 3490127)))))) (node (node (node (node (node (lf 90119) (lf 3424599) (lf 1153022670817132582) (lf 90119)) (node (lf 11879653543) (lf 981880382318624814) (lf 11879653543) (lf 11879653543)) (node (lf 100344827885064449117683724) (lf 15235153946) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 2056395) (lf 8560226076996030562318) (lf 2056395) (lf 2056395))) (node (node (lf 2885787659) (lf 3539325) (lf 1153035866164822072) (lf 2885787659)) (node (lf 97318524510351) (lf 1035953270701211748) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027423888) (lf 1022424879901212728) (lf 14027423888) (lf 14027423888)) (node (lf 1728691) (lf 140749836845076) (lf 1728691) (lf 1728691))) (node (node (lf 5570256915) (lf 1116994970222804999) (lf 5570256915) (lf 5570256915)) (node (lf 1116994424494424216) (lf 9150621000632472748108) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1126021967399051474) (lf 936825693675880460) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 69826975096895) (lf 140749300744214) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 122608365592719) (lf 1135009371282964538) (lf 122608365592719) (lf 122608365592719)) (node (lf 14161600707) (lf 846753702403866636) (lf 14161600707) (lf 14161600707)) (node (lf 1044961022799544484) (lf 720654007852498958) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3244315) (lf 855780696961564704) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597575) (lf 3277151) (lf 972878686393663544) (lf 1597575)) (node (lf 3959775243) (lf 125356003328046) (lf 3959775243) (lf 3959775243)) (node (lf 8707854107422429315212) (lf 1022421579755667488) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676941) (lf 91262015455252) (lf 15906676941) (lf 15906676941))) (node (node (lf 9731940491) (lf 98967590330412) (lf 1153030369009254462) (lf 9731940491)) (node (lf 8781505959783715651726) (lf 14362001462) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14832836805) (lf 990895278759051324) (lf 14832836805) (lf 14832836805)) (node (lf 17114800375) (lf 1044949469739221012) (lf 17114800375) (lf 17114800375))) (node (node (lf 711652314142883974) (lf 14630469639) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1548349) (lf 14362214486) (lf 1548349) (lf 1548349)) (node (lf 1810637) (lf 6051252709085342334988) (lf 1810637) (lf 1810637)) (node (lf 9445881521099734106302) (lf 8117504223624242528278) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 11476983971) (lf 1035953269224816740) (lf 11476983971) (lf 11476983971)) (node (lf 56630687948871) (lf 1022407284896333838) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076843046387410583718) (lf 7674521152677973508110) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3375405) (lf 1153024869437767712) (lf 3375405) (lf 3375405)))) (node (node (node (lf 122887) (lf 3260777) (lf 936853187909517374) (lf 122887)) (node (lf 11068532857727317475340) (lf 139650057355318) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 122609573945543) (lf 1022424878559035428) (lf 122609573945543) (lf 122609573945543)) (node (lf 7449731119) (lf 990879885126008852) (lf 7449731119) (lf 7449731119))) (node (node (lf 113810124972175) (lf 1116988374025961518) (lf 1153049061244076102) (lf 113810124972175)) (node (lf 12550824099) (lf 918836586081779770) (lf 12550824099) (lf 12550824099)) (node (lf 119311441748167) (lf 1022439174357893188) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775325369) (lf 6051252714582900473878) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10805780631) (lf 16644104312) (lf 10805780631) (lf 10805780631)) (node (lf 4228341815) (lf 138553766936676) (lf 4228341815) (lf 4228341815)) (node (lf 140202699612319) (lf 846773496364630028) (lf 140202699612319) (lf 140202699612319)) (node (lf 3547567) (lf 107763951239194) (lf 3547567) (lf 3547567))) (node (node (lf 125905692598437) (lf 11543167020) (lf 125905692598437) (lf 125905692598437)) (node (lf 5436416071) (lf 15233925140) (lf 5436416071) (lf 5436416071)) (node (lf 136904835916005) (lf 792723703900438542) (lf 136904835916005) (lf 136904835916005)) (node (lf 3473723) (lf 1153043561135718432) (lf 3473723) (lf 3473723)))) (node (node (node (lf 598041) (lf 3473779) (lf 999917876343980120) (lf 598041)) (node (lf 130304812884133) (lf 981902378591273046) (lf 130304812884133) (lf 130304812884133)) (node (lf 8781650092016033906830) (lf 140752723427366) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 958515) (lf 103365904662548) (lf 958515) (lf 958515))) (node (node (lf 5436088337) (lf 102263507337270) (lf 5436088337) (lf 5436088337)) (node (lf 93696104730989123407855654) (lf 139650460008506) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1777753) (lf 5903597691702104670220) (lf 1777753) (lf 1777753)) (node (lf 2056411) (lf 1153011674626949142) (lf 2056411) (lf 2056411))) (node (node (lf 14832607373) (lf 963865988372807726) (lf 14832607373) (lf 14832607373)) (node (lf 139650796044446) (lf 9372063007504822370404) (lf 139650796044446) (lf 139650796044446)) (node (lf 1859779) (lf 1153025967607234572) (lf 1859779) (lf 1859779)) (node (lf 3260687) (lf 792723705108398112) (lf 3260687) (lf 3260687))) (node (node (lf 127004935774371) (lf 136350985551916) (lf 127004935774371) (lf 127004935774371)) (node (lf 14698520779) (lf 1022405086409916438) (lf 14698520779) (lf 14698520779)) (node (lf 909355) (lf 972874286065451022) (lf 909355) (lf 909355)) (node (lf 3211591) (lf 1153024869706203172) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 155659) (lf 3227993) (lf 7674701309857208188966) (lf 155659)) (node (lf 12416524453) (lf 102266258800686) (lf 12416524453) (lf 12416524453)) (node (lf 121510062301381) (lf 124807723647002) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941613) (lf 1153043559927758862) (lf 1941613) (lf 1941613))) (node (node (lf 5033385995) (lf 3441023) (lf 1153025970828460092) (lf 5033385995)) (node (lf 105015240155279) (lf 1135033562015170662) (lf 105015240155279) (lf 105015240155279)) (node (lf 1761491) (lf 140752723574840) (lf 1761491) (lf 1761491)) (node (lf 8389566565) (lf 140750105313300) (lf 8389566565) (lf 8389566565))) (node (node (lf 1243006692703223812) (lf 1026932874152804428) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 94905178124558541550665770) (lf 126457662455886) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1810525) (lf 675616911664529420) (lf 1810525) (lf 1810525)) (node (lf 14093884496544902398014) (lf 8560117995003019984918) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 999903581619609742) (lf 1117005967889727566) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 11953832472922519257092) (lf 1022425976460066828) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 108203214782563847118798918) (lf 828740400520003598) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244321) (lf 972874287273410592) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1335443) (lf 3375461) (lf 140749837828152) (lf 1335443)) (node (lf 11611234443) (lf 138550143057966) (lf 11611234443) (lf 11611234443)) (node (lf 44535523139599) (lf 1022435873407041568) (lf 44535523139599) (lf 44535523139599)) (node (lf 15906480301) (lf 114354578210836) (lf 15906480301) (lf 15906480301))) (node (node (lf 11611021453) (lf 11543814188) (lf 1153049060707205182) (lf 11611021453)) (node (lf 97318524526737) (lf 15301640246) (lf 97318524526737) (lf 97318524526737)) (node (lf 14765670596) (lf 1044938474623098940) (lf 14765670596) (lf 14765670596)) (node (lf 17114783959) (lf 140752253059092) (lf 17114783959) (lf 17114783959))) (node (node (lf 963857191810515078) (lf 119855693824090) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8389107757) (lf 1144031961552912470) (lf 8389107757) (lf 8389107757)) (node (lf 52232909938767) (lf 7231844329804901122060) (lf 52232909938767) (lf 52232909938767)) (node (lf 141304359002361) (lf 1153043560464629782) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1351717) (lf 783720896786710572) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768226848774) (lf 846754801915494414) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500755045) (lf 96766552915982) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359023) (lf 8560172043696106668064) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1171591) (lf 3391851) (lf 990899681972944964) (lf 1171591)) (node (lf 103915728511147) (lf 12483723322) (lf 103915728511147) (lf 103915728511147)) (node (lf 131405666967695) (lf 1044959919126413348) (lf 131405666967695) (lf 131405666967695)) (node (lf 17114718415) (lf 96768029392916) (lf 17114718415) (lf 17114718415))) (node (node (lf 113811198697611) (lf 1474567) (lf 1153043564893814872) (lf 113811198697611)) (node (lf 101716973740197) (lf 9298086856935755857978) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610110881943) (lf 1022439174492110918) (lf 122610110881943) (lf 122610110881943)) (node (lf 136904835801273) (lf 7231844335302459260950) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14563942553) (lf 17046757502) (lf 14563942553) (lf 14563942553)) (node (lf 8523341879) (lf 138553901154406) (lf 8523341879) (lf 8523341879)) (node (lf 140202699514015) (lf 936845488912203788) (lf 140202699514015) (lf 140202699514015)) (node (lf 3227913) (lf 17181311002) (lf 3227913) (lf 3227913))) (node (node (lf 8412490009117514285188) (lf 837764096207568940) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5973286981) (lf 15235153940) (lf 5973286981) (lf 5973286981)) (node (lf 136355080093924) (lf 8560027918612425900046) (lf 136355080093924) (lf 136355080093924)) (node (lf 3408193) (lf 828759099465728036) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1253511) (lf 3408249) (lf 140752387965022) (lf 1253511)) (node (lf 8707709976289488486564) (lf 1135024765922148438) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535523155985) (lf 138001327194172) (lf 44535523155985) (lf 44535523155985)) (node (lf 811059) (lf 114361021104148) (lf 811059) (lf 811059))) (node (node (lf 14026940559) (lf 1105974) (lf 14026940559) (lf 14026940559)) (node (lf 3825655849) (lf 113263388508236) (lf 3825655849) (lf 3825655849)) (node (lf 1549304248486395928) (lf 7674485122781442850828) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 14020088513050675347516) (lf 7231871356900223533078) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 120958896832652) (lf 117659825061974) (lf 120958896832652) (lf 120958896832652)) (node (lf 4228358177) (lf 138001326563388) (lf 4228358177) (lf 4228358177)) (node (lf 64328477483045) (lf 7969885229540465754124) (lf 64328477483045) (lf 64328477483045)) (node (lf 3227925) (lf 7674584212968361459744) (lf 3227925) (lf 3227925))) (node (node (lf 8486285992611741450374) (lf 1035922479812231212) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13893197963) (lf 1022418280549646358) (lf 13893197963) (lf 13893197963)) (node (lf 109412288176133264657432618) (lf 140749300678670) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3342663) (lf 1153030367264423972) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359067) (lf 8560226090190170095654) (lf 77978150488493595035746308)) (node (lf 15637881001) (lf 112161863598126) (lf 15637881001) (lf 15637881001)) (node (lf 121510062301325) (lf 127558583386138) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584194605) (lf 738672804676943892) (lf 7584194605) (lf 7584194605))) (node (node (lf 11476787339) (lf 10604290102) (lf 1153030368875036732) (lf 11476787339)) (node (lf 96218744414351) (lf 963872580610506806) (lf 96218744414351) (lf 96218744414351)) (node (lf 14698602707) (lf 1022421581634715708) (lf 14698602707) (lf 14698602707)) (node (lf 8121147479) (lf 936856480001851412) (lf 8121147479) (lf 8121147479))) (node (node (lf 10256632912558071889926) (lf 963883578881130574) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 105016045559979) (lf 139651802185806) (lf 105016045559979) (lf 105016045559979)) (node (lf 191323345494092) (lf 6789077436038792790028) (lf 191323345494092) (lf 191323345494092)) (node (lf 141304358953151) (lf 8560136009401529499670) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 10805829785) (lf 1135024764445753430) (lf 10805829785) (lf 10805829785)) (node (lf 11953940561512800755716) (lf 1022439170599796748) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 131407277777063) (lf 999877188910219278) (lf 131407277777063) (lf 131407277777063)) (node (lf 3195173) (lf 140749300826144) (lf 3195173) (lf 3195173)))) (node (node (node (lf 106501) (lf 3539301) (lf 936852088397889596) (lf 106501)) (node (lf 12550758563) (lf 102266661453878) (lf 12550758563) (lf 12550758563)) (node (lf 52232104534031) (lf 140752723378208) (lf 52232104534031) (lf 52232104534031)) (node (lf 8523751535) (lf 747685501624123412) (lf 8523751535) (lf 8523751535))) (node (node (lf 1171471) (lf 95666437537838) (lf 1153035866970128452) (lf 1171471)) (node (lf 97318457409680) (lf 16912449590) (lf 97318457409680) (lf 97318457409680)) (node (lf 52232775720983) (lf 140754334220348) (lf 52232775720983) (lf 52232775720983)) (node (lf 13872496543863466164312) (lf 738672804676976662) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 3825410071) (lf 15436128358) (lf 3825410071) (lf 3825410071)) (node (lf 12685107373) (lf 136354072559706) (lf 12685107373) (lf 12685107373)) (node (lf 1576312102422495310) (lf 6789140486433576091660) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 17249059064) (lf 828750296124751898) (lf 17249059064) (lf 17249059064))) (node (node (lf 10773348923201055662084) (lf 9371729710346070769708) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 127008023044291) (lf 1022425976594284558) (lf 127008023044291) (lf 127008023044291)) (node (lf 66528037642341) (lf 6051252710184853962766) (lf 66528037642341) (lf 66528037642341)) (node (lf 3424567) (lf 8560181050895361425440) (lf 3424567) (lf 3424567)))) (node (node (node (lf 139271) (lf 3408241) (lf 936857585956028486) (lf 139271)) (node (lf 103915460059277) (lf 1144016572014116922) (lf 103915460059277) (lf 103915460059277)) (node (lf 122609439662223) (lf 846767996055027750) (lf 122609439662223) (lf 122609439662223)) (node (lf 13577312605488510992464) (lf 1044925280483049492) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7600842263877932630150) (lf 125356406268004) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 103366442524850) (lf 119859250413626) (lf 103366442524850) (lf 103366442524850)) (node (lf 118211661586583) (lf 1022439175163199568) (lf 118211661586583) (lf 118211661586583)) (node (lf 1121531562716496056) (lf 8560009908611962896406) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 50031738707979) (lf 1117018060839911524) (lf 50031738707979) (lf 50031738707979)) (node (lf 69823216705583) (lf 17046683760) (lf 69823216705583) (lf 69823216705583)) (node (lf 1144036915530023070) (lf 1044931879969292300) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3178765) (lf 140750642249754) (lf 3178765) (lf 3178765))) (node (node (lf 1368103) (lf 113261241024556) (lf 1368103) (lf 1368103)) (node (lf 7047159881) (lf 124807723646996) (lf 7047159881) (lf 7047159881)) (node (lf 136355080077480) (lf 7674593210272011567118) (lf 136355080077480) (lf 136355080077480)) (node (lf 3424579) (lf 936845490522816548) (lf 3424579) (lf 3424579)))) (node (node (node (lf 1384581) (lf 3187075) (lf 1153024871048380472) (lf 1384581)) (node (lf 8707709976289488437388) (lf 1117012566435889242) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12396576851988690042896) (lf 114361021259856) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023651) (lf 127555160834068) (lf 2023651) (lf 2023651))) (node (node (lf 11879587985) (lf 138547391594550) (lf 11879587985) (lf 11879587985)) (node (lf 11511308765289750265880) (lf 126457528238156) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 136354006220952) (lf 720652908340871180) (lf 136354006220952) (lf 136354006220952)) (node (lf 141304224653501) (lf 828759098526203926) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 105014166282391) (lf 138550545989756) (lf 105014166282391) (lf 105014166282391)) (node (lf 175926021685280) (lf 1022399588180606988) (lf 175926021685280) (lf 175926021685280)) (node (lf 107598678076773038304280612) (lf 1153035863212032012) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162391) (lf 6789149504627947126816) (lf 3162391) (lf 3162391))) (node (node (lf 1384489) (lf 963869287981432878) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 1022424877619511318) (lf 1679437) (lf 1679437)) (node (lf 1941707) (lf 1153024868229808142) (lf 1941707) (lf 1941707)) (node (lf 3408207) (lf 828759099599945766) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1597573) (lf 3490139) (lf 846777896827060280) (lf 1597573)) (node (lf 3020251171) (lf 8043744282121173909550) (lf 3020251171) (lf 3020251171)) (node (lf 8707854109071898132676) (lf 124806382223392) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8389501005) (lf 936831191234035732) (lf 8389501005) (lf 8389501005))) (node (node (lf 9887652990688889487364) (lf 126454441500774) (lf 1153042463503122492) (lf 9887652990688889487364)) (node (lf 131404458745999) (lf 1135009369000722486) (lf 131404458745999) (lf 131404458745999)) (node (lf 14698569875) (lf 1022425979681292348) (lf 14698569875) (lf 14698569875)) (node (lf 8523800631) (lf 140750776483860) (lf 8523800631) (lf 8523800631))) (node (node (lf 87421443301523) (lf 14362402902) (lf 87421443301523) (lf 87421443301523)) (node (lf 1126004373065261234) (lf 9371981930616901648462) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 139103053766861) (lf 747674506507796492) (lf 139103053766861) (lf 139103053766861)) (node (lf 140204310388959) (lf 7674728322658879438870) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 2617548835) (lf 15436333158) (lf 2617548835) (lf 2617548835)) (node (lf 15369609413) (lf 124804099375118) (lf 15369609413) (lf 15369609413)) (node (lf 131407143297191) (lf 6124994650483552600078) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162407) (lf 7674674284960909033504) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1155205) (lf 3457383) (lf 1044938479454978108) (lf 1155205)) (node (lf 33538124849165) (lf 1474614) (lf 33538124849165) (lf 33538124849165)) (node (lf 100949364644900102929465358) (lf 1022418281489170468) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449927759) (lf 882793492458504212) (lf 7449927759) (lf 7449927759))) (node (node (lf 9961593105863934074886) (lf 11678031918) (lf 1153049061109858372) (lf 9961593105863934074886)) (node (lf 3959873587) (lf 1135032458745249846) (lf 3959873587) (lf 3959873587)) (node (lf 52232641372183) (lf 140754334236734) (lf 52232641372183) (lf 52232641372183)) (node (lf 141303956299993) (lf 891795194289274902) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 5972893717) (lf 917511) (lf 5972893717) (lf 5972893717)) (node (lf 16980091061) (lf 9372081016405773746266) (lf 16980091061) (lf 16980091061)) (node (lf 140202699612375) (lf 1153011673955860492) (lf 140202699612375) (lf 140202699612375)) (node (lf 3260675) (lf 140748494503962) (lf 3260675) (lf 3260675))) (node (node (lf 99517413499043) (lf 12081004588) (lf 99517413499043) (lf 99517413499043)) (node (lf 1035945575395639430) (lf 1022439170734014478) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66528037642313) (lf 7010483402019495477262) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309881) (lf 1153035864554209312) (lf 3309881) (lf 3309881)))) (node (node (node (lf 204817) (lf 3539313) (lf 990906279042711632) (lf 204817)) (node (lf 103915728511117) (lf 1026933976818548814) (lf 103915728511117) (lf 103915728511117)) (node (lf 8191291231262545068174) (lf 1022425978204897318) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1657386792527921232) (lf 936839987327189012) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 2214731791) (lf 136351522422791) (lf 2214731791) (lf 2214731791)) (node (lf 34638441930791) (lf 126456320278586) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076798002144061571270) (lf 1044959923018727518) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1007707) (lf 6936714444521079078934) (lf 1007707) (lf 1007707))) (node (node (lf 1270064576834265098) (lf 1144050653250650119) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 140200551866527) (lf 9150621013826612281444) (lf 140200551866527) (lf 140200551866527)) (node (lf 811075) (lf 1153022669072302092) (lf 811075) (lf 811075)) (node (lf 3326221) (lf 1044953867785797658) (lf 3326221) (lf 3326221))) (node (node (lf 88859811084653856798556166) (lf 119858310889516) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6107537483) (lf 127558583386132) (lf 6107537483) (lf 6107537483)) (node (lf 893003) (lf 855780695753605134) (lf 893003) (lf 893003)) (node (lf 3260741) (lf 6936804524210208047140) (lf 3260741) (lf 3260741)))) (node (node (node (lf 756688309946728580) (lf 3416479) (lf 8560172056890246201400) (lf 756688309946728580)) (node (lf 11142328850567594852366) (lf 1474672) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14027440332) (lf 17181925552) (lf 14027440332) (lf 14027440332)) (node (lf 2056403) (lf 891813885987192852) (lf 2056403) (lf 2056403))) (node (node (lf 1204243) (lf 12483354682) (lf 1204243) (lf 1204243)) (node (lf 136351858458792) (lf 139651667968076) (lf 136351858458792) (lf 136351858458792)) (node (lf 52232909905947) (lf 828739301008375820) (lf 52232909905947) (lf 52232909905947)) (node (lf 1153060609606779068) (lf 891809493309505558) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 122608365609119) (lf 1294390) (lf 122608365609119) (lf 122608365609119)) (node (lf 97322144410151951708749891) (lf 1022408384273760268) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 130307766132901) (lf 1153043559793541132) (lf 130307766132901) (lf 130307766132901)) (node (lf 3293463) (lf 8560036935707285307424) (lf 3293463) (lf 3293463))) (node (node (lf 3825541157) (lf 1035926882019491886) (lf 3825541157) (lf 3825541157)) (node (lf 44535388872717) (lf 1044959918186889238) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958091) (lf 1153029266276384782) (lf 1958091) (lf 1958091)) (node (lf 3178833) (lf 1044931881714122790) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 155655) (lf 3490135) (lf 7010609516003201613862) (lf 155655)) (node (lf 12416524455) (lf 1035923578652377134) (lf 12416524455) (lf 12416524455)) (node (lf 100344827939109294114947084) (lf 103360737280026) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2056363) (lf 1153035863346249742) (lf 2056363) (lf 2056363))) (node (node (lf 5033271307) (lf 3359103) (lf 1153040264211398712) (lf 5033271307)) (node (lf 105015240155303) (lf 1117018063994028132) (lf 105015240155303) (lf 105015240155303)) (node (lf 1728595) (lf 1022431476971077688) (lf 1728595) (lf 1728595)) (node (lf 1126035161941164210) (lf 855787287454646292) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 12013723795) (lf 1135009369605242938) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 117661569302606) (lf 1531963) (lf 1531963)) (node (lf 1126021967399051466) (lf 972854491231715340) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 69826438225983) (lf 6936804516513626652694) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 855771900802154638) (lf 13691502668) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 8338874188302428700867) (lf 1022420478901846028) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1062975421309026468) (lf 738668406630416398) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3277083) (lf 882802294725836832) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1204363) (lf 3318163) (lf 990893084903178296) (lf 1204363)) (node (lf 11745468587) (lf 126455514972206) (lf 11745468587) (lf 11745468587)) (node (lf 8707854109071898083468) (lf 1022424878290599968) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906676909) (lf 11811373076) (lf 15906676909) (lf 15906676909))) (node (node (lf 11610988683) (lf 94566925910060) (lf 8560226103384309628990) (lf 11610988683)) (node (lf 8781505959783715618958) (lf 1035945568885194806) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 120960776290500) (lf 1022438074309378108) (lf 120960776290500) (lf 120960776290500)) (node (lf 16712130791) (lf 140751447654420) (lf 16712130791) (lf 16712130791))) (node (node (lf 7895918115861830975622) (lf 1026940570734198874) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4094124077) (lf 136353804124246) (lf 4094124077) (lf 4094124077)) (node (lf 2072797) (lf 792721504742932492) (lf 2072797) (lf 2072797)) (node (lf 9445881521099733975230) (lf 8560226081394077073430) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12013854883) (lf 1117018062517633124) (lf 12013854883) (lf 12013854883)) (node (lf 98530627489893313900199942) (lf 1022408384407977998) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870067985174806694) (lf 8117243010447808053262) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391789) (lf 1153025968949411872) (lf 3391789) (lf 3391789)))) (node (node (node (lf 188423) (lf 3309929) (lf 1044939578966605886) (lf 188423)) (node (lf 11068532865973856059404) (lf 927843789899939898) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 131405666967751) (lf 1022425978070679588) (lf 131405666967751) (lf 131405666967751)) (node (lf 17114718439) (lf 999887084514967572) (lf 17114718439) (lf 17114718439))) (node (node (lf 113811198713999) (lf 12080701494) (lf 1153042464845299792) (lf 113811198713999)) (node (lf 12550824083) (lf 8043708259921224646714) (lf 12550824083) (lf 12550824083)) (node (lf 119311441748119) (lf 1044959921273897028) (lf 119311441748119) (lf 119311441748119)) (node (lf 141303956185305) (lf 6125039690877872898070) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12416393367) (lf 16912523388) (lf 12416393367) (lf 12416393367)) (node (lf 4228341807) (lf 139653278580836) (lf 4228341807) (lf 4228341807)) (node (lf 140202699579599) (lf 855780695619387404) (lf 140202699579599) (lf 140202699579599)) (node (lf 3383707) (lf 114361021104154) (lf 3383707) (lf 3383707))) (node (node (lf 125906229469349) (lf 1135001672419295276) (lf 125906229469349) (lf 125906229469349)) (node (lf 5973286983) (lf 124805307432980) (lf 5973286983) (lf 5973286983)) (node (lf 128108608659625) (lf 6789140487533087719438) (lf 128108608659625) (lf 128108608659625)) (node (lf 3522875) (lf 1153049058693939232) (lf 3522875) (lf 3522875)))) (node (node (node (lf 598057) (lf 3539315) (lf 140751985311832) (lf 598057)) (node (lf 130303739076749) (lf 14362771542) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 124806919225400) (lf 1712209) (lf 1712209)) (node (lf 974947) (lf 104465416306708) (lf 974947) (lf 974947))) (node (node (lf 9731956877) (lf 112159112134710) (lf 9731956877) (lf 9731956877)) (node (lf 93696104730989123407855638) (lf 8486529196882861523002) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1549287205854838808) (lf 6124958620587021942796) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 2056379) (lf 792724803948953622) (lf 2056379) (lf 2056379))) (node (node (lf 12617777292) (lf 1026916383156109358) (lf 12617777292) (lf 12617777292)) (node (lf 1144019321196232862) (lf 9372081021903331885156) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1859747) (lf 7674728317161321299980) (lf 1859747) (lf 1859747)) (node (lf 3326223) (lf 6789140497428692369440) (lf 3326223) (lf 3326223))) (node (node (lf 127005338443943) (lf 138550008840236) (lf 127005338443943) (lf 127005338443943)) (node (lf 13758980235) (lf 1022407285433204758) (lf 13758980235) (lf 13758980235)) (node (lf 811083) (lf 990888684574965774) (lf 811083) (lf 811083)) (node (lf 3227975) (lf 1153025969217847332) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 286731) (lf 3277145) (lf 1153025969352065062) (lf 286731)) (node (lf 15637749925) (lf 837765195719196718) (lf 15637749925) (lf 15637749925)) (node (lf 130306155323589) (lf 124807857881114) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584194661) (lf 1153049057485979662) (lf 7584194661) (lf 7584194661))) (node (node (lf 9597722763) (lf 3473791) (lf 7674728343549600366652) (lf 9597722763)) (node (lf 131404458762415) (lf 1144040761269928038) (lf 131404458762415) (lf 131404458762415)) (node (lf 1794259) (lf 140749837393976) (lf 1794259) (lf 1794259)) (node (lf 2023543) (lf 882809985133166612) (lf 2023543) (lf 2023543))) (node (node (lf 151734014066692) (lf 112159112429644) (lf 151734014066692) (lf 151734014066692)) (node (lf 94905178124558541550600218) (lf 13825343566) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718605901) (lf 5903633720499123699724) (lf 68725718605901) (lf 68725718605901)) (node (lf 14093884496544365527102) (lf 1153022669743390742) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 999903581552427150) (lf 1135020366399242318) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 97926681079912863791333380) (lf 1022431474018287628) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563847118798886) (lf 855761998686879758) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277089) (lf 990888685782925344) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597587) (lf 3391845) (lf 855787295105073212) (lf 1597587)) (node (lf 11745452195) (lf 139649654702126) (lf 11745452195) (lf 11745452195)) (node (lf 52232238784583) (lf 1022438072430329888) (lf 52232238784583) (lf 52232238784583)) (node (lf 1135037413527748780) (lf 127550328356884) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 13758505101) (lf 1026915281966759980) (lf 7674737355146901635140) (lf 13758505101)) (node (lf 797232803100295312) (lf 15435874358) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14765719748) (lf 1044959920737026108) (lf 14765719748) (lf 14765719748)) (node (lf 16577781975) (lf 140752387293204) (lf 16577781975) (lf 16577781975))) (node (node (lf 1253401) (lf 119855828041818) (lf 1253401) (lf 1253401)) (node (lf 103916399665325) (lf 125358956118106) (lf 103916399665325) (lf 103916399665325)) (node (lf 69825364451415) (lf 7674566187574735667212) (lf 69825364451415) (lf 69825364451415)) (node (lf 141304291885304) (lf 1153049058022850582) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 10773096719422698307588) (lf 6862972516317008347180) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 98531217821735768159698950) (lf 1022420479036063758) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642343) (lf 828740400520052750) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408175) (lf 1153029267484344352) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1237127) (lf 3457387) (lf 999906881227702340) (lf 1237127)) (node (lf 97318390292621) (lf 1026922981702271034) (lf 97318390292621) (lf 97318390292621)) (node (lf 122609439695047) (lf 140752723410980) (lf 122609439695047) (lf 122609439695047)) (node (lf 17114718383) (lf 828752495148040212) (lf 17114718383) (lf 17114718383))) (node (node (lf 113811198828687) (lf 1474695) (lf 1153049062720471132) (lf 113811198828687)) (node (lf 103915996995749) (lf 117660227125306) (lf 103915996995749) (lf 103915996995749)) (node (lf 135804250415303) (lf 1044959921408114758) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153058410315186392) (lf 7305631311597431685142) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 14564139161) (lf 1035953267547095140) (lf 14564139161) (lf 14564139161)) (node (lf 8523341871) (lf 139653412798566) (lf 8523341871) (lf 8523341871)) (node (lf 1144036915530088654) (lf 972874285931233292) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3260681) (lf 140749836845082) (lf 3260681) (lf 3260681))) (node (node (lf 8412526037914533249156) (lf 9371783753541599313964) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047028805) (lf 124806918242324) (lf 7047028805) (lf 7047028805)) (node (lf 128108541542568) (lf 1153011674090078222) (lf 128108541542568) (lf 128108541542568)) (node (lf 3473729) (lf 846773497975242788) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1384583) (lf 3424633) (lf 140753059053672) (lf 1384583)) (node (lf 8707655931444491223180) (lf 1144031965176905814) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62127843434513) (lf 124807321878590) (lf 62127843434513) (lf 62127843434513)) (node (lf 679987) (lf 118759067680788) (lf 679987) (lf 679987))) (node (node (lf 10805715085) (lf 125353251864630) (lf 10805715085) (lf 10805715085)) (node (lf 3825655833) (lf 117661435084876) (lf 3825655833) (lf 3825655833)) (node (lf 16711885015) (lf 1152999579327774732) (lf 16711885015) (lf 16711885015)) (node (lf 14020088513050675216444) (lf 7305658333195195957270) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 14765490316) (lf 119858848317530) (lf 14765490316) (lf 14765490316)) (node (lf 4228325409) (lf 127558583541864) (lf 4228325409) (lf 4228325409)) (node (lf 57731139018789) (lf 1153030365653811212) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277077) (lf 8560027928508030550048) (lf 3277077) (lf 3277077))) (node (node (lf 1035920284480454790) (lf 9371981911925203976236) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14698504387) (lf 846759199962005526) (lf 14698504387) (lf 14698504387)) (node (lf 1958125) (lf 7674674275065304383502) (lf 1958125) (lf 1958125)) (node (lf 3375437) (lf 7969930278730879074340) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1138821) (lf 3391835) (lf 1153035864956862502) (lf 1138821)) (node (lf 8560118009301034123428) (lf 113261375242286) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 130306155323533) (lf 17181728794) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389501029) (lf 96767089754132) (lf 8389501029) (lf 8389501029))) (node (node (lf 13624270987) (lf 102265185673274) (lf 8560226102284798001212) (lf 13624270987)) (node (lf 105015105904783) (lf 981886979388424246) (lf 105015105904783) (lf 105015105904783)) (node (lf 14430134467) (lf 882808887701962812) (lf 14430134467) (lf 14430134467)) (node (lf 8121147447) (lf 140750642249748) (lf 8121147447) (lf 8121147447))) (node (node (lf 10256777027746147745798) (lf 13825515598) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 103916399648939) (lf 9298185947122674466894) (lf 103916399648939) (lf 103916399648939)) (node (lf 14832853197) (lf 7674521151578461880332) (lf 14832853197) (lf 14832853197)) (node (lf 141304358887647) (lf 1153024868766679062) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10805829777) (lf 14631026778) (lf 10805829777) (lf 10805829777)) (node (lf 13758931139) (lf 1044959917515800588) (lf 13758931139) (lf 13758931139)) (node (lf 135805324288199) (lf 1044913185855012878) (lf 135805324288199) (lf 135805324288199)) (node (lf 3227941) (lf 7010591498306157215776) (lf 3227941) (lf 3227941)))) (node (node (node (lf 172037) (lf 3359079) (lf 972880885416919100) (lf 172037)) (node (lf 12550758539) (lf 113261777895478) (lf 12550758539) (lf 12550758539)) (node (lf 52232104501263) (lf 140754333990944) (lf 52232104501263) (lf 52232104501263)) (node (lf 7584211023) (lf 96767760924692) (lf 7584211023) (lf 7584211023))) (node (node (lf 9961448974183116652550) (lf 837765197128482862) (lf 8560262135479863541828) (lf 9961448974183116652550)) (node (lf 97318457376912) (lf 17046683702) (lf 97318457376912) (lf 97318457376912)) (node (lf 48934106488855) (lf 1022424880303865918) (lf 48934106488855) (lf 48934106488855)) (node (lf 13872496543863466164280) (lf 96767089786902) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5972893719) (lf 15435874311) (lf 5972893719) (lf 5972893719)) (node (lf 16980091067) (lf 138553095848026) (lf 16980091067) (lf 16980091067)) (node (lf 1576329145188302926) (lf 7674584201973245181964) (lf 1576329145188302926) (lf 1576329145188302926)) (node (lf 17249042680) (lf 936836688792256538) (lf 17249042680) (lf 17249042680))) (node (node (lf 95119098552483) (lf 837768498280611884) (lf 95119098552483) (lf 95119098552483)) (node (lf 127008023109831) (lf 1022431474152505358) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129454227529) (lf 6125039686479826386958) (lf 62129454227529) (lf 62129454227529)) (node (lf 3473719) (lf 1153030366995988512) (lf 3473719) (lf 3473719)))) (node (node (node (lf 204807) (lf 3441009) (lf 1044943977013116998) (lf 204807)) (node (lf 103915728511141) (lf 13691682892) (lf 103915728511141) (lf 103915728511141)) (node (lf 131405532684431) (lf 1022420480646676518) (lf 131405532684431) (lf 131405532684431)) (node (lf 1657386792662171752) (lf 140748494503956) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 7600842271574581174406) (lf 126455917895782) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 101167217918116) (lf 981886980865081402) (lf 101167217918116) (lf 101167217918116)) (node (lf 122609976533143) (lf 1044959922079203408) (lf 122609976533143) (lf 122609976533143)) (node (lf 1153058409375531192) (lf 1153009475603660822) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1270046982567772170) (lf 126452763590758) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 69823216672815) (lf 138555109113976) (lf 69823216672815) (lf 69823216672815)) (node (lf 1859683) (lf 140749300662284) (lf 1859683) (lf 1859683)) (node (lf 3195149) (lf 140750776483866) (lf 3195149) (lf 3195149))) (node (node (lf 30239724216359) (lf 8412643133699505373228) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663051) (lf 124807857881108) (lf 1663051) (lf 1663051)) (node (lf 909421) (lf 1153012773601722382) (lf 909421) (lf 909421)) (node (lf 3178821) (lf 999895885306118180) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1253521) (lf 3219847) (lf 7674701319752812838968) (lf 1253521)) (node (lf 1433647) (lf 1135026964945403994) (lf 1433647) (lf 1433647)) (node (lf 101553901283135817486237712) (lf 124808529838160) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023635) (lf 17181310996) (lf 2023635) (lf 2023635))) (node (node (lf 14027071633) (lf 918836587491065914) (lf 14027071633) (lf 14027071633)) (node (lf 136901614280873) (lf 13691125836) (lf 136901614280873) (lf 136901614280873)) (node (lf 1794139) (lf 738667307118788620) (lf 1794139) (lf 1794139)) (node (lf 141304224522429) (lf 846773497035718678) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 122606352326807) (lf 139650057617534) (lf 122606352326807) (lf 122606352326807)) (node (lf 175925887434784) (lf 124803965206540) (lf 175925887434784) (lf 175925887434784)) (node (lf 107598382910851810972958756) (lf 8560262104693537964044) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3211543) (lf 7231871362397781671968) (lf 3211543) (lf 3211543))) (node (node (lf 2751782949) (lf 981883686490947630) (lf 2751782949) (lf 2751782949)) (node (lf 44535388921869) (lf 1022425977131155478) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941675) (lf 7674701296663068655630) (lf 1941675) (lf 1941675)) (node (lf 3440975) (lf 846773498109460518) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1138823) (lf 3244381) (lf 882806693846089784) (lf 1138823)) (node (lf 3959791659) (lf 117659421818926) (lf 3959791659) (lf 3959791659)) (node (lf 8117504253868195217548) (lf 1022418281220735008) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389500973) (lf 972859988789870612) (lf 8389500973) (lf 8389500973))) (node (node (lf 9887797105876965343236) (lf 136350046134392) (lf 1153043563014766652) (lf 9887797105876965343236)) (node (lf 7010555477762724118670) (lf 13690830902) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14832836819) (lf 936852083230507068) (lf 14832836819) (lf 14832836819)) (node (lf 7986798679) (lf 972891874627551252) (lf 7986798679) (lf 7986798679))) (node (node (lf 118207768879251) (lf 117656670568534) (lf 118207768879251) (lf 118207768879251)) (node (lf 1126004373065261226) (lf 119861129461846) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 14832853197) (lf 96766418698252) (lf 14832853197) (lf 14832853197)) (node (lf 140204310257855) (lf 1153029266813255702) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 11208532131) (lf 1294448) (lf 11208532131) (lf 11208532131)) (node (lf 1026932878448541828) (lf 1022399588314824718) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 135805189808295) (lf 792716007318929422) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211559) (lf 8560118000500578123808) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1351813) (lf 3506535) (lf 140750106263612) (lf 1351813)) (node (lf 59926403915789) (lf 125356405981238) (lf 59926403915789) (lf 59926403915789)) (node (lf 100949364644899552838074382) (lf 846766896543399972) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449927727) (lf 891800691847462932) (lf 7449927727) (lf 7449927727))) (node (node (lf 9961593105863866925062) (lf 1026916381478387758) (lf 1153035867104346182) (lf 9961593105863866925062)) (node (lf 12550840499) (lf 126451354222646) (lf 12550840499) (lf 12550840499)) (node (lf 103367511432038939215151174) (lf 1022425980218163268) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141303956299961) (lf 936831191234068502) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 3825475609) (lf 1106032) (lf 3825475609) (lf 3825475609)) (node (lf 16980091053) (lf 126459138850916) (lf 16980091053) (lf 16980091053)) (node (lf 122610245099679) (lf 792724803277864972) (lf 122610245099679) (lf 122610245099679)) (node (lf 3326211) (lf 101166881374234) (lf 3326211) (lf 3326211))) (node (node (lf 125905692565667) (lf 1135006073687605292) (lf 125905692565667) (lf 125905692565667)) (node (lf 1035945575865442438) (lf 1044959917650018318) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 66528037642281) (lf 7674566188674247294990) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359035) (lf 8560262115688654241824) (lf 3359035) (lf 3359035)))) (node (node (node (lf 335889) (lf 3359091) (lf 999913478297469008) (lf 335889)) (node (lf 130304812916909) (lf 1035941176073306190) (lf 130304812916909) (lf 130304812916909)) (node (lf 8781587041621250719886) (lf 1022431475763118118) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 974965) (lf 990883183660941332) (lf 974965) (lf 974965))) (node (node (lf 5435957263) (lf 138550545784956) (lf 5435957263) (lf 5435957263)) (node (lf 34638441930775) (lf 12483166266) (lf 34638441930775) (lf 34638441930775)) (node (lf 9076798002144061571222) (lf 140753059471464) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1007675) (lf 7231862349700968775702) (lf 1007675) (lf 1007675))) (node (node (lf 12684894349) (lf 837764099294576684) (lf 12684894349) (lf 12684894349)) (node (lf 140200551768223) (lf 9298194966416557129828) (lf 140200551768223) (lf 140200551768223)) (node (lf 811043) (lf 7674692288364302270476) (lf 811043) (lf 811043)) (node (lf 3162383) (lf 140752253059098) (lf 3162383) (lf 3162383))) (node (node (lf 88859811120682653817520134) (lf 125355869110316) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6107553867) (lf 17181728788) (lf 6107553867) (lf 6107553867)) (node (lf 892971) (lf 882802293517877262) (lf 892971) (lf 892971)) (node (lf 3293509) (lf 7674674287159932289060) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1138699) (lf 3441021) (lf 7674737348549831868472) (lf 1138699)) (node (lf 11142328850567594819598) (lf 16644472952) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 114912791199888) (lf 846777891659677752) (lf 114912791199888) (lf 114912791199888)) (node (lf 2056371) (lf 936849882931986452) (lf 2056371) (lf 2056371))) (node (node (lf 1543675923) (lf 1026922978548154426) (lf 1543675923) (lf 1543675923)) (node (lf 136351858458776) (lf 8486529206778466173004) (lf 136351858458776) (lf 136351858458776)) (node (lf 104576584825608357357961290) (lf 855760899175251980) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9445872513899808129212) (lf 936845489583292438) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 105014031999119) (lf 125354929586230) (lf 105014031999119) (lf 105014031999119)) (node (lf 13356277955) (lf 96766419296268) (lf 13356277955) (lf 13356277955)) (node (lf 128108474179749) (lf 1153049057351761932) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326231) (lf 1153012774809681952) (lf 3326231) (lf 3326231))) (node (node (lf 7046766629) (lf 1116991675312308270) (lf 7046766629) (lf 7046766629)) (node (lf 51132727140365) (lf 124805307432986) (lf 51132727140365) (lf 51132727140365)) (node (lf 1958059) (lf 7969885230639977381902) (lf 1958059) (lf 1958059)) (node (lf 3244369) (lf 140749300875302) (lf 3244369) (lf 3244369)))))))
set_option maxRecDepth 524288 in
private def p37553 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c542968b2aa45314bc2988b06a44f2ce458fcb0b0a662c7a8a8c14902491d5e8a88756a44b22343dac8710f69218e43888630ce1488e434880ca4431e2490fc8750ebd48760c9921b901a4866434878ca42f0d241a68a9ca42b20f43e2521390ee1d5a908c14d241f03d403e520d81ee01f2905c329149d48260238777022d24a627986d2924f24a4493807c961314bc2988b08a40f01a40d892058f2a1d2a3a7c74f021a21443b747ff901a21a43ff520380d21d3c428880f09d9480602280350102036c05b81b323ff1d8c3cbc8690f2d47f6076807ca1b7436c1b951fb829e01f2872c6e121c947e624a8385077147de07b8482a1c30cd487051f5858e0b141f151a58dc6193c8d251f38dc61aac3238724a3e31b9428c86f8a1cf1b8487350d581ea0662402c87110091fd624790d48bdb18dc23585ed0fea10e23fdc82b0ff547be07c807c8f8f1f4c3e351ed8f6e20f642d883ca2d71b7c1a9916a910f221c3df870b8db61c2c335830ca3d7440443c51e98dbe0d148b551e781f212128ccc6e706b6193c30583f107de466419151e58d3218ec38451e381d6034a8ccc2c52331478630086810a11477e1d2858ca3bb0e5c01951db8b56195a8ecc2110609475e1f0841ca3ab0f9424785170a114676373849b0642127416282c72339474e19b86e70a4e1cd437e478190ea1e028add15b00d1126e3738609046a08dc24d484d841e174a3fac84d10fa1fd23dec8270f7947462cd85d08e8f1d1c3d251cf8c6a1c22427c84f0bd947363568722a3371b6434d870c90f71b9c34282c5058e466c28547418e8221ea8e5c46b0cb1460e36e83dd0c3a460a8e4c2310c15471e373823106b6193c3958679064547160678460a3870e7420e481591122052387c6db0e1d470629386fca37f190438750f58dce43d28dec375237721ec43e87cca3731a7438651b7866a0ac28dac491092600ca8d9c6e706ba1caa15ac0c5055d0ac615a8079056146c605a8460a3271b9c8c941e383c60aa28d7c6430db61a741ab870aa35b0fb41f48032a3571ecc8d4c6db0d3218ec38545918ab616428d3c5630c920edc35785a6a34b0d6c39251a38412080c2c151a18ac6159c0f6484b8e8e212c2f6519f8bda09ec426887d0f5d20762f688791112212a3a1c743103946163739184a1ff187428786698a621b6c87f86eb10f21d1c40a88870cd143fe29883df0c821b6c32f86630e1243fc27f481790fa205a8cec3f123370fbc01943e387ce0f8c01950ffa1fe205a8ccc2c70065465e30a88870e8e214c32b51958aca159c0195193892a14fc28551918d3614cc384518f88ce11828c6c657231721ec43e8854a31343644295187891a13828c2c3370e01460e4458741102e221c3a388790a1e1bac33184fea30318d48bfc6db0e1545f62b086230b0545ee3738322a2f3069c0f9517784620a923d9d163110d1d163a287b2907721c441d5175843609ea17fc2ff0bd945ce139917181e20ada8b7c5ed1036216c427516d816209ca8b5c2bd06190c4611182bd06211c2636d8708880f13fc203881511121fba8b4c14f0609459e111827aa2cb20548b1c88910f11ec642d87b0a2c31ec442d888ea2bf07ac32581eea2bb01440f5864b2221456e428874e8b2b0dfc1dd428b80a2165414581eca2b30104049840b0165455e01f8203033e073a8aac051040a0a1c0f551538ed6454643b878a82bb1254282415b82ba00340ad514d857e0c6a7dcc6790d0a1372261c4c309961a1a7d9d14d1f660f147dc514f9f0208047c94fbfa29e3efc1e98fb8a29f0f541e88fbaa29b0f1c1e88fb0a297166c89451498ac616743055147833e07328a2c05307060f841dc51438ac215941cf5141840a080c1365139a2723eb41e58fbaa27f44fc1e283c31f5544fe7d883cb1f5144f689e8fb507863eb289ec3c9079e3ea289dc44f07060ee289cc3d3079e3eaa89bd137077e0ef4222837f083944de22783c0a26b053c89651338c920f843055125844e4492000c01100020e32898c03d04ce105c059512980a244a2897c1ff1ec944b6028820700f944ae1b0864f06c944a60f780310779449e2228482a24b192c151512380a601f2890c25d0571447e7c8871b1f2944762b186e30d561a1a88dc2d905f544660af82d8a22f1b242e9479590ee1e52885c051221544461019110a22b003c00081af0c3606ca889c14b03314446028819f03dd443e07880f31f15443607780f51a85442e0f7801b00f94426028820503e11f8e43a87e2a20f1764379910590f21d1c3df885f061a17a433845d98bb2177c338830d10c621c43e151038ca21192880c8890f7d43fe3a0888aa1fb0ec401950fb857e0b6287cc6e1067e439287bc18b051a06222c0c5610b0143d618f85f70e0143ce3bc88690ec519a636d864107be1c2433484fe8fa31d143e850f18de2177c186453b8dca125429d83eb0a0543be37284950a760fac28550ed839243ae2b0839d0b0d43a644587c190fa1f02873c5270df143962938700a1c71b6c40a88170e8e1d0443c888b0dd6175c38450e184560c7a86fc6db0c86086c38585ed11160bfe43e884c85fb0bfc03d82fca1bb190c1a783730e16436e3e590d99112221a86bc61f065a1bc224ec5090d0a0c8224dc5090936127401943c187060f0286ac5190a05434e03b807b0571) (ReplayFast.packedGroup 6 0x4a9632792a38d4a1c8a950c5170a0d4a7e32791cca53b193c394529b8c3a1baa8ccc62523311476314851d0df14a6634492978c3a143c91591650dd54a5607680d6a50719348e652678a5218a437f5241899213d291bc6290a521be2915c4890a1e483e1ee84fea3bf084c2e751b987be13fa8ccc39d0b0145b610985d2a26f1a94890c64d0e451fde3fb8805097d445e07580d6a20f086c424445d8bfa1172878c37f0779437611891988bdb0f642f644078dba101a86bc6d9220d222636c90f08bb7013494a45d98bb6176243ec6db21b921de34f91de90eb014c89b48718422445a24ec6e7093921be2ad928290d31b9493343238dce0c8a433c047245521962ad924090bf014491b485b8422483a42cc6d921ad214631c9174909f18b48b641e3845e078a188c3510621211636d91b8906f03c4890430f8dbe0c3a2b9c5590ae516362ad858c836300e40d841b3807206ca0d7c039035d0e4e01d8392871f00ec1c7438d80760e321c8c03b0721028601a80a0813b00d404e409f806a027a051c035014504660238118822f011c08b411b808e046a08ac047022902de02280b68177011405d40b9808a02e205fc045017d02f602280bc83bb01240ee41df8092077a0edc04903b5044601b8110872b00ec1ca41b5807206d20f0c04903c1043e01b810e821b00dc08643a980960ea21d5c04b07550e9e02583a6875f012c1d743ad80960eb2386c6db0e19163e2ad858e8f4f21f43d347f190fa1fc2417c87d105d1d4644487509057222441b473d90a21cf23eec8510fb91e6642887988eb721443ad480190a221123b2c8510ec91fa642888008fcf21443f447db90d21f6a3bcc8690ef11db6434876c8fa721a43f347ab8fa61eaa403c82b100d212642d884e908f216c42c437d90e20df2418c87110dd20a643888308f931f2441448218f9220823f0c7c90fc1209e3e4884890271f2440948038f92200a3f6c7c90fd9208e41388468f43209c3d0479b904e1e6a39dc8770e751f6643b87d88f0721dc3c1473990ea1ce23eac87510451e7643a879c8ce3219c338475390ca19c23a8c85f0ce10df63ea837c80d31d4c034474b8ea201a23a4c74b00d11cfe3a48068802b1cfc00a473d8e7a005239dc73b002946fe36d91be861b1b7c18646eb8db21baa379c6d90de51bc636c86f089ff1b7427f45758ab215d22bbc5590aed15e62ac8578a4fb014c93e527f80a649fa93cc04d24f145460279150a3c701348f151f980a647e2870c6e721c1473637191cca2f301448bc428b840a0a2a8aec20322b9457e028915ea3831b848e051a38ac2468a2cac0530b294646320919082bb1b940ae514d8dce453289dc0532275451e1019146a29708248a5513181e644c2887c0ef221d07ae02881ea83db01440f641ef80a207ba0f9c05103e50ef602983bc8777014c1dd43b980a60ee21dfc053077d0f0602983c08e4f1b8c39347258dc61c92394c6e30e511c8e37187228e571b8c39541f180a207c20e6c03f0399141e37285068a0b1b94282450b8dca142a281c6e50a05142637285088feb1b943fa46fd8dc21bf20d5c56703550e1e2b2838681ab013406a45a78ac6169a093c04f024d04a60278128825b013c096412b809e04aa06bc04d01ad034602680d081a7013406940b3807a02ca092c04f0249160e2b085828b0b15842c245a58ac616922d1c5630b4516862b185a0839700fc0e541d3807e074a0e7c03f039d074601f81d0873f01041cf431b8dce0c6a18ec6e706390c7e373831e86431b9c19045878ac2161a380c6e10e011bfe37086fe8df71b8437d46f98dc21be2940c04d25012b6636c8ad8967b1b6459e51d58dca4752931c03f24c5478637291e0a34301448d051438082450a39cc73900294a5606880952527025c3055291a0de419c359902ca51f0ef42b283850d0d4a36343810b25114a2e3018237046a1a1c24bc497093200ca944c6030c0202648ca52879fee40741708ef6a50b00bc01383f2a50718ec2c7528181da110c93c527f888249f61c183baa4f719d43675279812e034a93bc04d00a20a8a56cc6dd0dbe2b6259ec6dd0db62cf293ac6a909de1b4a939c48d095549c61f680cb013149be33c926d8d9e1b440a782faa4d7128c343526987c21182933c48f0d0d49967208d85086238fa931c06f0046073a443c55b0c7e1a840ec858e8f7f1b6444347478e8e1efa930c68d0c2e1bb636c86eca4bf1a948d24fc99fba3b741708fc88f53216c3d4525d807e43ea92dc78102ad496611191e88ddf1b643775163849a182a443c6ed22c6221a3fcc85b0ff1495e1a78349116d49562978708a3571b648d586ec898b1314343525385921a1a928c03f057e0cc416c524f843e0c9c8f4524d8f621f123d6c8890f59492e0fb8c62a45b48b40344323850a0a341915249a2021f2a923c48f0a3612b2922c5250849490e27784dc9067216c419475f808a21d43af80b8a48318ec2c6474d90d21d3403447919006064c3e48790a40b01a490281aea47f20c4438887e997b0dbc65e523d8ebe21d491dc78903252036434880d09d948e60a3807ca46f0a1c0f6523590121dd643a8774a41f052c907486190fa2184338474f8e9e01a290cc19324321de2919c80b0ed721dc3b552318a1e2bf2917c3cd09d948b6909874aa45703fc08b5229a452)) (q (ReplayFast.packedGroup 6 0x67c0f55477842a0c0a97cc685288e4be419050ed8c5a43b2a3ac57f095551ce4178854a8e314941ce946f895e51b6256946b891a13d2a34c5b50ae5519e417886ca5cf4b9c4395465829a518e07b8198a8c30b0c16a545f891e146c254545d8b5615caa2dc6770da951668c48708a64f189c99353378dce4cdaa2bc17522a1515623e848501da1192a29c10702124dd63608686823f00b4013811f26e94d661de83b9228a4d62a28c1470d8a513e094944d8212041c343533d87c2194499e544b874e51263f68766a65717bc2fe8420884f173c99585d4883f109c2fa841e8f2303943c88474a88f0b1411a8320a88b0f0c1bd810d280e0e32a21c58b03b951063138582a87f0394a1ec78d032550ee0708035027204443b7875b22b6001404f5439828e081c18047a38b1607741d687ed0f4550de3ba8114a86b00d4071873ea867110c305857b081e0e7aa18c59308ae0eeaa17c597099e0ef2a16c0e1006a011c07f874ea85717dc3048422a853052c074938ea84f1fb43bf446386f60e3222ec45d08c55096323872a8b63012401c819d0b6207743ce87930e7e16dc0d853dfa7be1e4a3aec38d0fc21d72a11c5d3284301ec27a541f80ee13d2a0ec4150909506e9fc8484a69b01ec9a65419a80e0432a0bc2b70422084c36b541584220adaa09c48f2823146c282540f8eb2027a934c64d24d1503633b84a8a817193c1af8728a81317bc2fe8422a67b18b499e54078fc21dca903c13d277916c601c85b10b56481aa02c07909051d7e044875ea31b18448c6540387921d32a00c0f909054ffe42387cea7fb17d4304826ca7f718ac38053f98812105c30553f783fa00e4023813522b54fd610a86cd0ba94fce09e80ff096e04629f8c05d00be1acc17a53ef833a017402f87a10f7a1e6c0ef82f50b5a06ca9f6c4f50d4e1a1a9f5c4a10d0d4fa609880ff021a4f6405c53e7889203529f2c41127c703cc24253e185860c029efc79d03b94f76073938aa7b703cc24153d98eda1d8a9ebc44909054f5607f810ca7a7068c0e753d18afe1752006c10d001a02729e7d3b5035d4f362688128a79701e42e753c98b2e17429e3c6cd06014f169a7810ca78706840e653c188924efe0768480a77b040408653bb8eca20929dcc44509ae0ee29dbc76b02194ed63cd8770a7670b840ce81dea75302049d453b1a4261d829adc10d26b6045a9d7c2c300654eb604080baa75302e49d48760a757040c0ac81170ef21e129d4d213013d4e9e04780e701a51c2e86c91010e154e963e687cb0f82436438553a38dbe199c42487c5111e1c2a333c6670cda4e868bf90e9a1d20c329cfc3eb0a86142a87ec49726ea137409190fca73b082c0e7518da31a1baa9cdd1ad26b14e6616a82d9041a07329cbc17d272b03d4889539382664dfc08187630ef2045a9c8c19d0366077c2b485890ba14e3e020807ca71b0c9c4df538b811e02ca981c52f26054e268da84aaa70f14bc59750d78d460af486b5385a47e15ca335c66b06194e0e0818114a70303747c5537f811202e29bec0e501be36e2728c037007600e4728537b8f361d2a2e1c74b1046170a9bccb590b5a2d1a9bbc14706054dd624b84dea6e7042c0195371844609f29b7c83111194db60ce81aea6d709640e65369851a03ac15749b7865a0ca44db53678a4a12a29b2c61f0de14d8e37382bf0642180c343536184560c7a9afc14502554d76086935b8ed61dda9acc6490c154ce61189338a6af07fc8ad535586b608c48d2867922f54d4e18e831f0cf217fc3925351813a4d3e3ad876ea69b01dc15b534ba2b6203c27553498c3a1bc29a3c23122f54d162ff917aa6870d8439253418c921abc1db85a0a67f089c152533d844e182a4e9c61d13a54cee0e482d8a6730cc48a6532586624c9299bc2bf251645321c7c569071d4cd632385a6a6670bc435c53318ac24ae22f3c5e709fd4cbe30e8af6a65b1a94393532b8d4e169a994c1c905b54c9e0e4858293a7187c4e951ed8d42076444391ed05c94c9615f831ca20f19148835323846e0c7a990c5a90b451d463a88878a63f1d343b1531d829204aa98dc20703e14c660a58302a62f0e5c253531580ee1212989c2bf05a94ad619a92b4a3371ecc8cd531184ca182a987c1c9261b189c2c3530b8c560cfc3805309864e087c1875307829a13d21f2c3e50a3e1422982c2bf0d0d4c0e348868921c54c0630b868d0dd54bfe2948700a1eb0cdc87a52fd8456453297dc23525f308dc8da52f7829601f2950c3e525414bd62e29198a5e71fd42fa91f0a5e31aac3238722a5df18b40588422a5db187c19686eca1c7438c27f85dd0bc61bac3d98708a5d70a5430552e9a1b213fc2f18708a5cf20cc2b952e58b521b3a971c7b30dd94b8632585a0a5bf068c0e552dd8c5e182a96dc37f07714b661ce84aca3bb0b048ee84aca5af191c35585a70b424b5610485d4a5a7123425352d18fca1f641c752cf891a1a1a966c20903d54b2e3ed8394a593205c27f52c7871a1f8403452c58c461be2961c68b0ae54b06415886aa57f188c2c052bd8e8221b295dc14702494ae610a85cea56f1a2c2d686b6a56b08ac19052b386620c82958d0d3255f084417d4819854a0a9c11781ee900b143427f44bf897e201440c52ad8fb20e32955c73b0ec14aa608c92a78eea1cfa8e1c6252385) (q (ReplayFast.packedGroup 6 0xe34008809ea807012ca0155858032008403e558383460b22ac0c017003e01f2abfc2cd0d0d55f61e2842f08e90036909800caaf701dca35557980ee01e416582faaaef03dc23f486187020e7a2c8c86110721642abac44509920ee2ab9c6a90d4e0ef2ab8c04b06f64b1aab7d0d3044e4d32ab6c2cd039d55ae10a85d0aad32bcc597850f1689559e1bf90f10772559632485a2aac704e49de40938122024c30555618afe0e7aaafc4330171557613c80b6a98b080ca62555b886202e23a7c0370e9d556601b813d07a21d3aaabc37b0b160ea2aaac25f0561028604083fd0141554e24684e2aaa300f4077807ca717105c9c5554f88861134305554d87860dec1d3838d2a971f643f255498c9a1caaa85c45d07c2116ca0486512a15551e1af81eaaa8b1a2437653fb8692087c38552838a8e4a0a22bc33b27f5114622884570c15550e14282910c1555060809444849312dc08b42418482177c124521b8326486c273553f80920f242c5874b0f42077aa9ec039026e011c1ea9356aa7704cc0819219022954e609e9537821a54d691984e6aa67114c93c553188aa0ee2a97c1f7033a06caa96c48d09de12aaa95c1312a5303fc9ad40038fce456c00183a6a997532c0c9552788aa4b6a1c7c4810b9e0fd41c7552580760f348ad5523811202daa90d51d06de3252a8fcc6b06e2319aa8ec37106da320a9c9c4b701ba4e4aa8bc6032a2d546e026806b05520adaa8cc0dd176d545e139950304e143e631590f881470ff407180a2aa2b162c52f551382760432a88c13129f703fc08a4b058b562c12a7cd4f9198e0f2c66b524ba9f6492c626550f8ede0432a86c0e72a17023c0685509807e00f4139550781c25416041809caa0715842b3939caa03148c1cf54ff82f60aa2a7ec2d905f953ee0ff81fb187153e61e983cf198148160ce9204a9ef10a492454f1a9e21d22a7ac0e101ca2e3aa79c74d0e921d64006c76b001953c63b58110a9df00dc01d8bd4a9db03aca75c28d056d53a604780d498a331e40fd8c50963310bc2c58b18a9cb038404194e4860b01e403b8304a46b045c91a84e6a9cf036c8ad54e5813a1d5e3ab8192a9c70bc451e52258ac2159c91254e1a9be2cfc2da8b48a9bf16b42d78b40a9bb15bc61354db8266045aa6cc6750d02158c2b284e109be11141dd54d58ac6159c0f754d38ac2159c10781cea99b112c9d354c7a46e450aa28c5610ac6477c63d54398ac6159426483bc987b10341cf493d8ac2158c03785ce926f30f42b78c84926715842b18933126e16ac49e53cd81e6507294fc14f00fa0844106826ea49303cc23f5225841a073a58fc70324522c7a704c07b0b9d375e1a2924f24920dd24aec6350d2245fa479c52f159d136e02384db1b5123763f3880e89b72f0c5e0804b009238046eb88f30b36167c26d86cf0da21344a2844db89b601246eb94391be6012c70088f30b36383c4ae88dd1c1144a60d382c892bb01246eb8bc11786012c70088f30b3e51344824959a2ae53144a1c6270b0123ce0248dd7009638045e18bc111e607bc01681a709aa44a409448dd8d662372482c149279923ce0258e0100f623cc70484d1077a00bc09448f38092375c1038df30412383c26d84e50d661b5c46e44db8092375c0258e0102262f0c5e094d3299a135c26884d51c120aec0d382bf09b607bc0f98209040e4a7c7078df30d6623cc482895d12b21a741a982e9244a46a226dc04b1c0253340248dd709a23824a69859b1c1e136c1038df30d66250a26dc04b1c0201246eb859b1c1e533426b92f129aa2f045e184d509a23824a6994c70606370c6f984db0d6637e4479834d12b953565e08bc300963804a6684d509a20514a638dc2a99b01246eb804b1c025354a668147029244a46f98e090b361acc70754d5800e015ca6694d51b32535e9db880aa99b01246eb804b1c022f0c5e094cca9ab015c02c814909da3822a69c0491bae012c700800700ae2f0c5e086b11b3204343b9881329a6452ca66814702921b5aa69c04b1c02015c02c84b109a213ac70454d1891a124c09451d184124742a67c7dd101d5336094802f289a167c1de44db828a05d40958125020e135626a84db0d0d531e0248dd7299a012c70081a703de531ca6793771be5533e1b78ded22aa37e2a66c2051bd9532e9db878aa25301ec89454c9840e07baa63c59b0b3e1b3aa62c19f0395530e10282130b4953060e79157041e168aa5fc2c5046a0c6aa5ec5a7259a1682a5dc587041e1602a5cc6250732161aa5bc62d04e551a63459468a96b03bc21154b3809e01340c7487b8d0a21eaa58c69d22fd52be2b186af259d52b62558419095152ae971870890ef156c43b54a98dd645948dc54a78c9a15348d954a5a5da462ca4452bd8dd64af435a549d876e4d04a4e84e30b4e454410494a3805a07aa2d8c1ff0b61528629e872aa93f051c095487b8a160fc443d549d876e1abc26e52558d3649528c9d1930c1245eaa4dc5b50d6944ce2b19132a75f08a411693aea9331f1c449917ea92f0d348bf54958b5618cca445467a8ce1ad2a49c6b525821632a48c2c305b1523e8bf85e5061952364188856a9171abc2d054898c2a195a1fcc3f9048d521e42587a4a90b083c0e9548389220e7aa40c63506924e8aa3fc2f1068a493ca3ed24906e551ee2d48656a8f3) (ReplayFast.packedGroup 6 0x3f43a78019005e31ac63680d92246052c7c180e101ca03746a290351bb6094c224943127f212029eac4990ad239946368c6b071e40cc9e490310262011c01b8599004e006416181c927aa0b543b787dd22b60e5406c83f5224602cc0a58d4501c23e0a24cc38f206639940988047006e166401681cf05864f543b7915b05aa006406c9123005a073c0178c6b18da052c17c8f830ba2039406e8597206a376cabf844909320ee29c4c027004200640169388a793009c0108019005a15fc8da81cf05860b5434386c327910e3e732838f206e04c49ea93e181fa1da43ba8248871f4fcc1c78e65005a4f8481895892baa52bc0e755898226008400c802d01b201f40a7814d203a4a1c7c182df03d60374ac455d58ad20dec0988047006e1664ae9c0690fc20e429f9c3c7078640dc9f09030871f39940988047006e16649f9903727c240c41bd838f097a40ecae980690fc257542b48390abab00b4aea81ceaba7008400c80d900fa05347c180e101ca03746a290351bb6112c92483f52a823d021c7c37b008e166407e802100320464ae987770ef616243ec87e722b60e9c06c842900fa05347c180e5071e40d2aeace6527e652bc81b55d38232509ea1383aaa95f0b0c0138021003200b46358c6d236a4dd416a95c9295e17429f0c02d0afe073c16193e105a94fce09880fd26ba4fcaae7c76b2b8b04c49ea55c3a1e604529e3c14d2aa116662cc9461004200640168027236a39942cc901d040240f40fe8fcf03f23fdc0fa81cf0afe12ac0f78599203a07f47e78201207a15fc818856903f23fdc03385890b361714819837b07223d043eb87e10fc61dcc1d5956309624c1c7c1459f805a089c0f545999cca07d42cc859f05f6052c7c195c3206d167e0fa8599029e5714180459983ea00b49e3903d03f63fdc0f781ff1f9e008400c8027236a018c07e8c6b18da0b0cabf94af1cca167c08690330ee6204c2cc9475ab2e40da2ccc5991dee019c03195d0a78f008400c802d004e46d40fa802f18d631b473295cf206657347fb81f71f9e4f1cabf85970d8650bca3a85d0a78f4f1ca3a81cea9af535c27555cf8b323bdc033806303ea03f408687731026573c81893e1206e574625b84e6a7c331b40a786cd2b924f1c9f082d9295e15fc2e855cf81fa018c086876f0fba166477b806703ea31b41bd95cf072240dc2b4814f0d9a57242e893e1295d573e25b806700c654d6a9a93d4a78f053c9e3554b8756552c1c855cd8b3607baae5c14f060557260a784f4ab8f072c4a181ceab8b1b2c81f459983ea166480e81472b8a0bea2ccc1f5005a31ac63681f904023fdc81e859903dd57160a395c5021207d46358c6d2b923fdc0fb95c71f9d5726ae4903d2b8a31ac63685998b325132ac4d5891bb55726ae2810903ea31ac63681ff04023f3c80e81472b8f55fc3538302ab8b07d401695c7207a07ecae255c798d631b4a26810703ea0b540a386c3060557160f78ff6ab8704f407e805f2995570607f813109624d6aadfc17b033156f607f81312b6f1db408653bb81be10cc27c80b9277614daad1c0e307fa027aaa6d54d0962565c81b84b709663bdc81d814502ee04aaaa6d5a3206e56dcacb954d1ded568e1e295a31cca3d04a9a93bcab4704dcad18ef6ab770ffc04f55b98106027aad1d5a3206e04f473255a3ab2e5536266903b085e553481c95a31cc95536252816120623514ad7954cab47565c269814518d631b4a2681252b463d02adbce65026254a473255938272564aadac6ad0a8e5522ad9c3c5074d48660999219022d56c628d95ad891e1422acfc14d01d20662acbd5971e82567c77b810324de56b406c80f701d203bc81a8ddb1a8a0224ad7809f27521d5421484330f0240ec0ac84f70aa156be1ff83fd2072129481855adab2e49bcad5c14d0331569e3de877cab2f567c77b8f4124de565c81d817b02fa376c04495ab0206569c0ab87850eda043c73255ab9e82567c77b81031cca56a609894fba6ba53eaad3c345205d565e9378f412b3e3bdc08195a702c239946a28131010604343b487750f0253ec433815902ae14b41a2902f02f2565c6ed55a7a4de065c7a0959f1dee040c0a6903909f205bc01e8e65026204343b487750f0253ec0ac80891bb605e481782df05c640748968ff6ab4b40d42248ddaab3f3d04937814d1cca567c6a280ef02c240e40cc95a3820205dc0b9903b1bb613e404481590f0a56863b6810eab3f49bc04d816f094a1494818959f032e05dc0b9903b1bb656842429034ab43036c1fe84332751567e0a6812aab37020406d80b8ab2f036c9f45589853240baa0ed44d024d49be7c1958902d612947329031283a49bc81a83cb1f06565ca6580fd01fe04a477b55978292053c77b901d008e03fc3a7810d0ed21dd417694faa4df3e0c0b5941d1cca1294818849f0a4a5624acd95971dee011c07f810d0ed21dd4a7d926f2b3b4c5427a526f821a1dac01b8c6b18da567436686cb207a0f3c3a781f503fe3f3c36286872afe49baaced01d207e0bb43638749079e40f2acdcf8302d6507473295892b3303f4a65541d81b203840728d45283a40d2acbc14902515656363903eab2703fca655587a4261f64ac35591891e1412ac7c64d0e51563625e952aab171db4088558982723992a7bc0dd0ec653dc9bf55878802)))) (q (q (ReplayFast.packedGroup 6 0x4740a2935d014240f41be903707aa047c732859901fa008400c874f008a376c074807c823b39947c1811d27e640d208ec1671cca47449ae80a1207a0df481b83d5023e166407e802700420064079874f009601148198ddb089201f408e80d2a7c3039406e80e1206a376c9c88d44a7ab3e0c0bb8198a7230604a66535d823e399407e810d01b24744050903d06fa40dc1ea811f004200643b9881300fa051c80e931f8d6613b2937c44907714746050903d06fa40dc1ea811f1cca166407e802f1dee011c3a791d1096212d425b903b091640ca917c45502f64e9a8e8c10d0ee6204c1ea84e689d31fb4034448b87721114a98903501be376a1bec0a1207a13a481a83d306fa3e0c072848b2066047c73280370b3200bc91783b9085249bc77b81491e8256148e88ddb008a4c7c9bf526f81ca166407e80470e9d48be07284d10fe63bda8e8c0e702cd1fce023875da2b6167e3c7819289d3122c819837d0142009c0108019005e55d427480ed089201f41dc83bb01a603540a484cf0c96168c14c818a89d30df408f80a1207a376c7a08f8301ba011473280370b32059c0b58415094a53dc81883cf0e990e3e0848107071d122e08f80a1207a39942cc80fd00960f242458ef70292575a245ce65023e03f4245958929f5135681f84998d7a5132245c04b0b32028481e83c9023e399401b915b0ede118e07e810c87b7020cad1437d86fa3bdc02380a1207a0c0481a83d3029a047caec8e6486fb05340178c6b18da0424083837d071e40ca1bec0a1207a0c0481a83d3029a047c732859901fa008400c804b2ba909d604180e3245a568a08fce65025e04c409e813b1dee40dc80e8c6b18da513436284d309e902f61fe875d2b4502867328021023e028409c813d1f064f1c81b40a1823e52bc0508fcf1cca00dc2cc80fd0042006413a837d206e02f403e84f501b2039c07984b11bb640d49ae88671dee13447a0903301120f1498f955a817b00849e38f83295e00dc2cc80fd005a05240a78ef7203a04343b4876f243e1dd43ce879927aa0dbc819902f07b6118cac481eb22b609dc14c8ddb017a0e8c433446381fa04343b48775023212c493743db9fee4a1c9c8437d84ea047ca578e650b3203f400c810d0ed21dbc3ce87dd09160f6c1fa837d20620f34a928463072a0e3481985690026448c8e885d11fee16240ee81df04ee12647c180dd01ca376c81a844929d112660a2814b250d0f6e73294af023e122c07e810d0ede1e642728599093240d4aac80e51f06047c0138161016602841ed84ae8933047c73294af091612121edc02f073e15a42bd83da8917166407e80d901e6556481a43db9f9e166411d826d0362167c0ce8ff686fb03f40868773102652bc2cc8021082240d4aac83d101be03640728ddb09ce4e3c7c184b1028a3bdc25a84b72076549c819427584ea565481b427581fa3994086877310261ac408f802f04ea40c427684e9078e0f442589033206a0ef420885c5073d09d673280fd021a1dcc40986b1245d08fe26884f4823f39946358c6d023e04c409e813b28a63bda08fcd451cca03f40108019005e043411f80d901c2038c06d8f83206a376c180807d206e05141be9033089209d408f437da7c23bda08fc0270042006401784490772034c0bd811e847f351407e8e65021a1dbc3ad87690eea52bc0508fcf006e16640138021003200b40178c6918d631b43a784992b321394aac83cd078e40d481991b50952143426a944d1dee3d04ae680831fee02740ce823f0e7a0f6c20187f306fa122c08b44d598d631b433c8597077a0eec26a842908923bdc6ed808127d156667328d45093252bc07e85990e9e04343b48775206e566481895af094a40d41808170ab3303f40178c6b18da0f0c1e59033206a50bc180944d1f063bdc9ea94db0d9a12c4ae4438b87ea15a41c5839f2061126607e810d0ede1d6c04f80831e8112062b485d484eb165c1dd426b84d617dc13a40a19cca028477b9599295e12647c18145090257662cc80fd2baf008400c95d58e9e036403e559998d631b409e813b28a740dc80e9453289a134cae454af805a566224cce6501423bdc09c81910902166407e8027004200640168c6b18da1264a57903500fa0474acc874f01c203746a28ddb22620344069928102d61944305841504a602caaccc04b009240ccae68ff6a95f39949f9c0e5279304e4acc44999cca04e407e80d9299512060508ef7020e04240178c6b18da4fcc81993c920620f3481b8149071f13449f683bc814339946358c6d071e40cc9e4903101420f3481b80fd079640d41808f8300c204c4a654301829a03dcac240a198da31ac1c79033279240c47328131008e00dc2cc8021005a00bc240942f093201dc06c873f0e9a1dd43ac830127aa3e0caa880f701d2351481a8ddb014208eca3081ca8603009c0108019005a31ac63686cd2b92125cabf8300893304c402380370b32006489194af0ef612648ad54af829a3e0c0a793d581fa044ca6d81150962452c9434499829a3e0c07280dd206a4f5c6ed448198da31ac1c790332792399409880470226166407e8027003200b424c857d27aa072c24094af224605443a795d502c212baaeacd4504e2038c06d8227206a4f9c6ed54af8262011c2cc80fd286303643a74481805a072c09880470b32) (q (ReplayFast.packedGroup 6 0x37c9c049d38c22274a437c69910dd219e098886690cb1a64432485f840a217a188c6df062120de1088836abb3039caec5479840651e226dc04509b553a607394e8a84b1aaca1255ed8c524bfa8aec19f22b9451e01f9146a933194406782a8a2d70d4ca4c916aabd7087c1a9830cabd31aaca5e53e185864f828fad1f50641579e97194b0abcb0bc435b46ff867e1bfaaf1c197032a01f2a5cc1c9109e52e41168229292200ca9d0c5d70bbe4e828fdc21123f557861cf802b0165577e10582590571577610581caa99f084c2ea44eb826e0dec25b8391299e13aaaedd447064208c40f555d9811e4e9c32880d091bb12ccaec88dd09cd5766259842f074d570e0168128ab6716040e655a983f615bc0ce81b0ab4b10c406f87590eaa1f4c90f83a70177004405d55998bea1182acbc65108bd55362bf81cea63f08040a1874c8fb7050c98f400b80761f6c3a6800b071954de2ff860908c953ee96b85cca9570a5c305547f804a0e7aa2ec14d01ee4e3aa25c6c70ba950ce3b693bca76f03cc9db542f842647ba9f8c0f709094f861608032a7ab00c40e653bf88964efa906c14524194c163739304a79f193c1af8724a3a30c9ca3f513185820b0c8d65037a5da40ce8c58658a03b19dc36942a7a6fe040cae1429f854e17fc14f4fcf8c7209f26a2c9890a962c1a636c6230e0120062fb87008f4747cc2e745998c1e51722cbc689295513562f7872a89171514393438b82b21e043b4423f81fe56a208fc4d7024d02866358c6d014201ec2458ef7071612c408f903709aa13d208fc11f078e08fc819411f8716047c2458ef71cca028403d80790b3203f42cb9033009612cc81d874f27c24f522cbc5970142047c732859901fa04343a787730092204c7fb84ed040e082480e86b32079165e050838b0962122c77b807b0b2e40d407280df1f06376c0b9812a8b2f00bc050838b09620ee43d18d4509163bdc1de85890c92047c73281070b3203f4013802d18d631b422084491bb6165c81e8fcf041a44c480e810d0c161acc3b7825305aa20040e885690b813f3e1c5802f09163bdc2cb903d01ba3e0c7a08089014212c41dc8429023e399403d80fd1f9e081c80e812b02ea043481787690ee2487c3de80bf06964fc27e7c0a1005e0e2c258848b1dee041c10b95992b5d165e017848b1dee0e2c25883bd18d631b42cb944c8f47038c06d95a4871f484cadc438b871640dc3d19033047e047c73280fd2a6d0e2e3d1903309163bdc050807b005e31ac636838e847f122c77b8107014201ec0178c6b18da08fc81e83d5079e40dc81884d109ea55cc9f5423f805e122c77b8109020e474481a8061023e39947a080a100f2166407e80270412083c7fb8fcf047e40dc086876f0eb61e649b6952f04760e2cadc83cd1a8a40c49dbc411016508fe2458ef7020e0424050807b18d631b49ba823e8f47122c77b81070212028403d8c6b18da1e8c1e383c9206e40f49ba84f509a651323d1c48b1dee399405087a31fee080c7e78209207a012c08f80371e82041c03d859918d631b49de87690ede1dcc3f1879922b6204c9db903b28660eb41d3801306f606cc81885ad279e376ca1784eb025640dc26993eaa867028403c8027085210dc6ed942f01a54ede732811f1e824ef42458ef71cca00dc2cc804b023e1dbc8ad93e11f0605dcaec47a3a76e376c025942f014201e401380d30f46112c81a8429023e122c77b8e650b3203f4086876f00064f84aa68f828f47047c7328f41277a0284a25820f1f9e06743d1901d276e376c03c8027285e034c068865104ee10a41d08599005e31ac63687690ede1f8c3ce8799074e076ca97837b05ba15a4818902f073e0a5c1f0943308b5512e9db8ddb014201e4013942f01a610a481e858b29f60eb23d1d3b71bb6009c0508079285e034413b80d30852166410682151f9e40f40ce87a2a85f122c77b812302e63e0c08f8e651e82565c81b84e72466558a9dbc48b1dee3d0404493b7285e03747c1817702ea40ec817843704f256cc05f8013289550be2458ef71e820224025811f1cca00dc2cc874d0ec64dfcaae8437205e060c81d53b7a76e10a47a0804b023e399401b80a10b3257647c180dd0e9a01a43ac87630fc250baaecc0a12baf01ecaeac07903314ede08f8e6501fa56cc00993b7074d56ce025811f1cca00dc7a080a10b3253ec1d683a70b160dec81e9031041e3f3c9e795a7a2b61dbc9de53cf823e399405080790b3203f401380df01b640d46a284110166043411d93cea9f7047c73280fd276f4edc3f2448ba9f6122aa3ac2f526b7569c08a448ba6b612c42459474ab5f0ee4ab283bc8917122c7a05599aae653f2ac4c3ff2a630204ac4448ba6b612d481d84b7206600bc05084b10772111481a83d12a62376c214848b008e044c2cc80fd26fe1d8c3bc874d022a00e47e7820d04064a1aacac5cd21d71894875558981b6027aabac42909054d6e9ad94fb826239929add35b1cc953de129860aa9bf10bcad954cd89f214d29adc0fd26b552be0ce81daa8a700ec1e5915aa85f022403c93e9206a11fc1fa809f1a8a1044818837b07860e329f9c0dd24311d5e3ab809ea7d30224aad51d187a60f1481e91d120654d7601a80e502661fca8e8cc6b18da0f4481b942f0d0d0df61ff93a8823b537c5a440a1a3a2) (ReplayFast.packedGroup 6 0x4f7c0d956fb864a0d4c17896070f960dca0d8c7a10f36077495b81b0adf30edc27156b3857a0d4cb5956f78d5e192c2d156f58496096c30556f38e8e091ab78c0a907ce108aa45c64b29155a9e2d7899cac6315041f596312d4d579e31a95e6addf184437556ed89065022122c61307ee0912b75c6350c822c3ab74c21f22d55b9e104829ea42b01e406188188bcf21fc43c8863102a179a188c5af0622485444356e5828e04a2a33c5b528ce51a2b1ec337063d464e1ec963c90f708240f8453f8a7e21ec8c956e38b5e1632b70c691239d5b7e31a9254adbb158c2e68cdeadb70cf438056d9819e19448e28609054959ae1ef966aadaf1c9439396d58c9a1542a47d0d92202523a59fc5b5167d5b4e07480d2ada315848a382d2ad9f2bec589846b16a55b26b648a56ad47068c3434495892a5a8ab66c3711f5d5b2e56d83291689115e2908456892b17f424a56c994fa11ac52d56c78d5a1a1ab62d3fb0f495b0e1f585430a0d057629f815cad7b1884b5e56c1859e1a1a29ec7370e4d125624a853d0a155afe01f82d8ad7b19041ec93a2a9430d1455b51bb8c9e5282882d1bb2209528635694a0ad770edc357864929795ae61a79378a33f156c31f81d9233d5ade39a86fcacd359a416956adad5a2932b5ad6ad20e9199e36d8666ad674e84afc56b18c2a19629bcc64322fd19c69bc8b4e8ccf199c33888630f8e2234a4746678bd2199a517ca2f15ca5abe1a78a0cad5b0ca454056ab95020cb44de4a2f86920d1c51756a9840a0abab2bc55b07be595a8e4c6e30c9e4722b53c54122415a962a58726ad4714f48e656338a8a0d74b1956a18e3645eab4fc6ad0a9646ca6a2cd451312151c4c84d458a9a3512882c32d22095a760c3871b03115a6e1af96998a9a5522b4bd64908495a5632385a0a4131cec0989208ad031ab43279680ad27188c2c356918a961caab47c35f2d1b1534a1256818a965a02b45c6390cb15a26020803f0b0d4c961ae9324ad0f06440b3568586ba4382b41c64f2d030d7c39553338d2e4ccab3fc0ad02e144161a583728bb30ca436c8345057a1a8c2ec91050dd959f68809676acf718043435679a7c21a1ab3bc5e90cda0c32959c2bf256559d61e9874cace716a41c48580ace30d6418f427f8092011413f566f81620ac2b36c6790da947ae8f592ecacd719144245669835a090ab33c05100a6169ab32c60904dd58e63199638acc743c422d565fa5da46ecb2f4757810603843ab56618202532a8a9d1530325597e1968372acbb18dc32b5253805e00c4929430f868e088c187565b87e6182ab2cc4950d0d595e31e884a873300c41cc960ca5ff18a497f565581e25862b29d3dd02d158a68699628aca31ec4423827b0cae0754990547d844651f418641bd858206f2b27c6470d56168ab26c74d287d592ea3e91e8837b08a40de56498bea18241395647845e07a40d55645807e00f4135564388c20f5c42443f787ee1962581c6130c1e2c0a4c2c3e10845258e4c2832712c54ce61ac9338ac8301ec03b82aeac7f03c4059563d8c42212297ec38107e50cbe19792fca39718dc8e5458f85e207642c7563b80f201dc18156398b5e195ab1bcf3f205213e4813563586b608c418f4b698b6a2da2b19d17b0bfe182439596318cee142ab17c40b0836182ab16c35b268d58ae30785b528d251cc32b562984220c0ab13c389083920064008320ac4b18e432b56238d4e168ab10c069100611d21dac053076a00cab0fc5fd0a1558768a382a10552082cb07561b8b562daa415c82b10a5586610982b8ac2f03e415c51a3a34607bab0acfb922a2138a960d4bb0ba616022c7c6930c6616bc2c792c10d6d584e30a8246ac230dbc71b560f81d60ae2b06c5872976072a8e2c651238952c61a694b0ac1708c41ac917aa5934954244852f2592222ab04d4891096214a3dbc223057a0764172827b0f621eda062c0c508b952363469609291a5812b04c5b52bed581e34e90d9220245fc2f291e8ac0b16d4af255f78c7257dab01c62d0849579634b95e4837b06f40d5560186c657fe15f92b4abfb08ac13655fb8652088c93091eb23d157e619486ed10f244041a4869d23d2179497154b78c7e16acafb539d8c5a52dc9ce8270a90f086ca438246a5c74b8c8bf45918ab61642a0dc0f328354fb62b193eca737158c9cd50fd8a9243f2af3c6112bcd486e0a0921aa9af04f4a6b5571878655c2a3ac13528e954fe0fd953eaa3701bca8d40038096000aa65c13929954a2e373928aa51f014c94745ed8c2617b2203c3dd080d45ae34e916aa9730ce4a5c44eb878e13aa98fc3d5263d40de3089036abef184432b53fb864e4fea9f9c10327e548660819218a77702249dd45978d22165a1bec0df06f9561e0709586abeb04cc0c948f391e62b52a16c1332859199e2f08666abd70af4af555e98c8e57a2a58c63529611f6e1ea87daabe704ec088520d809e4832af8c13b27794fa606f93e8aab7037caad555f81be557aaabc3cf2aad092609b8248aa430baca9053a981b64ea2a14c2152851510e0fd9442abdf07f40d752b78d264adaaefc0f12bbd5536107954ca5ff0cf497f538b81ce4e2aab6c20d2ad94f4610793d0ab9b0824ae6536d83ee4db2a34c60f28d1545e2f8951690ef18f443b5457820e515a9d6c0db27594dae105936aa703))) (q (ReplayFast.packedGroup 6 0x435c43c8b2722025d9a337c87d15c21a3453f8b4321da279442c887922025d7a29ec87d15c20ca44d0866f0a79435e24490d68cdf143c30e887d15c219943468a7f16865d944f2821f2e920c343e388850de114f6287861d10fa2b8419486e90de621e488097690cde1224593854b0d5a5a0429e8a2b06861aeabb4c61d10fa2b84194850f0de621e488090d7164e5d9eb408a2b24b22aca86bc87d15c25d2486b8ab28af315e4414887f24c117462b185610ba15b86b708878ae135c245a855f98d1a57e2874c21f06560d243dfc7bf2ece19948745767a2fe197c3df570996b22acc43e8ae1065221f457086350d3a0d4c8bf888b0e8229fc3e0976713ca1844447884724c25c245a15767865657aabb2c94512820722bb1d0f913c95d8630886ecaebf493c55957558b4e5d461c183b8ae9321f4570834515655cee10781ccacd30b1411a917a90fb268443e823106b25d7c18f487daebe28ac4d0887d06ba0c7415f8a7e90fb29fc5ac864315661a74bb0975113ca086cbaa82bf2e762d5c30f917f10fa223c17587a92cd15cee15f831d16b22684559869d2ec25d444f2821b2d6e5cec43e888f05d61ea416981ad04861884ba45761aea227944d08325065a29fc5ab93250a255d7e1988a7eaebb0b6416a820d26315d6e8d282b0aeb3086c8cf5757873612b2baad7572eaa28ac118834315660d345ac833722f619e439b91a4aeaf5d54515967113415d561a58ab2aea714bc34d90e2ae770d64b9d5751abfe29faba7d0f90e6d5d36ae584a8ae97511c9cc57498a462be2b2cc6e52cb15d1e01f82d6a7ff4ffc1ba57458a961cdc978574380924812b0fd61f0e55177e19485dead2f18b4b4b54938d2a0e9431e9492a6df15649b75741834208e2b9fc41d02ca1082b9ed0530ade3f6ab54c0eb05125aa2a49c5ad29255c66b8c8878adc343648d7549b869a1c32974c81525d14dbe30d9106908b1a44b70936f29351ece1a688448cd70d24335470f8f661c3ab9dca2b235e2acab9cc21b05fd19ae387870d0bca19aab9bc5452d055cd6111966aae671ef417a51bf8a6246fab13c50d2c4d5cc63cc87ba935316ac4d4572f8c6a1c3aa54c5ab10ed4bb630b94a8a20b4414976549d8c92527295ec6930c2216bc95e5641ac82435250dc6370c72286aafbc8472bed2d8e2d785ab16c55cb6326845aae570ef422d450387d61504281572989de1542b93c0f505715c969a795c48feb1a9439691208a870fac2a187f4ae47153489b57218d36473a9cfc48f273d4a5e2969296ae3f1a44384571d83520b22b8dc14d00f95c6686c96b8a92f1a74a4b532b894a4caab8bc48d09de137ab8ac45b08be033c2a95713840a069414081eaae231a94395520583ee4812b87c081016d5c3609581250d525132b85c041009a03ac8fd570581ba57d49109522a5cf0cd4b3852b7a56e16b497355a7827a569a46ec0f1057112761e388dc89371274290849aace308c4b3851f58c5a08ac19a80b1073a47d421256ff81c65562b2bc331262546e6244852d2371541eb2b8878a90748b4a8353af82f20a8a99dd483095d072619c930f03924cec1cd93aeadf703fc3a751eba3d6493ab7cc3dd10914cce24485d890db149c63645df8d124ccc43687c10e8247a42ef86ecadbb04f4a9456d1867a47029efc1f727bd5b2e2b096dcad6b1a0cb6856578dba595a1ccc625073156961e295a4ad4b1ab4b524b038c222c0aa14c04d285155b60d1956c893b148419b82e509395ace03c84848393189c19c930f039209cc99d839b014e4f82b4ac3252bd952e604b92fc8dff18ac37f523f8d565a528e5c20f05b542ae2338422968b1c8c895872693cf08bc1b0496986a225a24aec6232d11252603a803f00e60c0c16d481f819e440a408c0892755201637186ad0d0e138c7dc8149289a0492375c7c10d77088c18646678c26472a30cc6af2df106c630c81b085cb17d4380415d8a4205720d8c2e506a606c44ae8b528cc748fc37541b183621866b7d87030d62144e29396b6836306c4172c3292d6506c6289888d03620b9444587c1249e2ca42978489102e20c4b7d8949128e279c35d84e50c321a2c5a294b926762bec34283dd100a12a230cc83106a61a5c15e86df060e579443186670b52156499396ca85cf0dfc1cf42e5adf61c0c35882fd05e21cc4b5a41b18962144c44587c1102e223441887b5111e20ccb7d83530d2e0af424682f1249e0b9c17281131502279c35d84e5026e12a425593670a1a0e2457d83dd0cc657942d483d503f64c9c2738b4510225c1430c81b10af1198e331868b09fe2d14295933b0cf2137a35dc2f10d2e4ccc35d868b0b524c9c5a24513966e144c44587c1111a1ed41a98697057a0bc492782e503aa5bfcb7d848f0a36279c11389a32b2214242fe94ff02d5144e59b888d0f6a0d4c38186b1057a0c1cb7e851b06ca1cc434b90ab0a26207c749876d05e2571417356ff86a61ac43818731060e0d8ca2f84f5029e5bfaa7fc17d29fd59ce31a8654a46b04dc91a42e98092011c17444058caa59cc2025709a8f64c9aaa6c19f2a995c162ac86192e095c1e2fe8424ae0b1b7c321822310915c0e36f821f0c2a2122a4dc68b29355c069ee963f07da11824d9c9b306722802b7fc2f120f106c60ce81b0adfb146c0ae56b38d2e1a24b5953df833a) (q (ReplayFast.packedGroup 6 0x7ba470c68d23d518fe5a7967c8adb2d3c2fc86810c061a0c2b385650c7e49dc4708a91146615b41b28bf316d60a8a5f9d61f18f12fc6341960a95232a442b6c56d06622a0a548c63f0d062d3c4708bf12ebe2a42470d74711c12fc65a7868305ae180c2fc92770d021a0c2b185670aca444415182a106ca2dae064817f26e528ce2fc86030542587c65d4a3196d61cca31fc63f0ada28c41988a02946318fc5b58a330ac228c4346856d1426280c8f5833913692dae2b6833d15052d9eb81961893df08240f7456d8c7e27bc5b58c950ada5df487c8b4f0bf2180c341856106ca0d8c5b382d32d6a58cc9d7967a96cf29544e08a8b249e1f145488847292915b6bbe856d17e22d3c2b085630ace0d940ba817f181259ec611976b0112217c06e8c57016e1d8c3cb8b6715162a4c52a95030d1a31048f5936c8adb2d3c64086030d0615842f885630ace0b8462b81ef222208248a082d3188232bc4e08a8b152629542b691ea96d72dac5f990f913820c9cbbe8a5497e75dcc5494be997d22ff42c58bf696d72d3c5b3c68305a92d866418c5905c22fca4f7c563169e1a0c16a8a8e8c7f158c2b3827703e618fc1b18c5903b22d9c5b08c9506520c9c5b590f913dd2d862b1856704ee07cc31f836318b207645478b61067a2daa5b0c5630ace09dc0f9863f06c631642b081d916c257ec5b3463fa6621a0c3018321064a158c2b0833706624ad44e08a8f15162a4c10d863f04f65ddc3d753318ac6076430192b3151d2d9e56e81d914251ede350863f06a21eda338c67119bd1d4624486a30ea12d3e5a78b670d0215842b294c72a024cc417e86cb09514cc65b38b4f0ac2159497f839e98cb3194665527b885216525a7d27b29924cc433a86830cf6158c3998cdf0ce213bc9478b4ea4f74cc43998cdf24f619c2668c681095130f62b085651879319666b858b18bd2d3e66f8c6519a2162c5a7578da6ce0e7abc5c3cf07aa330abc4cc452a5e316abc3c14f0d960c0aa64c5630ace5322bc1c3bb197d5dfe65f856f188d5dce19683292ee52d9e2b385612efe08340e690f926622d9c3998cdea46748cc2764b678ace1584bbf820d039a43e491282d10ac6444433a86810d0619ec39984ab029e0c0ca96928f16aa158c5b38cb318ca3344194858b2efa2b725b3c5610ac62d9abbfd7832efd5e161089616af071ccc2939766af031b2c17e577fa662158466f8cc9189e15bc5a354dda9ba30cabbec6030d060c82998c56326614aee0a3958525755dee0bc91129417180c3418a0b068a45ec50946718ac2158c33856338ac2159cb19577998922dec1fe8c44aeef1d04930577586522952bb9c68314aa4ad44e057718d0212aa918d23116b55dbe0e682d104e15db610291a0aed72e8c5d58371175d5da6208839eaecf1a0425657658ac6159426883bcaec703d4b98561b987215bc62d54dda9ba30625b3d61b16cd5d7e2b085632ebd48c69188b38aebf2a2c2d58a8e8cc7198c2b94b1d8c6618dc58e574981ce01f2380c5f102be0584380573582c21072b98c17503315c7e33a86810d0619ec0ba928cae0715842b193caad1f0bd4b98936cacfb1a0c16b567baa3e3072b3cc5610ace095cb19c20b0399520e6138b8b181a038409c9482ac3f15842b182090b9d58565df8cbb04f2318a99bd6bf266d566630f9544a8230d3c824530b81b2027a981c5ef2b314bce31385c50b054af627786cea5570ca437851c589124c0a8c9ce07086e42fa8c8c6892579438e86490c3086238325acc64d07c211925abc6412e3d2d462d58adc9697191c3559666856b471415a4b43a7fe5a2a59ac61f2e712c9e48284d1162300bc1dc427d843609f257cc04f00a6138a570c6792c292ace95580b893cb0d7456f49a1ac6619e4342961e928b550c2ed487d87fe10cc9d4453d8a4a05c205dc0690e9a1fb43b180bb0751148632187be8a3b14bc87144958cca1bb20aec15d0e6e1252283c6e50c020fc4b3c44578dca59ec285415d8a7a2cd443e8ae10dbe148453f845725fe0cf4b6d89e515f231b42fa821f16862d444d0855902ba5b0c2838b271622151431b919316b2223c8c84495934214f459a89451282125428e8b570d1a29fc5a1851b28be123cb7e81c9283e1424256915914574c1c0b4451d8a7a2cd443e8ae10a424c2c37c851d25e65b0c37e89e50c1a2be42a28b11064a087c5a883d929022d6224ac53d166a29fc24a8b570a42164619e86fc892b5c2429e8b3510fa2b842a2963128164bc45598b1114562d2c15e86450d4207642c88495164d164629e8b3510fa2b8436f83a50b22121ca0856098ac61abc1db86490c321a1c2d3944d2251435e1f680cb08c914f629e8b572ec62d4443e8ae1043e435c5ac853d16ae185439a83272cfa520286bc53d16ae58243148af907ba188c5a1855916a218ac4f2887d15c2268486b8ab32e061f14927567d87ba48dc57c56098a7a2d5c872833d14fd435e31b86390c662c44515968f169519be10f86152c1114f64a289412e1214f457c866f0a1a435c3468a7f168618941ce90eb095a070424991b507c602a421250d7a1ae2aca876c6df0dda220443c967d2e6920762ac8617103a498286bc66f0a1a2684b84853d15f221f45709333164e5a042468a2b2bf64b645a1466f93425c2429e8af910fa2b84194866f0dde) (ReplayFast.packedGroup 6 0x18042b085f10aca108c1cf492b899a15423fec5610aca1ff41fa839e8ffb0f1406f84750ffa487c9f449278c2e1a348d548bb81be158c2ca842908ea1d7e3af87fc8adb15b449e805100de15842b1892f1176249c49585ab2c292fd62b085652ed12f5666a84311999198e34686170cc52ece219843719952b069d8809c800f001c5ea436981c248620edc1db02b90cbe5988af50a1e2d320edc5610ac6538208cc5630aca0ef2003c007065e32140fe8ac0800f076c660832f190a04ec0038bf501fe04343b781190f320da208cc0ff008e33041978c85027600dc2b185650ed21dbc3ba915b29f20f1465f83bd09620464170961f18b5001e003876f065e3214af88c0c800f076c6608799000e0da606f836918e22ecc62d8b8b840a2d3e14491a0800f00dc0ed8cc1169e0cbc642813b22b6012c65f80070ac615941de9765096254e46614b4f87a20f146208cc283b731c40ed8c27181a04041978c85027604343b7879917e231145c58bb301122d3a5c5c5630ace0dbc65b885f051a0ac464a8c5a969f076c6138c0d02020cbc642813b021a1da490f80dd017210a4a0041db865e321409d8c7103b628cc62d4ac1988a2fc46384a3184760ac2505c23b2f090cbe1978c0d02021dac08747b98ed6558a31fc1610959174630085f104ba059420e93dc86d333042b0856701be038c0728c7117662e2c613936b169e3254622432fa9920da413b8c5b065e2fd4098863f006e01243bb85d10e920364a0a8c7086d3316c1978bf5026218fc01b80490eee17443a483691716282c3dc8cc094171a0c2b0856701ca31c4613821126d6057c0a5911a8f730da43dc8b8a90e3510c2c5801307551ee634093cd095917465fa85630aca1ee443885d1198e0f2465f83bd0962219a2e8c2150d9a1742438c6750d0619ec2b1887119850da662d832f17ea04c431f8049006e19d4341867b0ac60da40a7814b1986309c07087490f7221c61e394d914611ee62b085630f7233021b4cc710ec20da45d9879381b65c3a1b4c32f17ea03fc09887770f2632dc1b48117030a2b04662479398b60cbc5fa877705c654421b4c211051a0bec9b495ff06c10cbe3b0832f196e0da463888710422051c02792bb00fa05d40bf803d184e2ecc5c587932e1d21c62b1856501d603e40788bb319822e2c9d6842908625e0a1b4c36918e11ee61e894f919861b34ab5436984ee0cbc65b83690f721c6c66447b98422316c01b86750bf2158c391887118b25e1c15b8cc71986036409e8aba86d309dc1b487b9184e30343c99660865f0cbc5058bb318e203ac1088277056d0cbe1978c70990705cc0cc432f8686051c62d8049006e19d42fc86030ac60844197831b0e4a1cac4388c59198e0becbc381fb198604f43a480d919060ae415b8cc104760aa40c0939121aa520a197ccc904220d0c0a38c5b00921e7c01b856310e2316466382fb2f0e07ec661813d0e9203646418cc12f0a0adc8a0832f197e162c0f0835315b9450630185630aca56141dd94990249320e34185610ace03940718c2717164dac88c4bf381ca064a31fc1fb0c7e331a560c4b10ac6159425e83bd197d2aee02481fb0e9118fe2b0856319921b242e641db81ea076c17082dd17ea16ec65b41db83b618fc5f98cc70d66330c0a690d50f722fd411f8bd48f7305d40b98cb714162eca31fcc832282331c622819d03f20bac33a85630aca18fc36a82f50f721dd43ce81df0b1632fc1de97650962046c5fa463f8ac2158c560863f1575450607a81db04ee084c15b4c998df2058c37d4c8383b609dc10580f5056d1e4e06e80e117662e2c0bf828d011e036406841db85d62fc40ed82e117ea2f54622819d027653bc0fc80490f260bc462c873f240a1e7411d81dd16ce331c2c58cbf0ac615941de976509624d2c6614c598ac2158c62c91df198d3166bc583c918835d9465f45bb828a5cc20edcbd5027653bc0fc81d5009231140ce81db0f3e1e743ca87b92f120bd43c98bf30e7e16ec6634bf38d622afe2b085630b991e4e0fc8bf3188a06746388c590f26309c3ce8a1303b62fd416e81452ec632da3c9c793157e1ee45f98c4518b2309c6418bb301b62e2c64a8c4118b2309c02e80d903f20dac17a8cb705c22fd48699730992b08ec9b64c838f262fcc622819d190608ecaf74c8398b2309c3c98abf0f7201740fc8c83196e0b7417a4c8382f20a34b204c5986de0dc406e80e1196e32645d98b8b051a315e12e82b0957f2afc5f9cbf318e131060af8c9897e70bac5f8c6832cf20b54a814abf83aa0bc4bc48abf18e12d3e30085f12e6a4f7255fc6b10ac2158ca678cc70b5a16d455f4a5584760272518d28f197d284e0fc82e103b5282e2b1856704ee09e40f98c5a940703745d44671aa3a5484640463f8b5a05722b6c5f90c06013402882a8863715b455b8a1306360d1452a431b956e15b41a5831b0ada0d0c505431b863615b41a185f90c06158c31f911105421ccc33849778cae462cbb0431ba1f228c418d833d156e15b44bb834b140525de5188a5517e225da509c6030d0615b41a1917a86372adc2b68343169e180c341831b0696284c52a85f90c061a0cb5a82d32c660a825b5cc8905ba318a518d4a10adb2adc518856d0ce32d3c2b08563152217343384a918cea15842b191df0da128ce2b18567040a))))) (q (q (q (ReplayFast.packedGroup 6 0x4ada44ec1f52342492a3fed23d2a451e4607295188a1310c43c84477806e00e45e4400d800e003423b850919a203a40a68199009a010407491430c02180c2f885670aca22743808423006649c4241456d8dee1cda284cc0d000d11de284800d08ee001c606856c8ebf0b7c11f456d8ffa4784020856d13722fd43af47fd8d0231122b6c56d0ffa066402086750bf2180434086830cf622940af971f251a4a240918177177a1cac2328b1f063522965d08bb51776450c02085f90c021a043018683175e0c840b78bf501522edc22f9195021605d40bb8bb1177a0c2427c842f158d1ff62b085651149142623b8509184e2ea2284c0070ac215941cf800d008218042f880e90a12186c252814d084622740cc45098a12001c2b086810ac630f42e686c70951003623b8007174622cc3fe800c835f0d2456e400d986630ac1e98bc7035e2de40718c1d001a04ec09e8c1f2e1630b2006c00d18322e2c60d8049186607fc01c87490ed64ef45ff41af978e06bc09d813d183e30b4b858c1c835f01342b285670082023c01980fd178e30cc0068c1903fe1a0460e8b8b183606744958277127204343b4876f0f3a1e64a2181af185208ecbb294ad27b924e63408683021524ae02685650ace0104047803301ce1a0434194e901a2042c2fc86010ac606040919662801b24ac6198939185615842b38565041a48940e682d1178e275c616813d1596003420c839e801b00dc11d83d30c0617c45bc827101c6003455d8b4f18352b2e30092ef2285275e02680410c0215842f88565094a053c1cf9749084524e602680410d0230f4076892b041a01f40a784a892572fc460e450988ee142461a48b3984e3072452c39f0c0217c407b94b4913b159c2b2804d011e22ca284c007008219d430186830be2158c2b385650c3612940a694c728a2142407b8bf5114a13bc36890f1090606642b6807d253e0bdc0b79271068200cc8bd889d2e3d229628480f7029a4c1c0cc8bc10cea1a042b1817b02e6138c22485948a1351442529143008218042f884230a122292459c7010065229607785f90c021a0434185670aca4c1c5e0804d011e00cc38080d302165d94266845a8e031a043418700913b1a0434181990e0305cc08545098be212948a18601084603bc0a685f90ac613bc28490f108be56fc22d461b800e1a042b085652f1915b62b1804d00a22ed45df8ba70b1624e2284c5f1094a450c30084230cea1b445e0814d01de010489685f90c065c2c9d394e902f20a8223bc00708ee227400389d70d0215842b2978d0ac610a42ca8bb317aa01042b08565094a0e7c340868308521804284892b021617c421180ef0136053405a86030ac2159c2b296f125de057c380803327320c8456c88fd2b56158402885f90c06155c0be94ff0ada0f7c45988a511aa191430d8327290d291e1a9831a93b30b8411f49d781ee55d249ec429163d24be5c68437172924ae0bb892a9233040c91a489d8ac610a42ca8c29086230ac3fecbf5187a05a223bc0070ac215943fe847718520e7c1fa889d17ea4ea45bc489d8ac215941cf856321e2165405a85f90c021a04230943909ae2f94a5683f516f254c43ac95bd178d11de00385610aca11dc5fa839f07ea22749d48b8c913b2fd461e80b500821d7e02986750d021a0c33d84a92eca4a3223bc0b5000e17e430086810ac2158c2b2839f08ee165448c846088ef001c23b80b50c0217e422f85610aca0e7c30186830ace3034977892f2e76057c3809119193a0c8449e4477913a02d42fc86010c061a0c2b085631372117c6678a4722860fd4058815f0e02303c64e83210ebe11dc58d8add065627623afcb1713ae0cac565447787a6037c2d5875f08ed291e2b08565148d26e62fc86010d0215842b185650b2a11841cf8919a8724d9a44ec0b50bf2180434085610ac61594665859521e211841cf943909ae0fd45fc8bd9295a57145c7876f0eb654c23fec0070ffa26e4617889d0c020e842fc80b508be180c2b18919197231dc5198c6518be0aa413c8a18923318042fc80b508be1a0c2b1856718ee217c632891917e20b5c52f49198ac62464020885a913b15842b2839f07ea4ea45fa889d17012e4e09896fa913b2fd45cb804116ee022444e805d01721d8c3b68c5916ea013c42d8b8302762dca44ecbf5187a2e4c07b8041188209dcbb68b7d0b1609e45c485bb16ee022405a86750d021a0c33d856316ea316c5ca817d113a4a3262dc4f9097a4eaa620cbf5016a01045bb8089017e1d8c3b68c5916ea013c94480fd021a2dca617c5610aca0e7c1fa83a1185e1d64a988c4117ea309c5c04c45829a12a2620c5610aca0e7c05a8c40985f15842b2839f07ea0e8405a85f90c024ea46228c2e98b357145b94c4597ea1db42b0856325722e0caf98b72988317e43008c2f88be2e3c20c86010c061a0c2b0856725de1c040af973b06420b6449e8ca0984f15842b191de937315842b28c2b17ea0e7c5bc83f527511ff64dc80070ffa30bc606c5610aca14941cf49b98ffa001c30083a10bf202d4233845f0ac215944dc8a47873e149449749b98c02180c34185610ace0584380815f064226e465347fd8c020e842fc80b508ce117c00386030d0615842b3850d0ffa2ffc497870102be0c8460489b9a2864bbc9cc893d948e298c19589b8925f) (ReplayFast.packedGroup 6 0x2dec0ce800729ea309c5cb856f16e604040aa8b8d0b160dec02a8061007615842b1807f002a1cf44d287ed0f0e0604aab83ab02b214b45ca400f801a039406c80070712003c3c885d1011e328425c846308ed12e60078791009a00f40478939232911de1b68cb8835f01741719436801f003451980dd001e11dc0d78bb5000e00346138bbf0ace15849b58ba50ade018402f8ba70b1612e428485c110861e54bc2823b2b5114262b3856126d61a0c358883729f912e65dc8bbf0cea15842b186d517561acc5ae447781ba003c0d78bb5000e00346138bbf0ace15849b58ba50ade00f406c856308ee2e7c5198ba70b1625448fd8bab05c22ae223bc00701ba003c0d78bb506f600346138bbf0ace15849b58ba50ade00f403080d9009e052403e8205174e0c2c3ef839086171e6ca9741e180ba018428441af800e003461380dd001e2efc2b3856126d62e942b780d90232078422293cd00a6001c1c48681035e5d9425341af807a064433a86810ac22e7c26f91fb175628cc5d382e1031225fa0aac44903c1023600383892efe162cb0d400f809a00f40479195001a2e2c2b3856126d6036433a86830ac602348f180d5051a0c8c0aa81e112724e4400796831872311c621831b0b1606ba0f0c5630aca0eea007c00702aa15bc04780d9011a035400691e3009a00f48ca8b8b0cea1a0434185610ac64e4409184572d06046418d800f17b62f2c0f08bd6801f023c8f1867501b20354b41831b000e15bc026803d232a03f45c5800e83c32c242c58b3a801f017402f8561021a1da43b787810f3254bc0d98c0318c2003c584815882ab003404780d9011a03541468277009a00f48ca80fd1716309c2b3856126d6017402f8c63189a32ec5ee810d0ed21dbc3ce8799295e4db45058b6a811b11dc026803d011e465407e800d1716309c2b3856126d6015402e806100be0364003803b0cea17e42ab8429089611243b38155199e2ff46318c15189a2dbc1bd8463033a2f743958cbb06361c14383810d0ed21dbc3f187810e721e641d3808d01164454a9784b90a5e21242b8815b06161d4a0aac567001a15849b5808f08ee10a4225844901b205545c580070cea17e430186830ac6300c6008be3181e555c0ce84630b161fac395917b18162b743d0831b06aa510a0aac567001a15849b5808f009a00f48ca84290896112434186751716017c06c8007071217e430185631272118c395917b02aa0c6c06882771006586c2b7977f2aae310c2c587eb15ba1e841a981e0900715844cd446382fe0a340684155819e159c006856126d6309c047804d007a465407e84770852112c22487670d0619d43408457171601742fc86030e5645ec18d815517ae317462384630f32543a231c007146256a20aac04d007a023c8ca80fd001a2e2c2b3856126d6015402e8061000e0e241bd81551796586c23187690fc64e1c1d34463809a00f4047846323290556003837b0ac6162caab8add0fca0554621835506a6281a0aac007007615842b1819d0ade1cec0aa8b3a8ecf1a0c33a868108ae00345c58055000e00ec30185610ac631846258c1317f6333466e819d06f615bc2c59557134a2cec3f2817f0e7645ec0aa8ae688ef023c026803d232a1a0434184768a13142408b461b86f60e9a284c77b0fce0e9a006c0e50d021a0c501892b18ee0134047803d232a003423bc1130215019600383892ecd003600383890d022fac256804d007a180c2f8841527ba0594a8f826d028e08348fe4007801a1424003847717ea01948a183f50c3611d4602461b80ca2e0223bc065117631e423b80650ece186c1008c668ecf0f4c401461b926614243b3800d027201945ce4477975e11dc1e2804b0c36053c2f8806511761d9c00384a522861804211800d0a1204e402080af225a2c6c5cec9d7180911de5ce88bb0ece076c284861b001a333cbb28476975f2e7445d81db19ad2e7630d86cb00ca31ea45dc61b0ac2158c2e686c728a1200e0328c768ecf019400680e518ed14265e68065800e186c00684a500ca06440b44477ab262ff223ac0e12ac607de9a795b880cb001c5fa861b094a450c1fa800d00821a04341806501ca1e446698bd9182201340479563232a1dcc08588210292144427c8cd5099a06040954065800e2fd48a183f5001a14245ec8bc503ee2e7423b8767243e200c3c4819300ca11d445d843117ad11de003856327d24dfc93d8bd683ef159c2b0936b000e186c2848bc917ea2f6423b800d00821a04341804d011e2e2cb85919517962f3c085804903ee04fcbb28bd717430f14b264509800e00340208509009a023c9e491948a1303c42b3856126d6001c5fa861b001a010428491fb175e2e84b308be30ace15849b580070c3603c402091fb17ea304434182d70bf218042b181492eca01f422f8213040a300c6078c15086254525d0c00d0272186c5d58ba1176e2e945cf81fd2eca2ed402583c513ad2ebeac9800c8a13003409c804f00a62ebcac9800722860fd40068bf7173e0f142844baf801a1e44ac98bf897470f148ad4b4f8792456a58fcc8706e2328258dc5610ace31449b5924a962f180c2b085f10ace30ecbb79224959743cca88438f871e1d22563d4c91165275e080874e937308549c747ff87a211d43ff84e6925703845c048b38096012462e48a58d16)) (q (ReplayFast.packedGroup 6 0x177c29d80412a5a00fc2b0858521d6161c2e2891f121e17cc4ab832d0c765ba42d68903125a236415f848f26ea12aa401c845100624c2422c5df007e01044a087069007010401f85870c4e22b23bec03f0082254c2c3862711611c260238b928e0f18d4a449189296113fe38488eb008214eca9685df12361c1c2869301128e225c44f89090ea6248c1ee848909fe1d0c44887b28e0f010429d952d0bbe1a74256848f0ea61c1c4458a308e0f010425686850e0e251c93083252d7e232a383c7c10bbe00f40b78707064a0cdc3be88ac8e13177c475869d0a760104a96887921b224ec31a8709248e1d4e3a9891a8efb57ac47d47538a5e248a35ac8d10b6a23622d6c3dd0a1e4b2229dc933121216b44918a0b02ba14ec48b89370bbe227c4a386910d6a2d5c3be96fd11311ad63458041111a222c41887410d6a4c04272850d095d16b6505815d0bbe13dc52384e50b5a1d4c422893a8b5b01cc505815d148e13d4272868b0bbe1a442b480750b5a1ad4439886b107a436440189350baa4d02401c5df23ca46a4432886f0a560d0c1d081d5100622622d6c5a90b5a4d0449a4a478bbe0104257850d07ba1a442558487091a246c29784ff0e862244518c70d069a23aa505c15d1416177c498895d128e23d449d86890a1a18d48c64a0b807e01044a0c5a90b0a24c249bc5b5127524ce29288f580e60104a37489f891e0104518453b8a3601cc02084af0a7613d244bc071007a01042918629083e225647a84248bbf252c2ef8933112a5a6c44c489580e6010449b45df9266250444b86770bbe14acb4188988bbf282c4a38689008201cc4998897091a13d4257850d0bbe00fc48d8923112a4a648758908912f24cc0398041095613d4b408898912b246c49189171262122497645df9416251c49980410bbe146c25745df80e6139427a96812376227c1ad88950bbe225a518c5190959282e44c893300e60104b4084f50a4e12ba499c6a5125e22649e7969b2d061cb44a389230a560104a96893311f64ce44654a078c1a185c308968912a524ce0388483007a010450389331211281e30e850f255621e440a922b1235280e30886f092ff0ff4a98495180825d1c4a7c685095924f602089398cee12b249bc6770d5a13d425549338a4a107a497c041248d24ae0ff8915879e50b2483c62d04dd23d61f0848291df0ccc92e48bb827e3a02401c0cf2a6e52623f6c8ff12ba241a3efc8ef12ba23d23d0c08101b62b04b874791922e1df6299891a8ea71d4c49147678776138a3a9c531122d1c1e19f82270c565422382c2110d921752380c30902ad18fe07693d68ba303540158095012e45241dd4571858e582a2b5c035008a539a2abd5ef0a134ed4af844bba2be4cfc0f544b982d205ac13480b288ef448497883be855f037ca29400f801a001c1c48681001e0abc31f8be4856b2ea406f8c76855f003c006805d000e0e242b08567055e2f1c07f8c1d26d6309c5198c1929ba306c08693b52a5d0abe340800f000e0e2431f401798c60b84644400f802a003c06d80e3001a03643008683055e30ac5db8c77029a013400b8477287212e410891fb033200fc88d82b506720bea25cc6750d0611dc33d8563251e12c400780e3055e005c63b80db176e2e2c62f8bf9190e0b84071800d1856053406d8bb700ba036433a819902f2046c65c969918221ddc18d810301061e0c1a4815688ef005c00780db01c60abc5db800d1856053463b85f90c02116c0bd90d4802f0abc00780e318ee036c5db800d185603645c58c5f009a05345fc80070ac2158c2b283bb002e47ec03e8c870416084c1708c4919ae31942b78ab8802f332c5fc86750bf21a043018683002e035406994ff2d063354271831b08ae12f449e8914855f03641574407800e0e242b7961b126e0b845f342af800e0e2430085f1248a12120aac44b0905046625a8918801f003c5c6800d16f20554157943902f62dc406f8b8f29b20462157c155001e2e340298b75001a2de406c80070ac6159c2b2811909622dcc1dd886708521df43bd879b0eca101c5b88b81184e2e5c0c7971f10be01d401f8b7716fa2dec04495a9017e08ec13b82ae880f014c0068b790cea17e430186830ace15940bc87010196033c5c4917b0e5600cc92b831a82ab1a040038389001e2e340aa8b95287212aa0aac00f171a00345bc80d90cea1a0429581192b56137a007cb750cea1a041d08b7301fe003c29584e302aa12f44c84155897a14ac003837b074200345bc86750bf21a0434181e1125e2dc40bc872b08ae24f418d4015800e0e24bb8400f801a2de45ca800f16e205ec00a800707121a040a684aa802b00345bc80d90331003e5ba800f16e60174a94400f81be2e046138b9716e603fc003837b00ba01841c48681097612b42868b7701125714a2287690ede1e043ee8159072215ac203400d801e038400a8b7500c253d406e8b71001a2e2c5be8c27172e05545c6858b08ee001c1bd804d01b21a0c2b18b73097212dc5c891fb17e22e0c16b82e1148112e6a13886688ef001c2b08563007e253c2b78b7a802b03840078b77001a03745b88b8b16fa53d46138b9702aa2e342c580d9000e19d42fc86030d0615842b196872cf22dec2b7801508c62e248bd8add134a06043958a471571005600780e1001a03745b88b8b16fa) (q (ReplayFast.packedGroup 6 0x1a2ca3349318dba59aa497c615048524b6345960492470d34b03491f807655c248dc0512a35245e1938dd6803b00641099210801748f4aaf400587fa002c3ac809f000a004400e491381ca2e8a488c3fd1145243e4b18329065a257a486cfa506de41d2484d6e1253502ae313839d21d606fc2568019073a124c8da83e301561092481c60322f5240619b8c6c91ff1cd447dc48d09de12a247cc5ef0bea117a47ac0ff02625112474c8f911d206c447a891291ef188cb6d48f580a6013c27786a909c11ae60a0813f0d7123c6128826508b1155e0ce855688b31164229860a8567006402983b9235a0aca477c0dd22a523ae266931c91cf05040c948e581d2444a46fc147024a04ac26c944c91b7236c6b883c71ad5236e1e283d11ad9236621188d181da120a465c4bd243123161e487a2871f00d41c748c381ba59823fec0dd0ff923066ae8d7f0d6635e205cc7650fce02e400883a6917f03fc12448bd8c1e184455e48b786f60f0c1c848b5806a038c3a548b1879600ec072813f0e9122be01a80db0e7d22b607080e51ae922a624686a92485229e00c86770d9e407410a92f6892f006432886af076e169c40f90d703d246b424b812309c5228e07095b891430f2c1e990b090df052426384f490d70f6431b8438908b1aa495e47ed8276275a3efc0ed27cd0e361e6838c8f9718b411680ab04dd1e9eb8693768f4700e49ab4791826e045a066c233019a0262375c46b15911ad619990fa89ff006403e91fb04261b421fcc01901f250bc8fd86d085670ee4ad783bd0b26118203ac13d096a54d2039c019009e48e2038c4d1120a00bc1de404185be544201fc21f2de6496200ec03b07fa0f2c963401b8bde17fc139401980e6232c27f803f0082006c45b88b5003222fc2c2930f003a228446288c3249e17143e288c1108e18cc453401980e613fc00d88b7116a0064465807100ea1a3415b91eb0d6a228200ec019003a01cc27f801b116e0ca4465803f0082161c987860d0f221e8caa2401d80e613fc00d88b7068a22d200dc01b068e006419482231196281c3d186f10dda143433286bb22021f2c1b982eb12a1006e27f807100ea0adc00d807311961ad4454401b80e6006c1a3834b11c9006e1fc84ff00320acc039801b00ea1bac47f868d03d6240c31c94a50b52593c00e47a3919621e444291010fa20c341b982bb05d65d1a375c21b00320cb430f88cb0dd6597c37682eb10f25d1c88082bb06191bae00c832d0c3e232c33286bb28fa1f1c175888512a2143437843f987f20d1c37543f9807e01042c285a9108a086c00c832d0c3e01cc36c890311ee18e445394a510aa19843a087a7166a0fe437846eb80320cb437587a323d623c23d1c03f008216142d480190cca1a2435d815d0f8a171441e88f1110e255a375c03f008216142d48019065a18e445394a510aa199437546b586725912039d251119500f670790ad04f2406a00ec9010b5623fa00cc94709fe01c403a82b700e6007400c803d007e130e81f8d57047a3f6a039c019007a00fc135801d2da2228a00ec019056613fc038803d007e01d43968949056e09ac45182b30e5a00644a488db003201d4159872d12ba175427f8071056e252435a803d007e3f646aa823d2079006619e852711ea0cdc15986a50e5a257427f807524da00641b087a280330acc39686a500ea01cc17d86d324da006c00c82c912ba5c8c2e782b30d4a1cb437084ff003600742b1864725e252f426183b88f2313fc111821f11410ace159894a867715bc7e642b389fe01c403a82b7115a21bc19d830710d622c41a784ff00e201d415b88ad12ba190c1598703007e01041b18fd120821e4442987ed115e22f43ef47ed8c1e15bcb124791867621ac32190d927f61e4219dc86b11620d3c27f807100ea0adc456864305661c0c01f8041119623bc19d87ed11520d8c4728fd1208246bc2b79196916322b4458890311de2362458c8d9115a21ac321833b116223c445ec3272dd122e6307834f0c86476c8c491a8915b226415988df09fe01c403a82b710d65044381925106c5229e01f80412d121614306947a913f0ffc82548998e061cca44bd58b0eb10cee27f807100ea0cec15b964490df0cfcb22479189fe21bc4504753865214861aa8520856713fc44b875310f2436415988b9235e239a159c52505651d4e44b82b30a1a24ec308863526021d4c44788470a4a00fc020890d28f616123a9c041112e24ec159850d26025bbc34488992a5a197c8e787910ea5226601f891121d6255244bc93b0c6a1c0c02088972e1254b448d85ad125e248a3c8c91b0d3624ec8e78791273e226244bc4ff117a0acc286893b0d221a24b8c96ee856723d41598041127654b4256848f0ea6225c8c189228567242402082b30a564a843a9952d11e90ace020803d083e119c49d861111ea54b444f96730b520aca44fc93b10a6436444bd72112350ace0208071127613fc03a803d083e120c1f084250c5a0acc2f7803f21d624f444b89310b5624d42d091271fad225e49d86e90e0601c449885ab0ade24d42d0912700821ccc85d486fa35e229a435c4ff11791486111852090cb0d3486d94b0908b00fc02086250b0d200e23396728efb18d432b45df8dee1cca29dc635291113fe27f88eb0a762574498453b89fe200c3be895b1262) (ReplayFast.packedGroup 6 0x24ba425c223109533461cb8032999b17342ca92c099930e6c2c24cc78cf21b442e5807c897f122425f91b8892b0cac10f861f092a0c32662d2a70229330e2b086270c1533060268018997f094c0e5c1a1039524661e8891899771a142534cb9827a05040a18e38996f18042fc845e994f10c49f494490751327601b94f2992b15fc9ea956090e31e743f188708517067c14580510afe451cb7a83e310c132161dc92db092212aa617c4b701fe535a453c8a709511946328971486ab00a4617435386a60d52638c1a703dd318694788010779317690a8484954f14648f885f52b59273e17094748d331a7434c869b154d0d561aa89ce98b30f442764c4d81d601f2625ce6d01c633ea623cee51b9e3dc479e8fed27263fca622cc451a0a039467a4c4581c603847204c43a966063c0c58c4181d201f261cc1a9047230be01382c8985b0144104807c9853068c0e84a198c7218dc3198a18984f54b417388a8983729c42978a66958728a42358a1693ab153c0bd88f8939311ac4ea49c3847a15bc4ef49af8d525c5a1abcadf0dd62b0a1aac9af06ae270a1a9c35306a926d617092a8935b48a49134801805e00c416445c38ade0f3c2e1435593920d444da435386aa0d4c4d64333857e0ccc4004c0b87de0fc40194b478582073259ec54528252cbe1f7850696570e240034b218d4a5cda56ac2c706392a7e3458829106215d435b81ad05d60b4a4eece871cf20b7472d495192a207aa425c6391095254610382090da10fde31a821f06920c9c9fd8bc92746214c1fb4923869a1a7419482bd12464e8443c92aa923b3ca41fe8d1a9123342c1fe8ea68e1b05940b18d331f5e0ff47de45ad841e085416b451d8a4e14745ad850d0a4e149424384a30a362cf428e85ad1122247457e8ae5168e187419485590d1a1c3443f8863057a2ada48ecafd15ca1874194870d10f24404541930f13d2493c55b48ab82c6281a448c51d129a2ddc9598a828e1b1bc45ad463b879a0e422d6c51d091a2cac3518ab70a3b14744488ad50a36149c24f848d0cee121c292815d0a1a299c34d85ad0c761c34346975314e118ee2e28c0a8b5b29c453d85ad14ad147648e8527091a127c56a815d184e224425184870a4a146c286863b0e1a1a34980887921b25ae4455851d155122ae4a887b30a5e23cc5109339132d1c365978af3155a4e1c8c1949a8c7712346138677261e1ccc36785a90b8a1c345578aa9153e16b631d85ac8e1b0d343868b330e0e2772386c52f0e1a460c4558af6923b2b540ae8891093e128c24686770a4e2a9448e8b21261e276c3998b2525ca1c1a48ec48d123a254460d8ace984f1a744e5c69b154922ae308848725d221e4378832510a618d4377853b139622ac50348918a4e149428d848d090e1a144484c1b8662281a605c7330d9d22462868b29166e2bec34d8c2707ba306c3a1889125921c343218343145a4d1c90b4ad58a36149c56a8525090e1a142468b29184e1434605888b102e306a613c52f166d306e59b920f15f5302e3488b370a5e49543868643068628b49a38ae303622ad256acc0b0d221a14292851b0a1a306cb5c8a2115aa4d1c1ac899698371a24445874125362bc256ac51b15aa06c45544c0b8d121a4424686850a4a14348e2899115de4a6c43c90d918162b3cb0596b9143d302e0d88aa4980b2e7cb3f807c980313bc0ae4bff85a2072a5fec08302ad2fee07f951297f3036ca824bf7826e0f1cae84bf58c26211c1fb8848824f038cadc4013ab6a5a6409340098012004cae94beb820605625f3c5610d0d2f8e0be90d497af040c25a811697ab036c91e879297971a9c2e286d09793087c31a96c52c252efe1a38bbe978b088c19486390c2259443e288810d761994bb04bbf865243b25dec09301652eee36e96f8977302c4b2492ee976f397c2c58e9a97671a943694bb1806a00e41204889841a0bea377c329069245fc44587c10e821bbc3328888975f0d1ca3e4bab816e38025d3d16523712e9601881a12c5e0e7a3fbc10302ad1e9e0a381750f4d18f69b687990ede571221cc69f074a18f429683df09121fdc21c4019803247f25d1c0192e3d141e00c8506973f0064af14b9d80325c6a24dc01909352e4e00c91f4839300640e4453f803214fa1dac01907692e4600c920c971f00648984b8d80324f825c4c01923f52e0e00c942e96fb006494f4b7780324bea5bac01927352dce00c90fc96e300648ee4b6f80324a2a5b5c01925192d5e00c921090b7006442d4b3b8032437259ac01923392c2600c91ac87c700641f14ae7803246d2570c01923292b0600c912c948f006489a4a318032448a019c019006501f600c807c913f28c444f905d07fa413244fc401113d28c66a88d4d07f6352250dc135123d282e37196c68daf07c498d82090dad281e00c92f88e1f1c3cbb049a18c9e191c0f64963803247ba4afc1350229257609b84b708621ffa49bc639126d244e025891280eb0f4403a495b857e4cda40ec6d91039255e3428ae092ab00e4ba149538d16524a462c04b1189125e2a4849690d711ac43542af808a0aba4a8c6172bf1252e074977a929317f4baa461b8786186a066c3ed0199251e196959888c703ac231494181ba548a49ec35d134124ee31a8a1a848b17ac12249378c2a521a2f3c6dd0bcd24d6357949c9267)))) (q (q (ReplayFast.packedGroup 6 0x192c0749293283e57342588ded20b241ac8318d572b4a562299bc4ad27a20b5c16d833d26ae4cdc104821326e64d1c327829d0e5e4f5e6f693b59f2a39dc4618f4ca68f19e433f833d095a0194949934725914cde9e882d700ca17542bd933702d14bb616a82db0d0a4bb297bc4a9095e1a149e885ad0baa174c16b857b26324ed2453c4af0952124c1ce85cf0c964bdc453955101ee50ac15181e907c6026457353d59a66392c7408ed69e5b153c4d68f2ca79305c416c857f25724e643258ba4a3eb03cc8fa45c586fe0b9c2e283ba9e5b430c7578f2d219a43249e1c3c5185d4d460419350a76b1a14b2393aaa75f053ca3b52c78c9e4b0415192c72785225644a8484a7571a0433b867d0c964bdc57393a3812605a2283ce870aa20e0428353a185820b0c5b883e3285602629b4c2d726d232549cdc5f30c0a108a9c2d2610d1a4e129c9d2831af25d142a596a50bde33349c3c17509c53afe1198197019230b475f82a2a6871934b919342a6634cc40b45347a68e05a29bbc0c701f54d2e9a58168a6e712b4341833926e64b240b49337011e5b9a9b9c0a902d14da636085ad27da2f9c2e75357a7a24b5416b534b977a024c0358b8ca68f4b6495b806f25d34bdc2e752d5a5d2192c96a53378cf219fc2ea85d30736192c97b809317194cc696c92b700de1752991d2b727b94bee1b087252daa2d126f9ce851e1e35749068df2a5f326b485d90c31c1a43246be837b20994bde3259666a5db4f4425652e98ba61734037839b17194b5633c9667171a0dfc1cd92d50b4d4b262bd862ea58f15f40e0929300650256026809503422b9a960d1470b8a4442949c23325260a8a561cac314294af60528b8ca57712a4257868527a20b6295bc2c30d0a02a45b852a98ba62d2c03e52a785aa0b6c34292a70a4e4aa4955c6c70e6d4aa616d82d50d0a4a9c29285270cfe083c34184ab0afe325443085cf04a6099c30586470e654a9e25484ad0d8e4f42950d2ff21f231b4059802903994a7e3178bbc965712ac5958686a51b149c39986e30e6e1a9417b9211029649140928129032e05dc51888a8a517484425452898a964c1a93dc48d025149ae19e8736a4bb31c488882d8a4af38747168ea11d4604cc27c88cb03263a643c492270faa10a429b52558dc604a438a944ca4a3083416c5247828e1ccc371816705961cdc352924502524b3c595952ca48b4e24595944ca40b01449025243ad3215344a58b589e570444ae2813d1e5548f639987370d7e1b8c9354da3808a368a91cc52502d148d60b293e5095d48a66c087fd1c21365e6cb8e2ea44f4b6c1dc9225870a12b290bd68301a9485602292150ec6487c3a688af0076340290ad37f2b3633ca908c6cb0e6d48360408e80a2a704e48a98110a40b2e34019819f05b13b4e09e81311da5387e09981411c3d47f67188e211d523a749c98d98837b06f40538ae69e5f3ac488d8f2ea3f703dc0a591fb090a4f948cc80b1095a1a1416c9399041a008c9e351fb895212bc342849108220b641cf820d264e47d6ac093b6a35f46bc25784ad0d96123498351f18ace17c434195b305ad47be371918c969f012c5a751eb8dc601949f284ad0d0a46b416b51e5893243928f0c4a9281a1b543428737067a0b528eecd0f1a5a476e1e78708a39f03b424251bba5fe43e463695e0a36b0b5434284ad235f4f940b751ad81e6121424191990152193480e81a115ce01bc0e651a9a7ca05a28d0c0650e6e1ccc35286d509e623ec371941ca33b518416a867921ca465e8a1816aa32b4f94256518d893204a26cbc7fd1b2d462e3b588b0a3073c541b88ed4a2cb1a148a8812d024a12ac4ab93150b2a2e3c23050e58daa13cc277812889ab1cdc39a84d521c9457e0b093c70951450e2938736a283020c7405135a7b2043a641c14501d2320a898d5a10eb144b6092812b2e1a0b0c2498a0b0e69448e72487091da9306e60d8a82a237570427a511589a243f60a484f4a1f70b7ca3a50f38dc61b8439950ed87f6550213ac3cb04e902f61e580bca1bb020c05ec37b0179436e2f886010841435e21893e92892186a863c2592c7d36de02480451b6d42e602580491ef13fd685c8ff503f640aa85cc1f904023ff2858c1fb04023dd2857cf7d03f23e7a826c3cb010202f280ed3f901653fcea0388b68177011421883c501753f5e10096749fa32b5499180329e4b0b1c4ab4f1d826604c471b4ee5847a371275fc5fd01313a6e8898199029a1b4a743d5ad2e513a06b92809c9cf304ec3a74e5f9e423c2c70e8f1d1a2e3afc792813b080255026ebc6a52e4635e42a58647077d373e31e8dc89ad322fc857462b9b9e18ac6bd83fb1ad118ae1fe83ff2171164639686a50c56052c29386f90bde35e40cc859100f20bea6e7d0b51aea10048634d798e4605f43924cdd9bda10c482c4c99a1c610cc2178e008c571cb435286d30c56129439686a50da6053437c92c50bde17d431482e70e461c94ad6927502fa06642a880f701d223e2315c72d0d4a18ac39285ef193118ae39686a50da6053429386f90bde1c8c0be8be3033203dc831872d0a4e4b1437c862b0d4a1b4c0a685ef0e4605f40cc80790dfa0cf40e980d902be2f8c6ab872d205a35ac73b9053027633726b5c1fd1fb533761e5800499a736a40bb8e0c8e8f087c193924f0e8e) (q (ReplayFast.packedGroup 6 0x1ac436a86cf05ee0be4094816b067a0cc41688733106e05a2461ce030f2635c241bc4af23ea20dc4d9969d03be259c2c9836104ee230c7df8f8d1d923ccc08c911e918712048a9857d2e0a230a2c9c48112fa26041a2859292cf385c0238f1d12cd26ce02680e700f9259e7378e6d1c9a0f549be803912bb07fc90148c599c63694add8da6850312a434280a5050220d419e88a70e6e3e5473b906f027204440ae876f252216d43cc82d1040e196e32d8fda8f4b39c47368cfb07fe1e92461c0e51bc5229e105821105ad20d692882d48503029441a88a705020574181929085030a0415c48a7906a05a4097816b21a648d47a68f951cee418cab1876d287d20d6935816a905b0444462876e8f4b39bc7368c4b1c2e362c4ae8e6a8f3f038406e8ce88cbb398cb088e668afb385c76488c31b3d12067998e271e8e3adc9be959283bf3e4c73a8deb11863d2a052c481014a0ce40ef816e880339dc7828d571d0202046f641df867202c405681df0d9a13cc99482db05aa083c342824380fa51fc25641df895212bc34284912ac20b62052c481014a1b2410a82f90d861b3425781df28525c9c47d84a9092604a4257945f1bda419c73b906b1e0a3cac07f8769243e1dd43c082431e9a02245f5824902ae13e482c830720da014c96d8b9f2686154a121d7271bda12a42488685095e09dc453956122321e4c6ab41df890223ec05282f90d9a12a42498129095e1b2435882430562120405286b10d920be436684af11f612a4249812903be090e8338f951cee050479593d70ee6013440989b918b203b483141df8902029436684a90d0a19f42578065279220dc0b440a5890223ec2be832504861b1c27986c1014a100416182c1059e04a435885e52e4e19748168e771e0a25446b5813b2be6077c7ff45e58412084c2f2465d84ee06442d49727205a39dc7828d6b006e04ecaf987710f7a0bd416f82e120920dd47ff87cf18e2452c14c8c2d108e162482c8ded01b202ec2eb44018afa02940af848104861b0427986c700ca16b4b938400892b2d149a18550880331f48168e7720d6355c7a693eb0276020c8298111080255043b790590eb64c2c51840a58902090c27986c711f61ac405281f5041216b410982c3205a3e5473b8fff025204fc0888f0503bf1dc41709732814b1254240824309e61b1c47d85cf0b120294256868509260b5cb9d914703361974158902d1f2a39dc7ff813f022207e43b4879d03be0b840948f048cbb120412184f3092a0294256868505ae5cec011807d0342451c2e786c111f6192c2d39227018e0a8caef8168814b090c24a85cf0b12120427986c70afa23ec03284a10cba0b0c16082cf025202940f582b11ffe40b47ca8e771fb63c140fc93b3027e04443b5879e814b120447d8065048613cc250865d058604a42be82c10cfe1254363833d01490a060788168814b173c32580a5072e0dfc1c0862f084e182c14082930e8f40b473b8f050ebe412232ec6c726ea0b5c63e95df2c2e4da232dd52f1ffd125624085cb048613cc3638495095a1a14248849305ae0704052c65b0066029403e465b809e014403582b90bcb40b473b8fff13b23c1224ac481048613cc363839b0afe0b5c2e58495009a01ac15c93d6892b2e3466380a5814a05a2121c57d067a0c94b2b848111f616a403284a9095e5034369867d0d0a12441c485ad05ae06b42bf95612e76451c2e780230342196c0c88b9f0e66191c2d393590c1a12543a38ae30cba15dc41a88290f56215c32b85e50c72090c4d94747a70a277c56d821f04861eac42e962512cd12560d6961d0686125457193ff0cae179432e8577105a20d488087ab061a090c15e89c68cbb27ac3a38abc892b4e144ef8adb043e090c3d287a92202220424a465b89521a1416b84af0afe5cec0d085ad0b9e1244ab0867d281a1204369857d067a019439986472c5e05a22c9ce671f0a230c6ee457d85b60b5434282c1095a15fcb9d448189020ce495d93af25d912062be82152632164c24684931d7e0ac42be92f705a21974ae4865b042a12047ca8e771fb6419c09c81110ede1dcc3cc88132a5e3ffc2cd96e520b22fdc782465da4d64bda32dc2150ba5175e32e85d70cb54bde2c9848d0afa572495d45938afa0854ba6457d9d7e0194976833d05624bdc33e86850922124c24685ad05ae4f4425785d50ba615a42be81c1260e4d1c397902d1cee414c09d81110ede1f7445b905900a6164c99853479696191c998d3a300654bde75f92ed05620cf4b2b84a9095a4f4416b867925ee01e403d873709ea4cc40cc939326954cc603d84a909ea4bb419e873700f212b49e882d70cf2595c9a39283266216549ab80d727ad4d5e39b96a50a96138c0bf93d6a68f1cdc9a349778c221a244bb5331895a4f4416b82c10b8e57a499882e6a5ef12b49e884a91d7e4bb4158833d2cae01942ea85d30af60e6c1ce873725ee4c1c9a591f32e8a0d829a5c73706c628bc82452f78e6e0b5c15892f7268f0d8c99bd02d1f2a0dbc82452f78cfe191c9a54ebfa5ee3afc34285ad0baa174c99b95cb05ad4cde246857d03824c1c9d54ebfa5ee4ebc25693d125ee019416d935705ae0cf400f867f266e053439b801d02be3afcaea9346a6e7416473b8f052b1a41b29a3c01f003a053401482770baa174ca2e95810af6) (ReplayFast.packedGroup 6 0xd409a89b48ca707d403d911b1e52346c7878ec301c60f4c3f64055867a07d400f80a524d61ccc90886b111f61af402a8653194e385c7368e751ce233ec6c58c4b1cc6011c1e99589006a04d49164ca78dc607d403288c50202043c3b4876f243e1d6c4e78ca7113e12849f596c10582085c6708de307fe379a670c0db2a46566c13b842903e6489c91f4ca7aa62049c6f149cf99d235546a68d1301be380a462cdad1e963adc7a38d1f01b6380a02ac07b00f200fc0cc81f500de007c05282b10416081445382772d065a6c327835f2c9e1a140bb94ff244e4e841198b8d06f201544628ca719c2273c6c08bb71c39273e0818ce3176e36344e78d88976f548c9d88bb699c739fc4e78e5c976f54c4ac4846b1d562edc5864ce188de036c6c84ca79a0a338467c8d091a06162c1e98ca6918b33cc7088e2d1c52360c7178e2b1c4a00d468e81350177162c05d405580aa33b4080810f0ed21dbc90f87750eb6548c6d38ce32b72020c23887091189338e6738ceb13b2338a676cced1a1a3b0475c8eb51d7a20b609d882c9a1b57143b4921f0f2636ac4ec8dae80ab00dc02e805502221da43ba8d0d020211bc6d3808901b61ce469b819d1a8111be239846f15d9343668e8ced99da343268ec0db01c636c2676cd1d13b2348200fc03f02be029400f8cc9a3f646d200fc03f01de057c32d8cc925fe4a8405982d9003e1a148af4cc9807e196cb9380ef02be02946648f4d1cee04040878769243e34bc254868505aa052c6764d2f829a33b65188ce5a0c637b49f49058999303bc0af87370e661a9466484a90daa1a140a5807d2b02008c059919927313326077814d2422554416d9581004602cc8cc81cc8cb700fc077815f00de20d434292b7095a57848dd8569038e0b6c103821125163d3473b8101021e1dbc3cc865a807f00fc0b44cc78892489a1c0c38101c203946a643819a4e038c7c54365867a20dc03780650e66484487983650d0a0b0c16082cf16e22e34256821719920e041bf862f247e07cc32792ea906f01bc03282b10416229c33f868505862dc45c684ad19920e0431795428f3f2c2488142818f3e36e406d8d26837306e414080e301be3392140cd2f01b636fa0dcc0e101ca037467641a19302258448b897c807f068403d803f011e06e414093b729a212b2140c1b9034200fc41b88a70502331c6d4cf4d1cee0404087876d1f2a418c09c943e998f194c0b547df998e398a397d0230b270dbc82245119f1e3ccc7c8822f89f214420dcc1a1007e20dc45393dd011e05ac19e807900de0a04052806515c606e416b82f7040e06ac2fb86070bfe182411785db29d21cbc3ef844b0b264dca397c8a7067a0194b9f93eb0e5e39dc6c3c07b22363c12397c72f0e2a1c4c0c54ae395ce12b40858cd086cb0cf4037926b242243cc35e82d70d0e06e4573403f850206840b58365007e4f5c329c33d00f60194935873311f647ba01fc36527ae05ac19e8281014a00fc2c9c733242247aa01fc365138e05ac198833d064a026c14080a524d61ccc908969d0b2639d47368e271c6e362c70b8653157a54ec3fe8981007e25822c9d69d0d62164cac88ae286cb06840fa807b00f201bc14080a50562082c1088205114e09dc34282c3256e12b405995e122b201fc04885830bde0aa46c38365025245444828183096251545d58eaf1c9636647538e8501ba04fc0054bab806e36a409c81110ed21dbc90f8bab217e432c80b8871879221c25d5c0e512262eaa6d4c03709b637246e18fc71f7a3e843b180df02763f5a1b2c1a1050201ec03c806f114e19e46c384ff040a4adc0598091056202941058685095a57842c185ef055205ac1988da906c937568a980e501ba37546f789d91b49372679c8dc31f7a4fa47db4da9890a13d425884c91b5238c46cc8e4b27e638826d4cdc9027204443b4921f22361c8e7618f291b524fa4791436583121c8c1b24dc9a2363b5a6c3c1a1040a01e403788a7256e02cc04882b1014a082c34284ad2bc2160c2f782a9068601fc161867904ee08440b5833d064a465488c926b0e6623ec381835f0e365c046c38dc906ea1f3c42389870cce26226c3cd871b2f365c7204e459d3238b47508c5b1d45372609c81110ee2454c07280dd1baa38146e48def1b4a0b849f74d979b0a391472393bb1c45361e55e92291b2e011c6c380e501ba36426c3d25707a6064c3c4878f243e1e8c05b8d86a233439493541a1834205a25a7d061169e415277ccf8b1d7f3e4c7648e0387a61c226fbcbd512fa33f41708cf89b4f37bc6d280411bed35c6815836f208d35ae77a836f1df1331e1b78e66967f10a49134adb89b6454c76b8fc71f7a3e8409880ff04020f4c3a74abd827e04cc70c41a185022b6c0d0814f136506860528adb27ba466441b8281157a237416b81cd03422cfc4d9814920c63e5473b8f0517ef0394ac94b3f81ce01949f2938b090612b433e954e95b702941408abd11ba4f5a55ec8dd00ca05ac19e833124d6484439986b111f613cc8f5870313662af4b4e8adb2b2227ac571c9c7090226044b0899722a604042be89172c6e453ca3a4adb89e626cc03288fb157a5a7419885938e36164a55ec4f323dd27ae7138e711cda362c9dd8e72938f4e049be8de2937316bc59f4837809a4c8a140c0a509525034249848d0502))) (q (ReplayFast.packedGroup 6 0x81410881f500de0ac428d87370e66446435884ef2c9e007c1469543171e0f0472881af188a135455e81930f161e3c9098653081e39fc4898e7c881f103c1b78083013e3a441fe8e8e8ca738b44898e2a89ab38ec7118e391c26040c87d41af835e04e48a9811101c211bc3b48d631a2e194c6ac41afa27a42e426a8101021e1da441a8ecb1eea3e5c0d78708906b04ec3a7846f1ef6276476844d59d663cc44ec8f34803f1cccb4e801e881f33f41b78cfe814b25844d18981133623844be403f9baa068200fc9a3132e26044cd899112fa1a349994019814a006419c840f003e13540b7401f814a0064993801f169e0ce40b7401f80320ce40b7801f007e39dc41a840f029a006419c80ef1e9a0664080810f180a1da4026921f1a5d00fe41a840f014a0064993833901ea05bc19c80b104b200fa41ac01f081e05340528019264e0ce411d8079038620d467c8bb905b61a147ed8e7705ee2b042568d871e9a3ffc1738c8326da47fc672401f814a00649938339003e05ba125c14d01ea0adc5ab90d50496193c02894ff2d052d3e0588837a67612a2207c019067205aa1b2cf95048740fc1b8902c807f0b6416d8685029e090a00fc0ad01620ce487c8737242213cc16a82db0d0a070c12140198032029401f801f01d20d9441b84a9091a12bc248926f09261a1433e8065090a120c207844b2a9e025416b97852dca4dca41bd1e1090a120c8d78b4f19d500661b2803f003e03a402680a5029a00640cc8485090605ec0bc817325fe1124065883726e6332639987370d4a5a6226ac15f19910d9601f801f014a33841b2940d09aa39dc36780e920c641bc83383d3027a057408892910ee6444c409817b02e6139c83684b51e09347667d8d4f1a2630bc6a54d1b9e763d2c75b953d1e9113561b2940d007e007c074804d014a47840a59113129605ec26a8d0d85ee01f21b2c03f003e03a4026814d06ca01f226ad26b09a9286e89594ab06c1196e17082f486cb196c0fa803f029a338400f80e9014a06640bd817902e605bc1b28e771aae418c8378f0501c6380a1b2c33d03ea01941b290f3242249ac399802b005201fc06480cb0d7a50941dd81f3042e334c16793eb113e343470b8c4b1cc639ac50d8e689a1b339c3b7875b013e038c682d0231dfe27647fd4ce1807e007c07480a50562434c15c8cf9067a20dc06490d4832b065486583c9217d06561e983c5218901566f18deb1c06367a00fc01f007e0154b9381951722338468280f7014a121424183f519d637b473b9531269e2dc2682c0f7014a12142418d5719d74bfca0691e10e66052c8898a312485338607b814d090a120c03e83f525fe10a40288cd32752362c6f68d9f1ba248446754cd399f6355c6898d3f242227646a14195803e06540b747a581b6038c6f146538eea0102283c2010e11065601f80552e4e007c28384a9092612346698195032e28c449b81290f4a2dc43b7875b0ca6029493591e10d620b444da8de51bc6367c9e18de0936b036c0228b71136a1dbc671806300ce41843d18fd499a700fc198819103412dc6ae28111027a3c02283c14d0a0e065c518893719a62dc4027807c99a73d3473b8101226a34ba5b8ca31067a0294908807d00a23fd46768e6d1ce2362c62583ff118924de68f8ce919f635346a58101011244d4aad4507829a0cf4052819900d6036449b850719a648448d04507867a0294669926b24221ccc87985070942227c4628de31b1637ac6cf8dd91bbe0f4c0988b3f84020012462c035008a54c43ac876d19ce385c7368e751cc604d47eb45078d7a01945b596c10a0e378c6c58deb1b3e37646e28ce707a64fdc3b74507895a1c0c35e88fb118a39b473889eb06fa10a428348c5858212b435e88fb19ce1da490f8b3f1fea231259fc1eb03de09dc91f8b3f275923164628769243e26d46709566926f05340cc8d551aae48448d0910d0402329a02ac01f00aa05ba1a9ce6f1c4e385c73a8e7307aa046202ac03f06620cf4192801f00aa2dc403c80a5090a50141fa91d508522b641a98b4f09f737b49d48d5686a710a403d807903320d4c9d48dad1b16379c0808083021e1da43ba878102b213e46f481770a9205f42a68d9f09ea377439982f7008240b21a9c4291a3e33a467d8d5116fe0404044810f0ed2487c3c080bf02b209dc27d84f9126e354c0be854d06a6351a5b8c07900de0ac445386850586501424280cd16e1015600f805502dd33e6105821105b533b667389b51ba2367c675c9d91bb126d63b7803501b6338c4da4ce7ab8a044409d8ef499c71da43b7921f0eb6566c5dbc46b2a61015600f8055176d334e7a68e770202043c3b7875b0ca5329e4e78cfa976f12a434288a703ea02945a78f4d1cee355c26d906720c60404b7f4b4fa4d60bdc8f049b59dfe04c45a746539bda418cac4906a80ab007c02a86531e9a39dc8318ded1aae41ac08091312b11194e03d8079007e0664037801f014a0ac41058211040a229c13b86790d0a0b0c27f93a109ea5bdc329811302ee241422e89b51c6236647538d0b01b62eda4dac7ed105a0404041810f0ed2487c3c0879302b2334c27c8e0a905b3cf47a78f571ec6347441647ed9aea35fc69e8d5d1ade11bc416465380f613d425884db03ea3cbc3298e211c6236647538d0b1d0a398408180db07a6) (q (ReplayFast.packedGroup 6 0x58424f852525c21b440ca8c71049611bc8428ea7219635d485f813b0402012c64e446f829a03d4518819508de38c46858e9721ba3a72237c14d260e2d5c88d804f129a3c7c48e88e88497006413b81610a4a017412590851d4e3d6c85a8d75217e405c08087a1288a27647038c831239092e23780df01c6033c677424381ea0ae41258732803f00642528527003e4c3c121921127ea16c42ce8019094a007c987824327ea149c90885b11cee3e5409c81110ed600dc0568adb148e41bc83181af835e3ffa56dcf9501ca418a482c5bf0b7216cc5ae45b1803e0ce42d8816691c32e6c5cc957e916335fc05190bc8b63007c19c8cf900321294987824327ea149c908814f047602b412c917114620b64728949104ee19e4970830318e213bc27f81290706010c45888e11d623a9c7108e571cc2039409985b091c3065409c81110ed21dbc3b5921f0e4623f447080e501ba373c80b48fd9c1e25047b148e18f462aec7e548b19c963dc47bf863d1dad090e00c84a5003e4c3c19c823b0a4e595c16a946105b619e40e182432556173c2ea84ef125204a445888e11cee339c3b7875b20c6355c05190312d9a407a470d2ab067202b44d98c2d00fa449447e8b4b2c0240fc7a68309209122c611d8259070603046f982af11c224144588f29241a381a470c3711d1922c609f81110ede1d6c48280a3013a02046fe42af9b8634cc04093d48487007c19c88b106ca22c400f833905b6070c16a867928c2006425285270e6e1ac427990e502ce02b44d9807d138e0abc02180511fea23847368243204523867fa88e11cc6286e1b88e6491c3339c09c82430ede514c80f48b1803e0ce416d825902cd20d609f81110ede1d6c41a809d010238146fd8da50402245241acd731ace224468b45d186e23a221c1c04d1899030606c81b9009a01f200fc0c1029e007c10a86cd0605007e00c85270182484400f84a50a4a0e0c2ced0631cee3e5409c81110ede1f743ad8d57000341bc82983d307fa0004ad14383a7ba4f5a060c01f0032149c06092ab1cee007c00c84a50182149c95583830b3a04e4088876f0eb617422edcd43203e0f2c1fe83948ba34aac8318f4d1aae2444829459da5563e521c1c01905eb05941b24243827204443b887bd05ea0dc494341ebab0202ca060c24302ce0064252801f04860e0444b80cb2cae127c292851b0a4e0302065ce6d1cea33ec73188351cd1030644b813902221dbc3ad88b10182355c7a6808320c6568c82940c1809a225c09c81110ee21ef43b4879d07021cdc39990f30d6213bc35e84f3019647c403e91ef2d821a1c2c2862f01823fd41c190231dfe196c7fd40c1858231c40f592e1074203021c1c2c1027204443b887bd0ed21e743b5876f006e0e0448980c103d6030c7818ffd0cb640aa061c03707a61c2455d8ee68183013413b93770c9e03040618b8d0aa21cac50d829907063fe477e902111c23f4a065c4f309de07d40658c7720c2412c8f783cf07671c2477f40cb83ea01e427986bd09de013409c81110ede00dc4898b3f2d821a1c56d82170b0a0b0431781f32bd216742e885db01960ecc5c64b3f8aca158c1de8c7295b707d435e91ef2d82085c14c8d6b1c0635c2458c897070203ec9eb87370e6613bc27988b103ea3fd4509c05100f922c609c81110ede1d6c3b588b112fa54c42b5847112ff41841e7904a92fb2ea48f780549163350c6a68ce91a920114458489787023e2c7c391391f0238dc8a788971a4d090e00f8019094a14940b293dd055e090c00c84a5003e059429293dd055e595c2938733233a5a744be890f1cc925f64e39152807f00fc32e42af9f163e1c7c08e37229e3ccc6dc813b2be20abc3b741af87a62aea00fc1af11ba007c0b349059ac20dc46ae48ad9f4234cc7de8dc30276229e3298110912f04ec00248918402476a329c7690ede487c3ad8bb72759007e0d7960f11ba0ac400c851b0a4e0cc400f80190a4e484413b84a5120a00642939211094a2244080810f0ed21dbc90f875b115a194a448cf39114e04e444b401fac1e23741588277094a007c9558891120b38c47258ea71a16366474b894127622442448d2ab04ee224409c81110ed21dbc90f875b115923860ce8a12915b229c4a08e071bfa244467748a79eb6348c6d9897f1ea922469558d331f423ebc7de8f39105b020c09d88972b45007e15c80d92c1e237486984a5093e47c400f882d1c963a147588e971d4e342c41ac13f04020f3c002482d894a127c39b873309de1af437191ef2d3a5b043f6c58501491c3672091391c72384c67a8e491c7a103e09a8b3e803f0ae406c960f056209dc00f840e8ca734cc38681271f79103e8a98f390202043c3b4921f2a46370a00fd1f12c1e434c39b873309de1af437191ef2d82161400f43c1a27648fa0d7c2b104ee434c00c84a50a4a149c03781f5042633e4108820b040a229c0b285851ca219fc33c8683058618bc0d786d109ea5bdc1e09543171e49f40ca840f188a392c6858e851cc238c474b813f009222441c7440f8fda103c26ac8ad22a5103e7d08faf21723ce47de813b04e90f061e08e4b1a163a146cc813f17a90f0627a84b103ea0f0448284cd08ba2eac3f6808310590f060dc8ada835f00642938525094a084c10585850c5e229c16186830cf219fc67c833102ca) (ReplayFast.packedGroup 6 0x93c8b886cf264e135418182e7028e1384430860b2b2e18c41478f2d030e58ac4cd4059817600646028c4d00b2194e168816689d70ff4ad180050eb216e496540598032301462685270e661b8c05d87370d7e0004595849305f2123409484a309221b2435882110a4a0b64728858506720ac415c960f2c2e18bc13b806b01b2241402c86531c3e13ac5ea8bb689d73a7c7528e1d1ca63a6474a856f09d5194e4708e3d06f638fa02cc80d027204443b4921f00b2194c46181ff0b723b847f78fe909d63faa461cf5912823812329c77310261dbc3ad8c59167e07fc85b8f5d122235da02cc13902221da43ba921f0ede194c460805911b6230ca9287931ad23682482d28f2b5e32140f4971316e920367df8ed302221da490f880d120a1c243fe8c73808a366a626c1652bbe0b62602c0bb0032149c39b86c90e66084400085250d0a0b2c25584d502cd2f5690e8c58976f387c6838bd51b25194e3b988130ede31644898dff0ca635b259fcd390ca6372a482c90503fe34c43298dc0920b34943298db491831c243fe80451b49135634186e311ba45c4993824f04c2193c121c8610c1502ee12180190a4a058c16a868527e2000425586830cf219fc16d946119f203d40b0851b0a4e5c9c15b932904b609dc17389050da64f44970819524ba13545d588c1167e342c7548ea71b323a1474e8eb11cc200d40a180ba97571a0c33f804d2a862e3ca5c4b3f967e136c46087fc967f04ec09e9086918325f4460815c92fb038c06d8e06920b1cdc39986d50c9e0a2c21347fd806e53c2121c0190a4a479c00c8b3f0486059a26ad25d120a406c0fc908a848700640008243167e0ce415887fd2c1e5aa414681f5042613547258e8506de3a4a26ac4d512f92d9e842836f215125f601b8fbd1f823dfc79c8fbf12fa0124ad348ada7b225023fec2b104ee1ff47548e4b1b3232e45a747fd83720ac413b91531159090e00080190a4a149c39b87330dc61a9436a824305aa518416d86830d0a12ac2bf828b23be0b9c99a42438002006429387370e661a9436a821306720ac4b07827704862d9c74f8e2d1c82364465c87fc96cf000400c85270e6e1ccc35286d50486084c19c82b901b20ac43278b6721a6583c3718bab04ee22440888769243e454c406cf372a4636fa121c0010032149c39b87330d4a1b5410983390562193c5b390d32c1e1b8c3588b3f048620345d5d24517562d74b8848bb997222ea5a7c7fd169d2eae371835f2259203613b880d1c3e2eac5a787fd1b1a0dbc6c74bab9c3e5a7413b82870e362d3c5d58cf117aa36025d5cdf71b2636545d4c3d102312d3e6c18bd519e520367218d8519ea0f4465c8793101a1d8a121c0010032149c39b87330d4a1b54109833905720364158864f04ee2d9c869960f0dc62cfc5a79711048649145aec6e3225a152c0944243912204448a987690eea090c3298d0f1a5201046954b4f8002006429387370e661a9436a821306720ae406c82b12cae0d7c8a981a0967f0594aef82da95b7307471b8f932afe44bc77c4a479c6e3dcc7c981fb1df12756072894d1f2525f607180e51a6525364dc815c923b0204aaf48e19c8233d471e904d1b09224609d813902623b2a416d0b1215d090e6de8d9b008236ea000c0190a4a000498a848500f2090c18180190486000429293f1279a1b140b380190a4e090c90880010a4a479c24f82cb18fa176e63d868684870064292800127e2090c24280ed23ce4f5a2d8c8ef2ac5090e292848501da036403c847d0852479c24f93f1262a4f3425285270e6e1ccc95584ef02ce1b8c35e833923e247bcb60801f039a339c73a8e371cc639a455e8d8b04020f3c90a41cd8ed21dbc90f959b1b3e37ac6ec8dc51bbe0f3c9fb401f9a8633ec6aa8d491122344a000c01f039a000410a86cd2631000612180190a4e0734908801f02c2129473b8d571e9a0404087876f0eb61f7400090628487006429381cd003e05840b184a5093e146c67c8243263111be18483568487053490880f519f20ae415b82770476435451884ef0d8a0e0c9e7824311c21e845e08bc32afd090e113964904e6565c4ea92f8839b006400f8161094a090c0e6824a881f0f2c1c8424ba0c640b48298e771aae20b47a641cd8486006400f816305aa0b0433c94612cae058425285250a4e1cdc95584ef21ca11bc12588e9039a08ec20788e919ce16743b7875b0b6254140518f448b6303a42d8910c839b4aac12588e905b60734ad985690bb523a673690612096408c4488efe8bb74aac12585db081f39d467d8e631cd2385c1e9840e8bb74aac39b824b0e660b6c0a68ce70ede1f742ed859d01d2065c2d888e928f209dc329897d040237aa474c13b19ce1dac2fb85ef1fea0a8c0618361207a0dac82345b19aaa08044e7459d829a28c403e804d00a2334c7fa8cec8497053406c819900fa092c0288cd288df1cdc955873305b6053403c81f504060664669824b08de3414736446f88de39d47318e691c2e0f4c09a800488df0534673876f19c61d6c4be817b02f25524b418ac306ae03541a3807f2b464102125c7a501c605e4811903506d64112121c019003e058c16a8679094a03d467c82b9056e4c3c12192e90039090e00c84a50a4e007c0b182db05aa19e467c824301ea0adc0a690d5279e0ae411d8a312cae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5840c8805900024d8c59582cd04d606840cb8a31136a24da009c6a50daa0b5416d86850582083c2559561192a15fc1bc837f0476173c49b95e90c8e09dc99f87a10e36362c6f28de31bc237a409e849c8017002c02c93d680170064292800b262a000400984ab2712123409480190002004c00585270e6e00fc36493cd02ce12ac28e8527019900fe00c85270e6e000400984ab0a3a124434086850cfa4e24292800b08fa10a402c965728b64f3416a82d7090a16b4140833900d600fc963969d06c2454c32e40138032002c000852727ca04b492396570032149c2518c3d0a4a121403593e508fa4c5423380590002143439987370dc6193435286d5225a1a1c92280130b521534b4d82bb05822e3c0a581290686175ca2a96bb064a2dcc938885710aa0e8410c883b0f821d041868add0c66163432f86a12dde2a72096c00b27ca04b40b3425b9dca376a0a5c48500d611f45c782c10c9a01e416d966d0afe325417384d509761c6ca2a412d80321494005847d0a4e1ccc39b800100b210a49f2848501b200fc61e84a30dc61a9434384670a36143419282cb2d3a59b42d485d710aa1d043f8838922a633ec6c593a90c26100c9a483dd133100fe6938e371b722dc43b4921f2b35002e02c93d70032000400584ab0a3a123424886852712016428d85270e6e00fc36482f705f204b40b381290e6e1ac44e3969d0296576c90280a7121e39948a98f828297271c523814b20b639b48308ffb07aa04f40fd88c08297052c2a8842904b61c8c737425b96e204e43b48bd5243e37949bf8f488297454c1a9412d8032149c01f800100164e24255848d0e6e0be409486c90a3a033619c833105a25a743f6403f8032149c39b8001001612ac28e86770d0a0164b2b82d50daa0b5c19c8165258212ac39b86b1091a4e2401f8129025e03347368f8b1e8e16c46f140cd938e03345ea91531cdd03361da8d26807f5a740a5803e801701649eb80cd02ce006400080590946033429387370e660e2400386a5260a0ce43718687059659b4005825b0586271c32e812d031a152c6648b5d25b604bc14f412d80b2002c1c480070032128c29387330dc61cdc3528687059619742928001019a4c1419c966d04b60b0c896812d025e56d42e289c7053f24dc8a983b484b703ec0a88187185a00fa005c389000e006425185270e661b8c39b86a50d0e0004165966d05820b0c02c80cd01f61c6c005820913de30b42cd954702a2255c096400b8032149c39987190e36149419c8389000e128c37187370d4a1a1c00082cb2cda4b2416082c3260a1ac402c80cd01f6271c0a5804f04b60a7c03d812f024213541cd8b8d056601fc49b83b50016454c736400b97aa41940058de4876b38dc6dc8f8b0607338c088429f809e04a403e85cb184d096e02782c105860d84096916525260ed4454414b938e5a741b082770342454c6c58e1f169d033600c81650712001c25180010a4e1cdc39986e30d4a1a1c98280bb05ee0be4364814b053e48fc12d925d01990a7e00c85270e6e00040b287330d4a02ec17c8389000e128c371868705860a7c0c38b5d03190a7e1c480070032128c29387330dc61cdc352800100b2271c0b280bb05f255fc36486b1225a0a7c56d414b80a6052a14fc9c722a6259c0ef425b85f20bdc161871b06c2062402796e51152052e518837f257903361c480070032149c39b87330d4a128c371800100b2059405d957f0d924c1414f864f06be0a8c2fb82270b06029205dd2a70da9016605d8211003201640a581bd070603320dec52527e1033605d821100b25c9c07a82b7044e00649ca81630002149c0de84ab27124c3c33e86850cee1244246851d05b24f3c327835f04b60334382891b120906f605d821100b25c9c07a82b7044e09dc11d8019272a052c0b081630002149428d85270712128c5188007019a13840de938f004a0e7cab0857b04e506f60de830289c3084498c82112e4e03d415b822704ee08ec35486a50d4e497427089ad0a9e38343d08d7c89c34e54a4c939708b90c0e343824997361e845e141bd8cf21b3c18140cd8e6e1ccc364864f247e0d7c92e82a880b302ec108800100320164075960f056e0ce40b38289009a149428d8c4d04c206f45d584aa80b302ec1248059019a5e1202cc24900b20ac4066c33902cd016635f867f0492016405d82110002006428d8277101a13842558677091a14748d293cf168a5b5c2a882870506194c16c81ab06720ae4066806b15cd13862518c0d0d0e1b0c270480d986e2e6c5f081391786229c66d46bf849202ec32986be8e47387c5ea46bf8cfe092402c80bb00020064292851b05b20ce435f84ab0cee1b3cb1446bfa1a606e435f96290d62211436781290d4a1a9c01790f1073e160c47c89ad0a9e433475790c91f8a04f45ea46bf856258a435888450d9e1a9435390f11e5a565c47c858310c119fe12480bb0596059a270c2112c520c0c2ea806d0391135617384268493016405d821100020064292851b2bbe03c446e9171189a08ec053824f04c219fc33c86830d0a12ac9e684d525aa01cc35882f9146230b427086bf049210a497e8f2d0c9e182a124cc4723fa3cac3b4876f243e1dd43cc872326da03fc80c824920251afe7db8fb31dae3f046178e4a89ab0e2434286830cf219fc10888dd04c2) (ReplayFast.packedGroup 6 0xa7c1e58005058633c46888d190ade234c3fe42c3808e1c243a580691a1233dc41187e10ade17041c888b70b120de41de8d02853f1614292850d053e11c41e98afb0cc62bca14fc13f01ca002c14f8e1b119a1ff214fc0e50e124d74680400980161b8c24f84a5050a14940b280f104b600240fa8b1b22e256141a9400981e2096c0728e51001202ec1e5829f1c323ba475c88910092275a14fc04702661c243a58e831c9e0f6472c40bb9cf641f47018f08801303c412d964f01ca394437180bb07960b0c1c1808f27ba0aac06894e9294e318414f82cd00120dc476e42cd809601247774009827e00241b88f1485870f2c09f80e5053e0b2c8c180091c2a275c75a40098ade002416142cb809201146ce42c38e961e6c0d9429f827e03943f940bb81e2096c07283b5053e4f7411d80bb1c363bb476f85571d7502ee09f870901760bda14fc13f01ca17443848da1008a1ff2088c5850a4a119c89c811105860a7c7cf81ff1ecd0b0e2339139059a017416182ca859b119c89c91230e1a22448ee8709059904460b280f1007e096cb2781111c26388c71a8e39026a040c170935b0cb50446448811087b31e6c2b7952e876b0f4c1b8909086a701f4343963505f3008c16442f786e23f8a166c0051d990b2e6928f6901c60012161c0e308e634c4696856f15e50ace2398a56853f07f41008f6e850b540c10596a32b8d0a060238c7284b70144102807c80b31cb4005805902d605440b441c388ce44e41e983c52ace3ed2088c03702221dac0e1870922462aec76341c3801611cc53d8a57233202c453c96ab0b563e8a0a8c0650dc6097415893dd0682193c142962d2c5e253a0a5c14b1d0607fc727414b83fa080472a40bba7ee1eec32d83711cb50166005805902d1027678681ff1db50166396801302d500fe0fa8a131059004e12e82b111ba0d04327820504620d6c154400b803201640058013013a00fc6418da8813b004c00580190a4e320c39980190a4e1cdc00580190a4a473c009800b00b2000400c809d1cda3e2c05d838122a502ee63b86e30d4a4914026852502ca4f740e480bb05f204a45ae8c26813b1ac4009805900020064293809d0702491c0a58e6f1c6e22ec5ea414b82960f4409e92330221052e8a98f8c813b002c02680e702a20004352801902ca02ea009c00b00b2000400c8525002600fc04e816302c2052c28e84ab04b6419c73b8f0520c6355c7a683d101c6020c3848e8103ea08ec0e184c284b71ac48338e771e0a418c1e880ff185e535c82c84b1096a549c836414b80b2000400c800b002600fc04e852502c605840a590671cee3c148318d571e9a0f4401b8b71008e038c04195a70ede3a040fa875b0476130cad190530387057464a85bf20dd052e07486a517663a6c4a5817b2659027600980591b51004e00c800b04b6004c01fc0ed0a4a1212009c00b00b2000400c85250a4e1cdc352801302c6058401f8e6f1cda33ec6258e651c4e0f44041809d11ca252c9928cc908de399a04ec0e9009a0b5416d86d50d0a083c255938f192a55842bf8b9f1c1208ec015837906fe162404e80d31cd61d6421487d3075100fe00c85270e6e004c00580e9009a054402c800116e21da43ba800b01d200640b081630d4a1ac4026852505aa0b6c36a8685041e12ac9c78c952ac204bc11d837f007e052c82d8eff117e41520a5c77310261dbc3ad80e32a0a052a009c0190a4e004c39b414b98b23d22009c6e30d4a016400086b10032002c0098381053e2dc43b988130ede1d6c0b3832505021b2416882cb1a362cac25182c3038656e40a58f1d0565070e1c081c3053d0b0e82d8eff20c23f5409e804707aa1e8a140c6b107020a7c5b8877310261dbc3ad87690f021b5444885a903860a0408095050106055c10f82b31dfe175c11f88550f8247a2159d15318b23e3214fce6f1cda1c8c71b42819e923ccc5ea8f4683870e048a98d2680270134292816501ce4f74009815185f23432009c2d505b6054434281c3271e12aa005c0190a4a002c9f880130032002c0b080590002419c8318e771bda355c09e83028027006400581630002149c12d8013009e051494682d528c20b6c33c8685024a1cdc36a84ab032e083c9c7425b8a4e1cca009c019001614949f8801282973bec1fe8efe819b541404e80811b5900fe46d8d1c8027006429387370d4a1ac4371800b02c2058c02c80010a4a004c364812d007e2f347378e6d19f6362c70b8e7507a200d40408045026e13ac73484a32afe2574726403f80b2006400581610a4e1cdc292800102c6004c364812d05ee2dc43b4876f243e1d6c01f8429019a06b41668b17247a052c0d0d59b26fe347a066c75b1a364dfc674825b2a0900fe02c800116e21dbc3ad801900161a943718161007e128c066814b9bc633a46d683db1bbd033600c84a300b200045b8876f0fba1d6c3b4921f0016058409685250a36149c066932515b2052cacd953101021e4c671863707b2199c309809d18ea5ce442a414b9a9e35345bf89cf1a26355468f8d4907a20d5c9f480750b72548c9bf8395044617b201fc0590032002c0b0812d02c60004595803f059a33a46cf8dad04b64502096c05f0f4a329a066c48d0032002c0b0819100b20004889806b01b2321445589370342020452a403f85ee0be400c800b02c6)) (q (ReplayFast.packedGroup 6 0x4aa401f405fa7ca07d41c480070dc61cdc0ef90f900be4f442ea85d31eca15ec32381fd177a0c147c0405f80be3e4c52394c5225d0ace15984a500124f9439b86e903be38dc7c78ec91f16571438484710ee6208428a41df8e6e43e4078965503bd0ace00482b301b2121439b90f927ba59544e342b381b2121400480d90e6e077c87c82f683bf1cdcaef90f922fa57820e6c139157902ee09a8e38803f077c4bf4009817648e41b880bb00121b2c363800b07b6007c731901f1dea40ac44895c5079e011c3b787090f460acc7e6401f801202ec1b8800b003d032e23381df01961c241ca8d12803f1b1c36583b507b61cb435e86e302d2059c1e583d9003e127c474847d090a10a403c806b01da2dac1b7840306260d0411d8943019a4f4c3aa81cd243e0684af98d8a880735c46b59041122a399a1edc0d9090a0e021ecc8971c6e3e1c7998ec91f2612144488101008e0f3ca1843cb88ce077c1c08897003e032c09f8394876b0acc0da43958e12001477d43718176030219dcc2903a20c0e2b3868685ef4f744e342b383ea25647fa41df87960f4c82841b583fa08047ec40bb80121cb435e86cb0d8e077c05d81b50566002c3718e6d1cea39a45e693cd01e612b42429199016246b41818e4c85670acc3718ef5203e408c8158c672b8a0f3c9e680f30ede12b424287dd07ea02c41ca91ad06750ace00582b302ca4f341b842b38dc612b403283b501e6121424180b10152193480e816b06822ddca53889a836b02ec0ef80090d8e38dc3718f8b1d923e4c8878c1d1f0e12149e695c5079e0fd405884ad0ede46b43ee8f650ade0e5205dc1df00121af436584ef0d8e0bdc15980bb1cea39a40728e17008e080409f80c3a8a6167a05dc0bb02ca06d205dc13f08ce002c25681b5092202ec13194c51fea56bc0618f4b20d2415c8769050818703941e980c30e121dacab18eb68567119c005914f1c6e0f6429282b287b312b42488467229e22441ed83d9033e56bc75f84731d923e1c7c480ff28890f6e23380ba83bf002439686bd0d961b1c3718389094a4f9400393eb03be408c17bcf81047b398c07295931de9077e9f2800b05ee077c7c5837104c60d04189859283bf068c9f283d903be286c0dac23d01ca0f4c10081b483bf068c0058263298a07441a08ff523320c4c9ee865d03be03941e987090afa12021ecc00b229e0f640588e3705670acc77c43d9a98a07448cc93dd00b10bde9f2800b05ee0ed47c5437186e240d21dac36f208a41747a3871b2b22417c27c8a7085ef4f9405d423d86e240f20dac70906e23bda05dc00b017603940da81ed1caa564c77141ed87a6080472687091db106d60a88f031cea0394af9876b0f1657d20a8c1fd027e03941e981511c2e3adc46689d682a304fc9fb859e8177453c71b8ec92be63be43b4877308e61dd441080410a221c6c7c24059a6fa291a004c6bd0d8e002c00480bb033a01640a886c70d7a067436580c1036a48e48f341b59e1639fc841907b1fbe24ac6ac41518d8e1af4279872d033a1b2c27780f104b606d42c2815102d64f34841907b06063f7a0a8c16502a106d6b2784a527ca559c0a88f0b1cfe41cc841907f20063f7c2c5863d065a2a320cec6e32bbe0674142849f02d10676aef80c1894a05a202cc0bb00121cb427986bd09de1b1c35886e300160164292849f094a479c2c28e5107b606d40ce820504b653541c180c10d0e07b41da8ea5212e35cc11e883483db08140d389a100a21b8cb4e82f7049a097c156860b294607b45849751247d0bde1a082c707b10676292813f0016067417b83b583fa0dc47458f131abe245484741b5827e0ed20cec13f033a08ec0da8ea51eb2155c80a41b583fa06d470e8c451d2a397402383cf26f656a21edc16501e2096c1b88e8b1e26276480443d985620d0431791c723922cec584855085ef3c9c84b8d73047a0bda0cec13f05620d0431791c72c5a0d6c34191c922760f647938d171de23c6479080e1033a0b74a9f43d986de429c09f900d1ac6428c170819d01c254fa17bc1fd05ee405217cc0f1055658d417c807c876b3b847298d371fd23fc402380ff01c20f3c100874e836b07f4af9876f0f3206d49b6856f20210d4e400839e82a3054400940bb80121af436386e3001602ec292849f094a479c14285851f763db47d583038ade29e217bc2e12d1d02ee0058009017605a2161ce41053f44e43848ed082970b9c1bf9358817713cc36386e301e2577c12d964f01750446371868723925c7430540bb89e603c412d86c70d9600fc35e84ef0d62018c25685850d0a4a3c05d8f9d1d9638e47cc8f9b23ce224407f814a817702ec76a8ec51d9a3b1c767856f0b162a1205dc135017604447198f6d1ed603fc8f3814b87ea5112088c1111c9238d471f856f05c2162c55c4111826a57143b787710fba1ef432d8f7d1ef215bc45b40bb9f5a3ddc7d482e1013b162c5204063aace4f947d88ed11c823e747dd8f6d1ef60f24ae2870905c24fbc3b840098e5a13cc35e86cb09de1b1c35886e30016016424f84a5050a044400480bb03ea052c1c18063013a571414f81ff1b8e338c69a429f9be2338c6ad406380c607f41008d3b0606373205dc0e51ca20a7c05d83cb0586386468a889100090b0e1e580e502660014161429f81ca39442c2800b027e) (q (ReplayFast.packedGroup 6 0x5b2458f8c2a89031af4277800902921b8c1c48007289d11ce0258049008a374a238d5030416095c96f868688df095c158441ba1f2149c0e984ad00f651aa161c2c3257d0e5638a86e30ac21a1c0d1873721f2188cb064303ab8e4f4c1814207840e31c21a9c04b1b4502ee44880bb1c250c162a895332b590ace2ea94fb00f6490206bc389000e218496e409781d60e0c15580d101ae00ac04b83bd2e590a7e1c480070dc621841a982b30c150a0601b8039006a33da11ed0d30562193c39586ad09e900feb279129223900260048527007e05a20f8c00704d62e046358c79138630ea004c0090e6d07b6a71815c82a305444d385af1349070e1e288a0834b069483b8f1905c240320d2c1a51e160b7477841a585be0b8c801412f930e04bc4cb4155aa1a1534a7441518b6a26a2097c50f134502560858ae080b31594929403f80121cdc293803f00b2053ca36405980b204bc07381550012016439b90f90a4e00fc09793dd2bda12b4246840b009a023c57380950c520fd407387170e36002cb9f860907c2035415094c503d2161c43a9423034a070c474823d02a207b20e1c1cd053d06964a681f0825f00248cb809500b25a7400487370a4e43e438b803f0dc6002c37a81cd095a0194246848f2af62ef4205855107ea0f84b9f860b088a13d403d8cbf0b0e512c96b8304812b002402c87370a4e43e438b871b007e025404780e727ba57b431484ad091a102c0aa804d095a2b9c24683f500165cfc30483e101aa0a84a6281e90b0e21d4a1181c31c6e27547d58ed111ea3ec204ac00900b21c5c01f86e32d3a465c39b852721f21bd4256806501261234247957b177a102c2a883e109ea182c0368ae7034a0e5202cc00900160bf4140804d00b202a4058852507ea00fc00486e30e6e57b43148939095a0194201848d15ce19341f0840b0c165cfc04a81a5198e13d487585a700f604bca258305929a0a7e82890571cea55047a54281ad3a016401f80090e6e57b431483370a4a12b42468065127202a405786e309ea01b4573829f0a4a12b424680b10816019418280b1091a102c248852512721b8c00584f5050201ec8a794230baa191c87594c5197e4d642d34281816212342058525127202a405786e30e0613d40368ae705020a7e241864d2a92279c9fc428185025cfc4e38d97228a44fc14f40c381ca011c09980c2853f224414f440ba1a613d202cc00900b25d3c9ee440381ce023c90b93a687b312f408181e0879753144a19156872b3e047648f7313b238da0e1c1c31c6d0b2e02382ca853f1d3c38481011d65070e8a78ebf053d01660048737007e1b8c02c82c30c8e070a161c5d30b9a083cb49405980121cdc29393e300b20b0c182c7030609070e29390f900ca070a161c009007e4f8c02c86e30016271c8a783950c9a5b241614395983a1cdc29390f90387070c1b8c48d0959070ea0f8bbd0dea05aa02cc00900b25d3c0e142cd8c9a118422e83e90779070e46e82b12c7e0814327809105510166004974f00b1044602382cc80bf56bc22e83f280b31c5438c80f1090a2374869963f2e02084c102802b2c9e0eecaa984f4807f017c05880a90712001c37180590e2e58bc25087130d0e06a4004839d0e3600fc1cb841b081610442728111009a0a4c01980fd0712070c2a6854b25b653ec96b894d03e2532c73a41f181ca41820e1d3a72b6a070a088c05f00b20024b4e839d07120444258815d1a8a266c31b962a822313940e14063a84a193c40c4059807e017c0548411015e02c41ce84a1094a002438184e500161cdcaf6833700b213c48698063284a062c878950b03164e9c18240638712001c37187190e2a58bc34381a904725a0c0e140598712001c37184f50d5a282c0ef87192c5e30e4b418970807f1b8c1c4800709420164389868700be1c5cb1781a90836102c0548411015e02c41ce800900161cdcaf6833704720bf43718389000e1284389868718521c5c38d84e5007e01ec278956f0baa453c088854d2d3a4b6c14a92d700c6275452341118712070a01fc4f5007e152c2a384c9274e53ec08889c703e1044613b825b022203f41ca83711c250e5627a84b11122446c0868ed51d9e3b1c43887688527550c158405980be02c41c4800709421b8c00580591416077c38c962f063230e4b40897080b3017c1ce84a1094a002427a807b029e1754058839d001601ec0e9839700b107c677c8e36838705744c8869502ba24cc4cd4059825e01b403d80a9082202bc058873721a657b48a78337038650940c590f12a164e9c14987110c9e07c402c80628527509440c81f1138e291a0e1d14f0712001c37187190e2a58bc34381a904720a4c019829700c636dc07e8e3703864df43a74305938e0e5202fc0092e9e017a0efd5b50d5a50942ca84e280bf4f749f2805f094200240ef830501b203c4a0f84b1090248642be43058712001c37195e10af60bdc5de41df8012002c02f81df01e203649ee93e5094a1c0c1ca871b01e201dc1828d6b22361f7a1cac9eb2cc212020efc4a1094a077c39b42438712001c131826904aa160c12143719c76499471c82df12f10bde38886470c9a1c5ca118ccd09c50ace38893ea83bf43e41c480070dc602cc0b591592bc2009c04883370dea45f430587112b061a1a02fc0090016017c159403f83ea) (ReplayFast.packedGroup 6 0x1af4b41859100e2002c0b1815f00be0d041ae9669236607cca048265ad9206940dbceff047e39b202fc00902c60194ac8815f007e13bc1df8197090606a42c886bd0d8e01c40a686e300165a14165871902f206dc4a191992882189c9f5839b04a24444305835500bd06de005814d032e0efc0b1815f2d0a0b2c1a183252d06120c0c8838704ca498c5cf81b705ee5bc41368ae2870f0bdca15890685ef5644272829e8597120cb41872b1886063c2f785ff28120354137802b00fe080c0e2839f2d92069472f823f1c8a04d473f41a9807e1af4b4180090b2213bc363819700e2053437184e50016096c15882b72c9e5a1410594410352006caa4817918c20b345ac91e680375a14b4181970322002c241801b0686077ca09829fad922864581865910ba1f441ba84e1050b0ca452641df8a4a2ee200dc72b003606ee201818e835300fc35e968300120ac43638197056e082ca20814d04b6593c2c884ef00e21b8c0b1825f049a01940dd81a90c9a5524305817907c2479c16641a98012058c0329591032e5a0c0af82b104be0c94b4281910dc61394005848303be0d0c0d4841f27d609b615d805483bf5a0c50c815f02c6063c39581070bfa23620ddc03f0d8e00240cb814d04b6593c35e84ef08ce06ecaa48179059906ee233800902c6057c00581bb083e5b220ddc03f0d7a5a0c3638009032e053412d964f05625a142c8816300ca093412f815f064a0adc105944109de0644371800b27d60a7c15d96ed2e220d0c02a419b8b564e1202ac3750f9e1f3441e88470f821d0426a86bb0a8e144201fc0710e6e149c0cd848d0d5a554c02a8009032e01c40cd86ad2aa6053401f8c2d0e6e43e4b4082b1091a149c37187030016057c37a833705ee01943958a0b187205e430581df234e120c0dd41df85621c0c93f81bb87960ac44f5823d223604ec6898d9f1d6e338c9de403f8e6e066c24686ad00e2554c293803f00ab31b4af682e7095900fe0cd848d0d5a2be40048b9f03ea1cdc87c9681056201c4aa984b10a4e065c0a686e30e06002c0af86f5066e01942568a0b03be1c640bc8c390c1606ec01f934101fa120c1e582b1050a09b409689eb008a01520ddc1f505621c0c2ca927f24d20b9c8be81bb2346560c16580fd070e0f2e77f911b1cd90e1e158826d050b39d4a958f0284db0f4c09689eb1cf208f20cdd307001101c603888eb00e200240cd85270e6e13bc9af419b80e200240cd86c70b2246820cdc009029a01c40cc86e3222a507cabd84d30336515c03293eb0959066e39585f9100901c60278009029a1b8c005819702e605dc0ba942500e21b1c25092ab09ea007461692a90b9a21bc29384d3024656d40fa94050ad21584875890118da1a1c0af82c903365b247fd90451bc635347ea8279240108f68148f3f1bb24eec8134071801205dc0ba86e300e21af4b8885f923c9067613684e1136e40d2083cb03064a5b2432c88550e82138a038c00902ee05d439b90f9047a149c005806500e21cac356930680e305dc0ba9425009e053437185ff0e22193cb1e944d025212345058b9f2b0645e410b400980165e04004402d80662b9c1c34009801200b4475800b001200b4266810721fa0524161871300e21c6cae1872d033a1b8c2a682850ac24632142c00b03a243840a482c32b8e501402782850a4a0e56b6484ba85871b1c27a41a994322c0c32c88550e820c942714107801200b438984cd00e21c6c0d4872d11d613340a486e3001615340948493020e513425685f10c06240c292847d093a05941a0823b04de28ccb648c1118be2f64643855718910ad60b4816b015a0d02142c4ad02d205ac57380a7068106a6004802d099a43f2038c1490dc60e2400384f5289a1b1c872402d89020024005841b035200b40a486c729a6083c2ea9255091a0e52016c00b0012106c0d484810796593c01684ef058500b6004814902524c74004849301fa00b40058481083606a41e5964f0e2a1c64371817f00e211cc16184992b8e0a143008c5100f2119424194f9056a2f3473c8c66835305241c481a9000e13bc92a44bb8e5e3e2a250c6c71099106ea12848100120524371800b09420b0c27797110bf2463200fc01f1cda415425d8f4685871cdc161841a894300240a483890942001c2be812b09a220122bec4a50902162c1ce816902d615f40c6458b8712001c25084a509021b8c005816902d6098c0e8833b0e222e922bec26327b912062be8481228515f62be893900ca00240a486e3095a513493d457f82d209740b5457d8902002400581a9029213d42698389000e1b8ca2684a52b6a05a4201818d024915eea6587de8a3b482c1948b508a232b745698aeb29522b32187c5110a3a220443c884722020c3c2a3cadd296e293a28ed2612a8a2a1a28acb6316d22d7a288c9fb0b6a27fa0d4c389000e128425281490dc61c6438a92550d0e5134268915102fe0d74b7e816902d61cdc02c835505924f9437a81a908ba182cb1783f2890300240a486e309de1af4240971109d717e4a2744e39606138437892612ad110762928425083a02bc24144e194c62a3453b843914d913564fd926114011206363848109de00240a4800b0e32495434086012eca12b4292945529f2116cb648c49185630445ec8cd7199607fc00684bb8096128e09c89d6893b)))) (q (q (ReplayFast.packedGroup 6 0x9a412a80650c160fcc2488058804708ec000847d09e61a9400486e302d2127c25280590772070c61685a70046084c0dc8400804701f4ac285cf00460b245f341c3867611f40dc823b0d4a1b44157926d255e07d400fcf4d003e070c2518e7689431a9400493cf2e4613cc39285ef0bfe138c02694e90941138e00497230d4a1c942fc85ff0bde4f3c27986e309aa0004279815f094211f403782b705875b2483140ad867e5a1400080092e4611f42a284f30d4a1b8c03c806b032e02b415a849f058606140c1872101f62dac1aa82fb00b2097c1268a912cb50b0e06c80790476002437187250bde17fc2fc868709aa0604075826f2b060bec07e80bb0af60b0a270c5c900f91356a278186894301f427f8b7d04de083c36841df83be127c25290db0d0d077e03281de859f0b3c96f4235862e08dc11a8ae2893b25cc4b7897512da25ac240c5590d1a4c0436e875088730f848e14423a42e06221f3c3e70131106e616829901f50e1e1c382d4805b0f8c668802c879752fc7e84387968e0b6a04ac6830d0202521c2c98708d626221a9c287056d0cee0238352833f067c4d0430d84be458a165c3b51f9a07fc81542c39a4e38dc799935127790a9689e8c1f1cf22f1a14fd0f1127109ce109838284db50e465b426787c2580a132c5f10c0609ca129c99d133626444c4895302b9033657380cc839b16d42d78afe8177073405d41e384a24c420efd3eb083d06fe9a684f483770954b17824283531b8cb27923f2ea245220d2c62d0845066e109960e820f18d458e400980165e0400440cdaeae00ca050c14d00bd01c65408a5702ba29c494c8a6680bf0664077816e8013002402ac00b12e100962708611168627f44fb89f3087227d200dc3e325dd00260388009029a1b8c0058197003605ec38d87130e2e15342a582c3004a158c5a5964f247e4c1c2418b9f04b6080c89d92db077216442c2838500b25a1402a831f0bee107494f81ba80ab058c9134025801201c400d871b0e2e15342a5814d0586015402f8591004a033400580a1147a531408340a1801201c400d817b0e361c4c38b854d0a960534161805500be164401280cd032e1b8c005819b00a2442c0d29635054a078c1198ae700b2028401941a583e659a451e8a4d068a40bc4db938c8337002c10b8b9f11da041eb559286819b0024038801b0e361c5c2a685450a960534161805500be16440128197090605ec272800b04b60ac415c82a92c6a01bc10581e30bee08cc2c18ae7019a06945208a37147610e451c40cd8322002c06684ad0712041c5268345122e26fc4db8fc913ba04b4af9876f0f324db4803412d9e0e41c41719000820f22f45218a35147e2904194819a819b002c29296c8804b05ec0cb814d0016058c0af83412cd2009411881a9054900960cb848300160ac40f98025034a03340e8919904c903361588217118e2e7a012c00b004a4664b64402585623fd40cb84830016074410b8b9f025a329c01283f50b3a23146c54025804a0e7c44f890a80bf0024944801a80ab00240a6801b0a960b0c2a2854d0e2e1c4c38d817b032e01c40c886e309ca002c87c9685090606fc02a810702c202c4032805f019a5b240ef423984ce53da0efc29f1cda3bfc3af902280bf120c12d805e80ab057c02a41bf82f64cfc11381a984b653fa083c00b0906094c241800b04b60adc10581df00bf5b240d440558a9615341df819709061514b42817b0dc6058c02a805e819b250ca2081bf038a4facac282c880bf04b402f90551cda418477f90230792141a02fc12d267e08ec005810722223fd465380cd0eaa487c02f823884d74a1416442399bba410c9f48f42820f002c0ce92ef2d9101560b18065064a120c87c814d03221394005825b04ae093415494411432041c20f93eb057601520d4c1a51479015602f8054807f00fc50883451411017e4fc803f86960d1c51a401b8012065c03886e3001600fc36384ef0d7a1644b4181a900361934aa494a702f2017c2b18b4b2c9e2e7c0f2826b068209b4242852502de506c054823884db002c5a5864d08c22c241a080a1ad560282135c00b0012065c27786bd294e55240bc805f0d8e593c5a58b9f03ca5a0ca3c81d50c9a1644979826b02be02c49fe848508c109ae5a58563001255240bc8343294e1934b41819703221b8c005826b064a058c0ce8461090a1f2c3168ae30c160aec10c826d06ea1f3c3e687b10f820c34508863904f509b68de84d524c22f14527419d8bea599202fc6e318c20b345ac8484803700fc35e84ef0d8e1b8c005801b0c8e48fc8d983b9070a016200dc009007e065c24181a90d7a164427786c700e21c0c00583bf00be006c0ce81610806063c1ae82cb1e8e378c044826c85970b2c17bc9b715010b2e81c903b1e824eec6ed426d93d641747a390551dfe408c82f813b18b506760cb8483001606740bc825382de149425281bbad9204b4474419d8e5617fc18f872b0bfe17bc0cb84830dc61394005816f0a36149424f84a50b020cecb64819c8037017c01f84ef001206a435e96830b221b1c038819109ca002cb4281bb06861c6400d851b0a4a12944a1829e803756440b780b100ca029c371801b04ce094c30592fd07e61244256401b8b2213bc2729441003506ee39585ef0bfe06ec138405f801200fc0cb84830352) (q (ReplayFast.packedGroup 6 0x48dc98384f502d605a40a480b1030e007c0aa41a98c5a09c20cad32b2dd900fe2a680050a4a002400081950352120c35293cf09e648dc0b5816f1af205dc0be80e90bfa191c9a991c3007e1b342f285ce807f4124837903f0a3a00fa0d4c0af032e05b20cac4f30d4a15340ca84830a4a48dc03281a902fa0d740e1c16901620d020d4c525279e1b8c392940902be055426a41958a4a02bc0cb81688223560c1a080fb8c5a08a413740cb8bde5c1a050c2e305c241e2038cf1b1de60b747874021ad4e0572002c0a10042146c00080050012470429580708043028428d80cb0aa2193435280092dae001407d8167093e143400091c10dc6008402684532a1a023c9ee829719864c7404a868705761272010c0a10a36032c2a8800501f6059c9e684f30d4a127c00080090dc609b434393d701e213fc074806f00420be40f540cb8142001407d8167279a13cc352800100125c8c9e780e9019503ee05084a502c24fc427986a50002002407d95ab21aa01e493686cd049503ee05093f102c21a9425280092e46065c0bb817b1bae4f3c07d8f29216a42fc6ba8ea720c60f0c4be870903ea0ada07dc0012d910286002816b01424c1a05dd3a91af50286002816b000a02ec05040e981e245c403784fe8197002416140bb8d4a0024b918005279e05ac27980010133065c03684ff00de0ada036c47d0585008e1469116803f4d541a040058132001400f80090176008c28d80e90c9a5084a0f86e3081653ac12f96d70cea070a011c0bb013200140b1801f094a127cace86e30002059498e80230566508c3558471261a102a011c1b900da5084a0f8009081606fc011823b128609dc1e082af129a432c45893b111f901b603684f48177001404c801f094a5674004854d02c602ec0658185001247cc000840b12862534b6490ca8177151455f9423017647cc1af95548197508420581bf04be0934327835f055206a40c381ef0292570a05dc54d094a127ca1086e30566508c2c391f30c8e1aac88e96c103460d741358110800b02642938009003e0264a10959d094a127ca0f80010a36058c0b280cb056a4c742a895330c9a115405d9423000902ee8f986ab223a169c1898299294644a2002d16901760e0463d86e3048648fc0ca871f0d0e04442c282cb02a203ec6bf800521790ad6a108009030a090e7ca8f4d070245a4b3087de819702640b1801f2b3a059400084a5093e0ad498e8009070250848b480cb284647cc88e83130485032e05d83811f2a23a481683b501950ad600f90fd0132058c00f959d02ca0e040008009030e0d74121c3410476100204cc01f01324c1c0f1d42102d215fc46e41c388a6251204cc01f01324c1c49c86ab0e3a1b8ca11816904864f740e1409983c6007ca0f80092b5602642a080e927ad026600f81e3283e0024ad5816900ca1b8c2a8809927ad078e00493cf03c605a40aa81c283c7007c983411183c64b7a056d73d20dd02669ee950d04d2089c22c40238dc60ae415b825f049a193c04c931d012a182a00fc6a5001213cc00f8023015a58c4b6b800102222f8c15891a506824abc29386d12caa05a20dbc20f25bd044600086a5003e002405696312dae008c371811127ba567c0b4849f0a4e0d0418985da82230004352801f001202b4b1896d700461b8c08881b7093e149c0538686836f1a9400496312dae10a40db81c380124f5a0dbc0010d4a1b8c2c8815f2b560d0407b831327d606dc6a88de7113e4ea20dbc1b71a9a227c9d48de2836f37b41be8d56830703ac27f41118d061a04136848527c65c0c03586d1293e2daa074d3a70aa2146c0b480e9060902b6004801f0aa22a9c01186a50002146c74380650bfa21a439280a786260d02011c01f09e61a9400486e300020cd405396310c9a5b5c056825f04ba43548f38169094a008c1368a91009a03ac5c440ad8d4a007c00480a72c620cfc00086e30222143424f84a5015a31ec34388f105764c3424e40fb9e523a9c0ca870881a73ca47538e811ae902b60888165003e029c05686a5001258c4b6b864d047613cc98e8183044e0a8c069848501b21002069c0fb0836034a0c1c01f066a1a9400480a72c624bea088c01f014e02b435280092c625b5c326833f066a000427986e300ca0ad40b4826904aa11641b09277054601f410480d395821b42056c6a5001258c4b6b8335000213cc0af95ab00f203dc07483610c9a1a9411382a324da0bec8a59597033a455c5e59110814f000400f84f30d4a1b8c2a8848f0a3612b4743806527d60fc41f780a721aa15fa053c6a500120cfc19a80a7056a034c9eb40a782be56ac0ce95792ac21b42011c24d04ae182c986844f06c24abc1558287084e1b4200fc6a500124f3c011801f02fa061415893d6803f008c00080092e461a949e784f30dc61c942fc80a7015a01340bd94e9030201f427f816903ea127c252868708fa00248f983bf22f2044400f86cd0729007e23e8381003e3e52056c00900461a9439285f9000213cc37184d50d4a1c942f790e72e4611f49e78177068259a44a896c9056206dc77f904505c63fea053c6a500121c942ff85ef23e600049e79723032e01e487384f3068249b4b34917b058e4f2cb068129094a061ca748168804700042a286a500125c8c3719685015a12840be818503061c840118165014e) (ReplayFast.packedGroup 6 0xbf20efc4cb09a6062200fc01f02be0d946d4801f02be007c9f1836527b60fd49f283170892077a18bc01f27c60d949f293db0a920fd40c484d103bf3e540f58316838b17ec3028464822317cc3028424803f05a41b2840b06ca05a408893f1003e134483583c120c60ffc6ab401f89e20d940b4811109de4fc48358e77003e446c794411182d20d94205836502d248dc201841b0032107c9cd942b00ca0f9c1ca94b3031e134c268812303be0714088802c872b0d940b484b102ea0e5220dc3f5099205ec1e0440386ca05a4201840b82f205cc3a34403a3ee10a41fa84fa8803152c8e643f39f2a355c73b84751e990fc62a4845d09a206221f7c6ad2d2106360c384cd0319016626980588783418c66e84fa876b412478282df20590e56782952b1ced0e1e30085f908c10df62a4845c86cb13bc1b0c0090e690d56316819d08490cee0448bea862f3d3473b90592a82414a18acdc3275234ca187c0e52995007e73b8f4d1aae007c9de83ff03ef038c0fb43059ec23abc84490c30276550418293e5217508d611a917a860b38349d48d7c817702ec70542f99d4e42a4842875f1e510736ab9837f127100160e68004853f46048c4877c84a70b9c2e390f083c715942b186010bf25caa0e9c2ad055601f20e2c39727d60b14163831707ce00ca0dfd47903e60b041694025841600920ddcc0b2b5905560e29440812f516432c4025870e074a002cb051601000600290fd0001001600081490012001437186a509d64a8a000c1bb0a4a05540008009000a4bc404b82f9004a06ec000815505960024002830525e20efc28684e508160c3c130825d0df506ee0df815505f2078a0aac2f9001200940aa8165037e06ea0aac2f900020094004800525e2507c0aa912104a60a7c2088938853f0a7ca85425385f2009400081552b3a001400491210cee140c97882cd27ba41ac37f812e82ab0be4000831500120014978815509ca4664129431585f2507c23f800100120e14831430f814a0c5217cc2f90012001489b93db00490be60048005226e0094352840325e20efc0009137014a2622165c41508f906fe0008025019b03bcad540a59932464c871406d94c629745308a37291a27ca000c02500120014a05806d000259bc0524001837e000417e40a5801203341b280cd00da0024002940b004a1b8c0c4818b009a53a4047835d012a19341f080a5246e00041a041bf804a03340028009281644dca74818881d3037c6f640cda60e00140048025029a502c352847701d24dca036c009000a502c012806d059603340b281bf037757241b240cd859601b400480052816009497886e300ca507c17c94e9011e4f74890864d02d612e433c867712720954228810b019a06ea17cc00503120b2e983806d80121a942798005281600940748001000a002489b806c84d7038404f40a78a2a18441874025804a149417c40258596029c004800525e2009404bd58f23ce0b3414682b1269a025a012c009000a029c165802525e20be4ace84a5284609ac205430580464a7488b426b928609aa165c0252b3a0b2c0048304862b263c4c6919113150c4e071906285931c2473c8f0e85330b2439340a7804a0024002940b037e009400480a70596000414c430587023e5473b96611e99029e00082f90a4e00140048025260e502ca0f81bf090a0e046ab8e771e9a3e5409c8101014d0be60b482cb804a4c1a164c7290cf24d12161c61120665d8215ac40d02e107ae09c813f1d09029e04194e5032608ec3c480a7068102669269370804b001400492a3226e009404c852503d614f2159c079280a065204cc009000a4bc435291372546009437180990bfa17bc292841d2dda0e74abc93cb0da107aea0480f72dd902662fc93eb03d5009600086e3000a002495185f90d4a009424f86870bfa142c04c82b302ce4cb418992a50d4a1252159c025000a002495185f9013217fc2f792f10d4a1b8c0b1849f0d0e129427995ab21aa01e4138926d25be161c2e74099804a1b8c0028009254617e4352849f0d0e44dc279932d06ba513c1aa80990312108c075806c813313cc3528005001244dc9528098804b00040028009265a4a8c2f786f92b220d0c952913725e213940b4816f03220c94b648024855f072c305429985fa0d92135c94d070a432a125c94d1f8d03362e994fb109a01bc10481ab0199090e06e80e119dd07be5168a210a1e28520f5c687093e032a069ce071aea020406941558ba6083caca40a7860e496a052c62d04aa182a00fc13102763c3a002c005014e02bc05880010a4a475400f85510c9a002491b86e32b5602949f2816b127207bcb6b40a58012001491b801f0a4a029c05891d50aa210e40528005003e029c05881eb081602bcad5800926aa05549eb41eb803e00148ea80090d4a5b5c05380af0162000429285510c9a48dc3718e9b03d605ac0f7c34100ca0c54a0d41eb803e0014053800923aa02c42928551246e10e40f5815524be02920f5c00523aa007c2a886a5014e02bc0048e9b09e60f84326845f00a613fc9eb40a7800a14945158001000a475400f8551001248dc37186a52dae14941f0816902de56ac23d92ef014e077a0e1c6830d022daa0d2c62d034a1294210401f800a002491b85250002007c0be835d007f070c0b5401f8002001401f80090a4a))) (q (ReplayFast.packedGroup 6 0x30c45ed8c1319aa0ff423a4023868e1aea00cc61713bd001600285f10032008c19e8027005a0d84873402da1f2434c39692af1521009e00280230be213bc39a90e6804700142b0856309de1cdc4a696ca8043082c167401fa4f2550a002c019000a0cfc2778361246e149c962848d095a0e7ca6782b105ce522c19e90d3066e1b8402c828e803701340c14005800a0152009ce93201e41e47f385571ea5001600280190026033c07582b7040a469c15883350426006cada8cc909de0554010401b8032001400980cf09de1cdc94183da802700142a4801f06fa13440c78005003e0df41db84d100a600641f880f5029a2e7400e84ef00161cdc0838f2f02aa2532002c4ef0e6e007c00c80050996006c009804d0046478c0a887250052009c2aa802b8a3606ea009c019003e001400d84cd09de13c4246800b0e6e004c1c28f2922363a9a009c0a707ca14942aa801302d1006e26484cb099a13bc278801900161cdc00d804d01d60614139838302f6096c2d2820b005600b42bf9652805b12947978585129900ae292857f02d200fc15880a90ae259a4016401b8992132c26684ef09e2006400591d90e6e006c015817d021500ae27787370032002c0c38107047609740dc96c901a5006e00587370a4a006c07a815f04b651c422c8f2f0b4a253200dc525030e15fc083400580aa13bc278801900161cdc246801f00361ab420096812d4a0fcc2fe846f0562315c8b681a52882296c00280eb01aa05fc0158766800b00648b68737014a13442ca818902c618ac0028f2e8037007c00d84ef09e2006400591d90e6e0634036817302f2042eb6482f880db006400584ef0e6e13c403684d30d5e063c8b681071e5e095ca20894c80db13c400c800b091a2be40368195031d041e08582b080db00640c6848d15f22d5c105801d09e203d412d84ef00161cdc2688175014a169408381ab02aa074c03641ab8e6e029419282b1068208c415485ef0b0625340ae897714c5063600584ef0e6e00640c681ab02d20974047963e835700640ef84f10706082c075825b04e613bc00591d9094a16140d541df89a6077a0d5c0190356077e0c590f707b506ae268817f0b4a092cb648b66831b13c4246818d03be2be40cac3db03a6042e1ac834080371494b7e800b09e21234277801f00320c9414180f502be096c0ca841f285651c41cb94cf050201341c1817302f2082c1488679021608d40d5801a8523168c3b3428189de00642789471299e1cdc14084d30d5e0a3e4a68f2e8503007c29284ef0032533c20f839700161cdc2d183bb05010a0e277873709e2300414180eb04e60e0c12d9199051e1abcb7b85a329d20aca147c1071372433c7b1897721a213e459b428383121344140c0a514b505461489116814f053486a4021945e2534856401f803250048f383e1003e18a401095b5246e13bc39a40218dc20084141828f0c15007e14080192802029cada8733003e479c07c84ef09e2096c8d3815085030064a0080a7003e479c1f08549031e112422680cf0562554c339830c814f0064a00842923ce0fd414080a700f6434c9a694ed04ba4cf45cd93a917850a060048732814f0064a0091e701f20d4c8d3801f014e13bc0a8d16d233205420f5c6112066280a053c01928024a0c07c8353234e0d0c8f38467064a029c0c8816309de123496c84531e5e145430883750f9e1f3442387410cb25514930863516c9029e00c94010a9203e48f3852503120a34aaa8c572352225200fc01923ce50041f084cd09a2007c3708629067e0ac4149910280430cfc158401f8032500426884cd23ce0f84053801f0562440c00583411e4a0c8a00fc0a728ca00648f3940106ce56d43998149009e258c26984d1298603e412d8b830476097c058824d08e2553c00f84ef004102ee29291e6814f131c00c91e728020f84266850b06ce56d43998149009e258c10584d309a2530c07c825b17062e2421483f508ce0c9440f82b1047602c419c833503d6058c0b980bb060a119400f863109de43ac28a80a7058613e43448a7483d700648f3940107c21344266881f05620cd412680b104be08ec1b395b50e6605240278963041607d407c825b17062e2421483f508e2553c239801f062a117c14081eb07921d7451780e11ac911c65c48c37197a32421b3c4d1099a00648f3940107c2125415883670dc64a0c38c830c86cf1254158833508e20d9a24ac28d220511c640f83dba36e0d8a00cc01902c611c400c816507b50fce2a592f087b73e541f98f4d1cee0f6cb3043f387ea0fca248c37b07860eaa23bd1470672455a238c4ef0ada0062230c1ff04023fd48ab8fcc88bf35bc9d48e0083b7076cb654453891a4fc496c845288b35024a3885d50b9a08242d343658896234200cc36508b21334836906b098e00642828f4d09f2265a00dc01b0681116627783651e0a13c488d8e7682a3054479744538b9a1754a028209234d114606e8192889f18d4387443982f22e8a213c525172506fe98d81be86a708141a944238c2e4e1220ec14117ad0fde30983f6870f0114457426d84da0e1a20dc20f1929102e1068bfe880b172c0aa419f8406067a201c54512790f063098404872b1524b0442458bc609121c7c0e1071d0c5e1a59758807b2c542358afc803f383c6bf803d0f410066277801f0032) (q (ReplayFast.packedGroup 6 0x9c401682d503a2010c36381f08087001c0b0802d0c0617c4138868305aa31ac37d82f6805b180c2f882710d961b3425c80ba801f19d433d800e804f0034032400f82f605dc0e1400d82c6001e01380a3002a04ac363800d00a20254029802d000e00ec021804f001e0b7c3a4876b00a6014402786830ac2158c5f882d7118e235446b840717d232245fd8bdc812b025410081fb18a5025664481f918c50036006816b004e02548f385290146009c5f8801502561b1c006809523ce105418183f52efa2fc4132868305ae001c17b8bd3195e11d45c383cf28750256032818f0a52063c0518027001a005409586c7000e0e2430085f108422fc434182d70c065df4427809505ee5d946048c2317a632046578ca108ea131c1fc418f8146009c5f8800d0d060b5c00a81e321f20ac40da828d04da5b2458f818e83c7005409580070712028c013952d17e21a0c16b8733000229f20dac671184a307c1b58c22812b02a404a412b804e2a44051c5670146003401385610d060b649b581668177001c2b08cb319be2e644e18c4e8147009c00a814f255d009e00a8c7b001a1b2cb3d400d80ca003405d85630aca005400684ef077a17e430080270a4a5152013c16518f60054363800d09de09d433a867b004e0d94279852508fa08e42a6812b0385009e2b18565077a009c253831b005a17e43018561014611dc15181e3256606d20f1c5f90c06158423b82a30636159c0e88335036b11641b18c6e814712ac003803b0d06158416b81b5183a133c3ae4027a77e112c28f854e801b09d400a8007071219d42fc86010be2158c2b3856505a213bc1de802717e2135400081652e7e0034395885f0995003600383890c0217c416880150cea09d436886f7004e2fc434182d709aa13bc000973f02ca158c2b283bd098e17e4301871b098a45ec48d823b09e6074c44e81f307e6063c00684cf0145063e34182d707e1028e003838929f21ac401d87492426028c5bd818f172d009e2b18565002a19d413a82d10da213bc1de86f7000e0e24a7c86010ac217c425581652e7e135400084e308ee314445982a103c62f3401382a51822300c6078b1918290a9600383890202128c15242a1802a00042fc86030d061c6c8bd82a103e60fcc63784bb06ae0d1c51441f3a63a07ca271c27509aa005427780010d060b5c53e44d585a219d413a85df0da1133e09c813f179d0b4616885610ac61282168c275002a1b1c16885630aca13bc1de84c7000e30d466c8c4f17be305c64681fd07f3462caf842d1802a1b1c63d4275802a1b34168814f0d9619d42b1856504ea5324277924b077a2b1c01684d507f2013c00784cf1869135692584ab183a133e5ef84a3182d09d600a86cd05a21b2c2b1856509de0ef456381652992492c13a44cb800e0e242b0856315ee2d245a0977918ca15bc1fe8b9684eb001c01d8c3519b22f7c60b8b99027209d2263c4a7171622ca262c6030d060d04b50873287e35b24615430384ca001c2b083f085a3001c1c486750d0219ec2b0820d05a20c0a051c0072a0a028c60844b9800e0e242f88567041a56ca255c00d1839129e02580451769128610785ce87e330646118b79138630ca11cc06b0909024e11c809285bf0b7c60f813517c90b7e099813f17d907ce55885630ace07cc2508b6080e301c416f83f089432ac44b48982893f112c94a449d81ee449a050d00f01423c6a24ad4a302490016002800088e715bc5a043f185c64012096c473025a3c441709006852314e41f888248487090c1488d3288eb08040ff8fdc88e704b416f82dd1dd509a61fe87fe84ab0954134860a88e310cc9bf42fb86ae0d2401e412182420bea237c4cf09891186270962288bf2abc55888b9155911661a496ae88af54b42ca88a888a728e41788a6a889b0514a2742afa90a083c31282ae88031514a058b210e6d0fce2a68cc92b1d0fc63b2959a84c70e74875826304cd0f9e2e486d487cb08f4811434b8b5e0bc41a5858f0cca47b21edc34f26f245848ba43bb8d1229aa1cfc68922090e2e295922a870b187c883437d843e088c4d84367a902196404d83d721550d869a68b8283cb1a9c2e481e52ac90d4ea2786770955079e0f385c92c45051e0a3944e867f1f1401141e98c9607a42d342d3835a0b4a15ec2bd05e22eba191c6492c450c5633c86d2861b0f7c8b791b8860b426c78b84b5213d0be6344815c85cb16bc4bb42cf8d1a29e2161c52d161d0ace34086750565069e0d3895085671a0c22b42a98cf21b420d5c519035506d60da8461205504760ae894d02390a9e1de90f124490a4e06d82a68523090c06d8dc2851f0b9c0aa8a3080ef01dc2414283864e5412119c23307cd021ea62808685031844997425d82020e2c9de4029a18e096401495dc84970b7c4af423595ce4c5c0194229a4424dfa0efc9d11392278a0ddc6170d1a15e20dcc8a515b9009612c8024836319dc25341ab85ca56b2043c1cb0545021604380851091006630f80188127182c0499740834b184431a90e8807b00f45aa41958cee1b3a0c7c1ff0b850636114803283074d349574151a3361bb2085c00b13c5041e1a68a9681ab002c56f40d389f23d42053c54b270e1caa052cb5515be06c4558406d8e6e5d6a02ccadf06922d5202ac0f3203900b600383cf0786333a013c007172a) (ReplayFast.packedGroup 6 0x46e0bf9336822b045483583f520b2030463e8f05026a046c7ca8f4d0206065c83684bd18b61d5c46580111aae03940f090630852062a0cbc0c105d63e547a681971bda06be0c29336832f3c1406e92191e0a040c02581f5052e1da473b921f05920e8c9bf411b9e9a046c6f68f05022a41ac1fa90590182040c044812702fa4124125877724261e0ca9884070946355a093cded011203047828135032d046e0608f05026a045483583f520b20bac0bd817920da0ed47a684bd0206046c3bb877f0f061f240d79063024e355c9f290532a8239da093cf4d0106049a0d7c20d2999045682c804b018207d40d78d57006a09947ca805d1e0a04d408a906306260f148ad873f0ef6487c7a693e9020637b412581792091045606082651f2a01747828135035e355c1fa9059081a414c1e1837b1e9a040c08a80db1bda05e4824824b255a1dda132c1af1aae0fd482c80c103ea04fc070826520c6103448f905284cb416402583c5071e3d320d7c3f520b2030420a841920c6414c13281af1f29099682c837b018201747828135041a0454074817b20da0f647a6420da0b23374217817b20d906be09f80e5022b07d448f40c1a05a04547ca826520c6039410a80c1035e08347ed803900f201ec5608fff009207d4237964c84cb03049ed902d041a085406093e5015a414c0d7906f00f201ec5608fff085212141fa826520b20dec968955684cb40b410a80c1041a01e408a8f95035e3f6c01c807b15823ffc02481f5089237b406e846f0eb906be83783d3079e068683193e520a5030681681151f2a355c070820d1fb600e403c807b15823ffc024821520de07d40d09067035e0f3c0609052835f07d4816807900f62b047ff8049041a3f6c01c81151f2a355c070875d08de3e520d0c14107aa1d7208ac13b00ba3c1403c807b15823ffc7a681af02be058c73b8d5720d604c4041826520da068427c8ded02b205e43c290490ef20452132c05d1e0a05ec0be8ded2092036c1fc41af9e9a0174782820d1fb601e403d8ac11ffe39dc31e84c3047e57140b082e30ed241ac824878102fa05e48368ded09f20cea0ccc52d2b35065e62d906c8277017478280ff1ced049e7a6906d09f2056202ecf4d028a320c02e81750b76518c83181971cee31f4aeb8265205a04ec6f680ef1aae020406c8037020206649d68277097e1d64ac481272b462fe483583f520a608ec0b184c32a26106c3b5906f092a06ba25fce7718fa01740ba95d704ca40b409d9432833339dc63e805d02ea575c132902d027650cc3b141979bda10a42198cdd20da047c26b8b1080bb320c6f68e77209206640bb8f4d20da04040448197034240fc18481570f0a1e1c3b6876500ba10a421984838906418a02ed37f00ba4ef20cccc831bda41240a28c7d024a0664a31935f1e9a03f406c80ef20c6355c25f906d09b206d225fc089086621f49bf906b0ec2058c3c18701207d06867a680890202065c0af81631aae41ac06d887d09f2418c0ac87870eca1d6c0d0953108520fd423f44b981ba08a422844ab9e9a040481f8d5728661d643c28282894f058c81f44a382be40fa147c253051d0a769e29588852f571473b418b83160624a748297053a02ea24cc44525b511d678284b52db911c607280dd20c633046f6446f827239da232c0e908e1116e0c882132769109e19a944704560cd40588427273911365218a3f148a249c52044398c9e1c92030c78909ce01840c94421a3f21412203c3090fed0a0e1418bfc822b040c171811487f30b8c565955c87e301f410a91ca87b706d48a843858db20e120fdc48d03f50ef600589f886d711948e7845a81330d1c04c802285670fdc15941f38d5207ca1b2d10121b20ca4298866a867f0ca41118bbf0cc21994498833e86a7529c1ae8679066e0c72190c00b14f10c6e00589bc8607002c52d42e58d1a5d8216fc52711f50b5e31982e485a30cdc43642b995ee0ade0058a56856718d430a8327043e009c984892f06e619641ba81fd07a604fc1c742af8d52070a0a9c153299508b6b4695b507790636116818c8173037c21880b8802b0e9400a41078692041a152c2190bfe18248d88fce854752c454b4007800e0aba150c00708dd095600382548517001c2264147800e051a13ac00706a5024e003809280ab001c02a414b800e052a138c007289d09b6003828a84cb001c3d34239800e237a0fdc007141507ce003965883e3001c99e41e7800e4c120f1c0072a9d076e003954283a3001c24c41c3800e4b3a0dac0072899063e00393588257001c9f540bb800e4fe2053c0070c15028e0038686812b0394b10408d8bce1bca032c69300c9007e00380eb003d01ae15895ff0305019631996e2809f1a648bf40438c860f6a016c6ad014d003e31c800e804f0c9c5e440218c96079a00bc2570041005629684be801f0d1c8b3400780ca003c0039142801f001c0ed400d81f22e22003c065002a003c0298051009e001c34185610ac6003436586c702c60b5493188d511ae231c046801717d1003600680150c061a0c0038321005a0584007806b009a01bc15b82b917322f0413b823b0f41003e03280272efa001c00a814d0cea17e43418161005a010c16a951721aa10e400782b30e56149c17b8cab09de306a021c85b000d00b600381610c061a0c2b085f10ace))))) (q (q (q (ReplayFast.packedGroup 6 0x40b4af8876f0eb61da43c0813b06260a0a037c0511f2a0184835816102c6017478280411cee04c488980d9095501860288f95029a0104030946320c50186020889b00a23e540a6805d1e0a0184816806f00f603bc73b89d912e23ffc16d83f105aa4444101915d0cf228c42d0407ba07e119c28680411aae0ffc4c3942b24ce06a44d18961065625c4989898080df119c0288f9500ba3c140af8f4d1aae020c18983ff013e1d643b6829680c301447ca805d1e0a0104030815f2b3e355c73b813b1bda04c414e40618a1a01447ca804102de03bc88940519e9a0104237819118fa014407280e101ba418c6ab8ded250257649d393e5279a05ac12a844920a639dc9ee905907ea5502028d6611ced01363bf877510260182020cf4d00f637b40619063009a3e540378d5700a2484c020906701823c1445183f52782416425b836880df01bc061906280df01ec6f6806f0962010483380c11e0a12d483684b720b2549c82980510fb24f0493783f506f20e32037c06f0efe204c0209067009a3e540608f0502663d3448c906327ca414c1e684e680df03040568f0480a303047828777015a1ddc074904901823c1402882e31ffe01bc3c5804120ce01347ca813300f637b463e84b5096e41b482c845529d20a5414d811317e6418a089c0bb278101460268f9501823c140288f4c81d3010483380c11e0a01ec6f6804d1f2a06147a6841d20d901be0268f951aae03843c580c12bea3c12020c0c11e0a01ec6f6806f0186418c660814f1cee40b40748041209218fc433818520b212f483640e99cee01347ca87770ed6558c7a640c381823c1473b80ff009a0c3c7ca40c19cee01ec6f6817f209201347ca80c101ca03848318d5727ca030c1b6903f02ca12ba061c04d1f2a01bc0a48470818303040268f950272064a060c04d1f2a3d343dc878a80f73d340268f951cee04e4477807a817f1d8c3b6956280f701340898f9480a71e24228405182664e0a026c05d1e0a0134836817d209201447ff82e300a61d8c3bc95111ced014e026906d02f63d340be904900a23ffc6f682790112548c05f80d901d210a4241405180a2014a03ccded085211149bf80e920c5014e0378b9e809b01bc03c9067029a014c6f6804d1881014e02e8f0500de01ec25e905900a62e7a03dc06f173e01747828f4d00a6416421b807b0ef602b64338e7680f71d943f3959b27d2186c0d08d5680f33d3402e8f05096a040c3c8811b0eed01be7a68115018602b406081271e0a0bac03d807900de39dc88d852509de073415384e10da1049e0618115015a01ec63e84d1222a14940e68270822b03041759067022a3c14093811b0f15049e02e8f95032e239a08ad0670236030408a8f950206011c0a181f50eee1074125895f20da412417081851ffe37b4104820301ba41bc7ed83d500721d2208ac1030286046c3bb8117049612d408a411b8ed6481c73b411582364122061c0c1022a3e5409f80c31aae03840c9878b0ed6044eab18e768187030c06081151f2a04fc05682eb03ea044c924906301ca2fcc3c781af09b6514c82982e725b6165493a84c90b8e4a440ae41139f2a10a4222845520c637b44e3822917e5030e06081151f2a04fc056906d01863c14106906b09f2044c0938429097237b49ee817f019e4384824958f145d049e490892515e207d49248b0b20c611b4234875c82275b0c21040c3822a3e5405681f500f601e4089818927824f7483180e52432030c258828f20a50456060805d02763c1408a8ded02f2412412587770ed6062a08ac0c100ba3c1409a813b05d607d403c8089022a355c093906d02fa41241da824b05261ddc3bd8429242615ac23f953108d2418a093c05d1e0a39dc04481352be21da4a95825d243e066208ac05d1e0a04d4175816120d639dc11f825d076a13e408d40ad818241647a680ad1f2a0174782810303c21ddc3c181151aae049c0bd817d1bda4124044815f080e40fa093d0591e9a02b47ca80c100ba3c1408181e1022a355c0b0906b0eee1e0c83684f9024e05e4824815f02b60c2481f4115818241640568f951e9a01747828135022a41b4132818120d509960418c5a822b030482c80ad1f2a3d3402e8f05020607843bd8765022a05ec6f680db26fe4fa4214957720c506067a68083006a030482c80ad1f2a0174782810303c21dec3bb8783026a060406d8ded02f2412420384a68303012c0fa818122b5078602e8f05026a092c08b9049097a046e0be906c815b07d406090591e9a02b46ab811b009606040708035027e456c3b7818babe239da08dc0ad1aae038401a80c1027e3d3408a905903ea01e4835811b1bda0994831847f08524dfc3b1940308b641ba08dc0ad1aae3d3404180c1027e416408d8f0518b60dbc83681852091046e060819105d6046a056c19101820bac0568f050316030409f8f4d20b20374132906327ca0784829426597e648849f441e1818204fc0fa81e0841b064417582f4815b03047a69059027e07d473b80372ac608fc3b782e10fba244c7ff90630412080c9f280ad116e414a0c0c3c70786419c2529052822b416408a8f4d00ba3e54060813f07ea0bac0fa819700ba3e543ab81931aae1e243c7921f0fd2078482993e520c64fa4abe8ded030241b20f0c04b00760f0c3ae419780ba3e5406e818b9bda) (ReplayFast.packedGroup 6 0x15742ac863a840b156c2ac86b304020f542e041c38aba15641c84197840a0602087c4d11936012c02b80d5079213a206ac55d0ab612c42688c9b07920eaa05bc55d0ab20e4c20783f527e2327a02dc36f1925015e02b8c2102722f4202bcc0717a204c45f7813d1946040402d805716da157c2ae80c302e62eb404487390ed2043a00fd3bf093e112c209801e807b43e406a80b7161e2bdc53e803d032e070c3468b40807b02dc53e833921f211f4399803c832f5a042008b25252e2cca05bc2b725ce035405b8303055618dc23581eb0a1a07ec2bf40d5a1f2065c5a9403da5ce43e401e9099016e2bec5a98b5b1626199c31a885321b2525c55a40b7a1f25ab419480d4807b09dc11d8357007a0becb6796eb05020ca43df908d044a0a1c146900b1bea1e8406f8d61016e09643b18fe50f2e4db213dc2b12e4e0814a7f427581ca10bc00142678692087c19396bc84cb1ccc031425d8e7a543a12ac3372bd9062618c8188847b0514a3141c78b96071c2c142358e5a1bf2106c3250b2d02661db809881d3052410640c5818a03a2119c0c5084d01e6062807880570314015418d818a0632006c0c5001908a60628460844703141b041d3818a074a106c0c512c502ae06280aa8413031424b401d818a0072101c0c5165d07ee0628b9e83c3031459a41c9818a126a0e2c0c50a7d070e06281c8837f03149e341b1818a2e0a0d7c0c512b506a60628b76834303145034199818a4e3a0c4c0c516dd06060628b5682db031442d413b818a0f8a09bc0c515cd00ce062803280fb031403e40978c6a025a013c629004d046635286ce822742a421890a4818f151403740c5927e002c46740b5967a01ba04cd341234e082435786492cce123430c814900fa026422e80c5018e24d204cc48d0c3205249a086af0c92599c8d3820900fa11ec6609455038a0fa41f680c3014606d40c48033058a0e52031c2b100810156031809300aa4bfc53e406586a6024a031c0630126026402a835315be0c9c4f1406380ca5a6c355806323ce046204cc055016a02644f2968c81330ac405a809300aa02641a98add141e0764528833d030102d604c83450a9a024c3fa805502ba0df4178964a80cb153404987f500aa026432686e32d021ab4b4f815d00ca43bc02a95b506861934b4f968101321b8c5078ad7139a2b1410d86dd07ba18840fd848d233e044c56e406585e247444d887b713da070c246811280c715341af80cf00c65accb6c40558a9a024c02a92832d020ac4326969f21de56d43fa86e3091a07ec089815d091a1ab438180090a4e002c26f84dd05fa07b40d083a12c6e019459840558126149c2a68137016a4c0c04980552d1a0d7c3fa87032db60bf415881ed07c902d609b809300aa5a341af82b10a9a000405a87f527ba05e40bf813b02da0cf417e81ed2052408c8128ef517523cfa09bc54d016a0154049848501ee1fd4b1d80d92d1a0d7c158800b03da398c8a98f8080ab02d4326805506be04648f38c5c8233033c2a682cc80ab0464326854d016a000402a81370276002c0d881a92a910466326854d016a024c0008055026e0d4c15887f501321b8c98a815d001609d417e81ed2052409480f8ef5079a046202ac0930002153409d87f50c9a10a437187030bea18241f696db03320154220844305fa0ac40f69029204a37646a1902109660a420ccc09302765b6c0cc81a98a9a024c3fa82fd00020d4c09d82b101321c0c0ae81ed2052408c81283d103423bd408cc4b502322c8c50f8311159d06860bf823c833300042a6813b281a552209dc527012504de878836a816b024c05a86ad0002148ca0640b5813202d432680930c521b8c1f080a70a9a46ccaa4969b068604ec09b91d125fe27c209dc54d2a920d0c049969b0c9a46cc05a86e3013218a41f080a725fe26ac09bd695069618e41788219057a0dcc56e87cf0f62211c152827b08ce075499085d6816b153404987f502b9026651e800b156101962d780651056175a049c54d0132008c5a9813700462b7c0118137016a2cf45588b332bf60ca492c87c7110a024c42c934916822bdc09389e2812757ec286850f15ee193437183e101262d0205ac0231451024e312839d21d6024c21240238a9a193409d819700460ef42a68099a8160d7c66440238652184436f863904460d1c0cc86ed0cc2199404c8023016a1f1442388492d160f5c8c74199844618e436f888110f21ec442391011f9e5a2cb3b80b508ce590a0cbc00b1501062e345800b151106265c680a2830b02c41334181837e3fda09dc00b149a04de1ae83f2826b5dd45494127816214941ce8266804f18d430a821f27f60c9c013885306cd046e100865680bf017c0b5411591f65ada089c395234e4d0416092cc81d3033c2a483590ae252fc1e583b10f3d030e1ed84d3263903062778000815b18d41a482b3291102a627e886280f702a411940798a4a08d2037c9710016267a030c56900bb3fcc08640518d9a13d2020cf4d00a23e5402e8f0500c2419c09b813b1cee04343b48781243e01ec25b9059096201bc836804100f2154427b8159067601fcb698dec80f3115403c407b9cee01447ca806120ce0174b6e8f0480df39dc030906700a23e5402e847480c301447ca814d0082518c030906b00a23e540b08d571e9a39dc0b1903f00de)) (q (ReplayFast.packedGroup 6 0x947a88e8d213640fc903877310260514017909901be1f6c6fa8273214100be0bb823c804b426c0178d611ea23a3408080b720ea050c01a909500960f1c3a781fd00b640fc7f2909300c2009201acf51020201d407780b720ea050c0a2922f00ae136c3a781f5146100be05b90752136050c7a88075028a05dc01a909509ae015c08f802f01fa3a349dc9099008a0ff4849805d00b61d3a01ac0b720ea426c0a183c7006a012c059915b0ede3d449de8e8c81673d4404180b720ea01d40a2820100b640fc85080b30362426205bc07502ee32d411c40b3817a424a04dc1391d1901d67d28075011f3a34040d6611ea101fe11d806280b741d40fe805b1fc901d607280e101ba42646b093911be9015e1e8805727724262039c103008e03946624069a7ba039c65a824f04c2078c23f405ba0ea32d40fc8201201640fc02d90a080bb012c26d95272129016eaa6946104d9015e1e383cd212a0dfc849404583ee4ef201dc625073a52ec8cc83e10a4a10948eb80f30ba601f427984ae806f00ec5f78bd101fe00dc65180450f221ddc01d8bef2b9e2f4201bc05b00ae2eb4468803680b700dc02b8bad00b6326c02e8b8500762fbc5e880ff011e011c2af855d0ab610a42258ca9097a0ebc3f2873b0106301a02bc55d0abe00ec5f78bd101fe023c023805d170a020439d87770ec21ce402d8c9b006e015c03488672a221e4c1d18277070e075c62a9479187e07f4634800d18fd01a601d8bef17a203fc047804700ba01a45c2405b80ba2e1401d8bef17a203fc047805b192e011c2af855d06fe01cc1dc84b100ea2eb4040920880eb01fc02d8c9706fe01745c2803700e60ee425880ed08fe0fd403a407f80ba2e1401b807301c247dc610407597a200ec5f788670eee484cadc8c0680e700ec5f78bd101fe023c01b8047085211245d6806981b6020403a405d806e016c9f28c96808b12c401b805b192e00ec5f784b5096e32a424c8c9a806f023c64f803b17de301c0818037175a02240344037806e308401d8bef180e327c072805b192e015c2f085e900e6020c5c280450f0601fc90c8bf32a7612c43c487d500ba326ca9392db195210a427c853722d6056a02ecc9f006e308402b8bf30f121f8c072805d194600ec5f780470aba156c1e28ba1075207d421489b318d253a40a7828d051204b203fc05b192e017404d8ca280e700ec5f78103008e157c2ae873b008b1e2c01b8c21193e015c5f9403780762fbc02380570abe15746038103006e2e1401a80830e721da49de8bd0806f2f4402d8c9700ba328c0b08ca5037e03bc01d8bef180e040c02380570abe157401b810d04ba1da43b9807f011220845d680730962011465484bd045e326c1fa82e70166094c0aa4045808a567a039c03b2a562fba02ecc9f00ba2f42034c0df00b6325c01d8bef008e015c2af855d0e7601d43bb84290862045c64d84b125b5017602d8c9700762fbc023803701fe01cc6548069096212dc02e8c9b175a4b6c06f842900ea022460340758abe1574559406980762fbc1e888670efe204c0344073807601d45f7405d80b6325c01d8bef096212dca938c9a80b7017465185590aba016c31d405d97a200ec5f7805d18fe053c88d86cb196101765e8805b00762fbc2ae8559072222dc11f952b079e326c17084b1195a452c62a405b8fc21dcc01d8bef2b8a2f42022c03b17de011c2af855d02f6301c5d6810300e500ee5e8805d180e016c64b803b0abe157408080d102e62eb402280890e721f5c05b40d180ba301c080805b192e015c2ad935f096203443f284911936134465194190449034602e805b192e1f6405b405d980e016c64b805d19460f346108bd10386501cab1405d829203446038c2117a204a407e802f00de016c64b805700ba326c593842909722eb40bf80cf19262b541168a2e80bb015c2ac805c81a3016c64b855d0ab6156425884d119360f0caa5405b80b631a204dc4a51949023e01b8bd080e7022439c405b80b601cc63f809b184205145c881b103ea082c6568c3f011e328c10288430f2a0962047c14516da023c094930703a232c204dc05b0322026c9f28170813710348f3408f81f2052407481b104b6082c6568c5501a230fa039c211050501a602b84e680b701a46108c9f01ca015c2af855d17a200dc02d8bad008a01cc07e8c07011203c2039c05b175a01145e8803700d2308464f80d519460f44072807318fe015ca1e805716da4c7c3a68cad03fa07e461f826d18a9016e04d8b8500d230840398c7f011e118c02d409b80d2026c0b340f18e7248ea06ac069184201cc63f8c9f00ae157c2ae814901aa32b4109827303322eb40788045170a00d404080f5025203f412e8bd081eb157425884cd09a232a464d891d2892537a06ac14901ca015c2af855d04020f4c06a8c3f041601f41c180f1175a2e140228035286a0204087873901fa04a206ac201180e2f44284825880d3156c2ac8069194600740c08197195a082c62a8c3f01a24c740ba817319262eb413c93de81a3156406a830b0fd501a607a814500e631fc64f80570abe156c1e8825b00fa31540fa8213041601246568c3f040a00e44208827104601a43ce88b501be07745c28bad04ee023c0b980d080e7084403980f5184203645e89661180d0a0e07c807284b3157c2ac81b2844b) (q (ReplayFast.packedGroup 6 0x2b40d68add0d6a29ea05bc2452bda0ae2059c34f10a61eb442881d521b2460434d865f0c6a525c19093fb10ae20a413b807f0e061cd40478615016e02cc55040b7869e214c86c91810d1e18d4a4b832127f622e40278add148206bc0c492b281670c8c8d385a90d9228e454a8575057e0b4a04fc277113201fa047c21b069e156430a86350db6023cb45885510a60bfc86c87ad2e5e10d47e7408f84360d3c2ac86150c6a1b6c047888f2e5e10ac21982ff0f5e09f2047c21b0f624dbc2168fce810b185434e834d053e18d4a58888f108e5ac41e988930fa222343da87a9065a579c0428bb110ca0dd43328221043a0bbc17680e505d21d249098795013e023a042c6150c6a1b6c383886529621a741a682ef111e223497187a9108e1ed433086651762584cb5882e901c62fd40428fd7281d015e875839900ad028624684a9013b001429380090df9026e1c4846728d20266a3985d6812b0d2431a93a50e1652041ba837310a60f7c08d813f0cae19642db8094804f0fdc01382b8811f06cc120407b819201ea00ac69f0029022619681ea8103058c254407592f60bc44c940738c9e45da038c6a70b4901460a7805080d34bbc058819c80cf4b1491b883680c3143c484405d822637e202dc39d0c4a470c9ed842480af5314026400787c246648758263000e192401d405386820bdc001404d8772169a025c6df1095011eaff8232808b1b7418640258dce09c200fc4f300f9007603880a080230c5433c801d0da1003609980728007000c78b8e8d026203fc006909b0022007c7d28025060a0134a6d401f801a426c0018f17008a0c1425b9095008e37d40bd922f003d011e006909b00063c5c02284b7212a0c1400880df093a426200fc011196a35840b780e32132007c81f4011802201160018f172a563a32008c00d2136000c78b8e8d01fe04c402384b1060a12dc84a810d0ede0114aac952500224262022c0031e2e3a3407f8131021a1dcc409800d2136019c276808f1f4a08fc35881f505e64c6483a400d80de000c78b8045213e3d4400690991d1a03fc0988bf71f4a043411f8769243e1dd4017907504960b84846900b02f2065c2328df4808b003484c80031e2e3a3407f8045061e3e92022c00d21323d440018f171d1a03fc098810d047e1da490f878100de05ec0be8df5211a022402283510fed011606f9522806b22b4ab1402f82da0102006ce8d1ea20034017819102ce0b2c20a8429239e37d406e80bf26fd00be7d281bd001b05aca32909d1ea2000c78b8e8d02620034846817902fa37d484f808909f2316c4089095096200ba006c035001a010201ac0031e2e3a343af9074805f053498380f700fa073491382a7088e0794114802112a1009607280dd213237d42258034802312648494003805e3e947468081000600bc7d280e501c2037484c8d611bea473c20880528007000c022802f1f4a052498e81291d1a3d4407e81390972532c6fa80e502fe426481f908d001a2432001c0112126000c84c802f1f4a012c84d80e509620f3490d40038096426c0178fa5028212c40089093079a139c911878d0006425401293c108a237d2012c02500960044029c415095d00960178fa50096426c0a084b10022424c1e684e71012487c4058003212a01146b080e12b0e42741349099004a14949e04025808a566c6fa4011805e3e94025909b0962011400883f5004a426420882b4804b050407287fe802300bc7d2804b21360504258801121320f4427392230f1a00bc7d2814117e500460019095005e3e94025909b02824f046fa8053005e3e946fa80dd008a487c9bf8f50800700bc7d2804b213605042588045078e139c404880b0fc6484c30d83a721260044012909900063e941fa841104d63582001c025213212c4025909b078e01140178fa50282139c40487e30c36424c40780570006038406e903f1ac201a46fa405783ea016c1418040804b12c4022804b21360f1c0178fa50282009484f84e710121f8c1d68589101e1fa41d08fb9196a039413a847903ea16cc85082af0ba5012e0178fa50136012c84c802f1f4a2fcc7a8878b0ed6558c746404b89de05240178fa5004a015c02580e101ba00d481f8d611bea02640d88069214200ec08e4057805e026c7d2404b89a242542588045005e3e940258193213a1e2425287e30c36424a025c045005e3e94012909f03261e243ea80d30a6901167468429005e3e947a88101008a0c3c84c40459d1a532c01accb501c2037481f8d611bea473ca748409082e076a017c06f1ea200bc012909f02e605d46fa908d1d1a040484d813d011204343b48781006a358406d8e8d0202022402287630f0a548c1a38156808b426c746813d2b6d00be01780450096048ca32404b808a2e4401784d309a205140928175211a03dc02090950422007467c825b298641d4850900b05ba0272022cf51005e134484a84b1004a427c84c83c5085e012c0b98df521ae02e48498825299a0112025ccb501850116252909c805f0514094931d1ea201146b08e8d196a05cc6fa80db00964dfc3b1802f20ea5724362828a8097009484f8429086e2c9c84a404582123d440a28025213e03340ba8ad5211a058484e850509f2041c27a932d167100d60ac84f902c24272017c76d01fa544a012c07502ee23ac03a80b720ea) (ReplayFast.packedGroup 6 0x21ec80940f1817e022c35287250c9a47cc2d480f5074a0efc85280f10da2000437186a50c9a0efc2f7814f0036404c103819f0256161c7f684732165006e13c80410036380200ac0bf01161a94392864d0c6247cc00a80f701ea0e941df90c081ef0efc86083a5161e184407c4015817e1a94392864d0c621494140801501ee2c3c07cc0f9110e2a8207cc83b10ae195a07bc87710721d04063c0290de1005604586a50b52005400086ce802b1a94392864d011603d42d4932d0d9e139400a80c7166503d62d48b0f0002046205fc08b0d4a1c94326932d0a5610e48f980bf0002289c50b83a501e221dc41c883f102e1fec4358a15077e03d48dc90c10a2e288207ac08b017e000435284390e4a17bc2fe806723e6289c3268a1701e221dc41c882f0e824cb429583a5107e1fec4358a150c62184441d88570caa119c07a8a250a1a016a07ad3010d1a589c2cc40f18b52046205fc6a5087228a2045d32d0a9601ba041c0830116091a015c3592cd215c4015402f817e00ba073c52506e10346052815c818b02dc02040bd8052000a056d761005302b401480f914ad00a619680bd021600a205ec0f12bfe00a630e802901fe02b407380f1064a29fc0308689253621e486c8a8314e21a448e286692d72299c52d89f9018a01ba056c0f1008e03dc05680f0805303e40788029015b08cc05e406194ae143c538402980de03e407f804f01e200a419296710082060c93a4029864a03c4b3880f901fe013c0738063256a0aec0308405015a07ec020802902cd018603080d101e9018653882cf14ae28f403089f881ff03c4037932501fb5a1405e40f981e257fc07bc32d021503d65378b391516120452240e781e20c9407340f181e20ca456f40f180160a12077c2bf066257fcba540e9801608ca056c22b0c4e10148b995fc812f0d7405b829880eb1a940ae86ab0cf201bc201835d00ca5a14992962d22f607b410c809700ea024c513839f13c101d60378065264a296c35686a500de4c940f682fd00ca01d435583a5077e02b48404097812e2abc5548aa1138a187ca838946815b1a9405b40758d5a01d44ed808fad0a01ba03ac0e900ea4c9435686a508a62a9450f808f0776441203ac0e90d4a1ab4056897b12ca264c03a839e81d319e4b1640e78a36078206fd45f282656c435e80de817302e400140e596660b0c59240e38352453206fc5010405001e003832e81bb001c0c540db800e04d2011c0070045035e003844c81ab001cb67406d800e01b2069c00703dd03460039230807f001c01f40cd800e035a061c007025d02fe0039210817b001cb5540b9800e1cc205bc0070e6d02ce0038a00815b001c4ca40a1800e2d4a04ec00714a5025e0038ab4812b001c5404093800e2d32047c007165102360038b1280cf001c516405f800e0d0202ac0071485014e0038a92809f001c39940458912191429680450cc219b404640498016010e0038052805b001c049402784ca001e013800721f2278a013d0f90636001e0138007005a0124005804316590126003802d1505010e29388ff2da100b60138527005a010c24686ad00924bfc005804f2db623dc0f38ae911f60dc454d860d07120b9c96b82f103710126013802d0086149c0508a7c8087010c5248a69013a0cdc29381a10951010e293800b067a2b4411a82bf2eba010a016c527004e01240168a6725fe23dc0219307106d00b6293848d00aa4bfc19e96db11ee12a41b885ef05ce13c402f802d02d50156013804901660572024c6b1009e0122003c0070e06009c53e8527067a04545924007804e149c005800700161c0c8e9804985be299a003c8c90c2a01243708a4d14e2233410f832707ee52041ef809514ae296c53c80072bd9013e293833d046a0572021c527011d009e0248527009e009c19e800b046a2ccc5aa852f15621ecc44587c10159009e027852714fa009c04e872d00cd009e0248a710912149c53e90f9137a18542588c1b15061a6cb6f8027012e223c4458a4d08ce211c40b833705a2461412a853b14f2010c2f785f514ae5b242d485ab13f2483c3288a7b2ce20fec17396230aa643d4a239155209d013e0ae90f9009e002c4de8055066e2934059d1d1147901560ae804f001657b4436851314f20154418892d1479015652b90f910ae199c52d805500dd013e0ae86950a4e012453e8b33067a5b6c47b86dd0912144c3068b41009e1f0c056d0f913c60ccc56f924f1561013e0ae868b0ab243e443182bb05b22a7c8a385a92c9e0472024c1c9015a1c0c02790f923aa06ac19e8048815b01bc59e81c915ca013c58a90f913d22adc92787c516aa211c54192ff013f199c15c408f867a05aa027c54300dd012652d8a83149a295c13389bc80870c84047827700fe086c45c85590c2a18d4381809f0e6a02cc29d96b10b52010c02483f7009e4d0422f8add296229ec44782bf177607cc598404f87ee185431a8aa10dd652c452d888f057e2eec0f98b0a80930c8405980430a7616a40478049268257b45764049864222e4af68af48087010c1a7804f11261f44024404f8c6a525c4e59180809314ec2d4827700fe1c0c39a808f069e18d43d587450f8e214413f81d5015a0c8cb118ac914b617fc959404391720d3c2ac86150c6a013c34c888f1116224c02190df0f521f043e88049016e)))) (q (q (ReplayFast.packedGroup 6 0x6c02b852501620c9401292c30712107c23385d710ae2154418874100310096192860f0b6a20a4419887f10e6006637695e500a9005e3078a7f0b6a006c02b8525016218b400881ad22ae15d44148857002e119c20f898527a2593cb1c965d14bd005e53f85b50c1e06b404c8574802316d4058969701362ee2006c23b008201fc0228343001a434c9578043046201bc8bd857100210036022823b0082434c9578043000a01fc192830703da323c645806f2c163d3c15d8679002e3f84006834d02ba014c34b803903da08ec86986150032009c16b888110fe22143d4883110c61f4435b810506ee16a40ff85bd0d72020c0ab878311c62a3c3a4864b0b46036412d400d8476010486992af03da010c03f8325008a01bcb0580171fc20014522806f0686015431a80390476010c03f960b0cf20aec0f6804121a64abc7a78c8b191e185400c8027294a40dc43f888507a607fc3e88377001a3c3c01281c514fe28ec34880a90b2d011611d807f008201bc86992af00860d642b8907903da582c008d0d324ea0aa400881290336061a019c04f0091009e3448a7e8033251c53f4007800a009c002804f017a019a002c007008a0d6c03b833526aa08c48e3864f000e434c037827b2d0215c400281292d3900161ad9355016e08c4003801500ee00140cd92b32c5a4ac4b36400780de01d400c8065080611f40198ac301a64174201801900ea00cc069806515860d740358163000e0312019c35d00ea01949aa91c700a202dc0bd803280eb01d41ad806f0ae259a400a8077000a01ec03c407580de0d7403b8019066227e2019c033080601ba019c08700321b9c03a850d0186034c32782310ae259a4045962d00a20324019407580fa006400a806f00ea02340168879102a285c5858aed160e0e2c8e3408d80de023403ac07d010e01dc1928007002a077c23580d515e22bbc5d39364800f11f4003807d010e005403b800500ea1b9cb34808b0976416c82e86c9081641847ea81651cda0f540ff814707020eca045c00700fa021c00a8077000a0ac48698571267258b495881292cda066cb4e407d80de56d403e4087866a01da019c033002a030465d839b00f2033203bd4bf002a01ac18f831d0bfe08dc163806f07de000403c406b80ea01ac07181e680d701bc07e801900ee11f4b1a936105622b0c81a4045811e0ac200cc06b00de100c032801500324c94b4280b700fa26f45388a5b07be00a430886d90c72086c40e8a67147a29e43518317008a29ec97a806080d701bc99280948033006413b8073008201ac93a806b002a000418a92b48033023c00c407780ca01ba00cc019008101ce13b806280db00a48d5406180c2025202dc679034d015e34480dc80a30d6c039403b80520b92016c0291405006603a806c802b01bc028802d161e00540378051005a01f402b8077003200ec02d80a080fb152cb4f80970c8e115a03bd6811451015e00a806f00a25a04514806f00a25a140378051005a2b7c01d80a100ae0cfc587405b867e2b7a028ca7d00a2034419880a1005202e2028c01500a22d5424686a903ce13bc24680a115be016c5584051802a13bc939801500a2013c93a4059866a013c05e4051802a01bc27786a9091a013c4228215024226bc8c3854926ce171200ac01500dd006605080510031005601d80a1164a015c244801515ee143c02c8b550a5e483c3a18883018d0166050803b002a2bdc2878b25091213dc01680e5241e1d0c44180a10076143c02b80c6802b2c94050801516821a3402c807715be2ac401d9333014101de9928a7c80b32c9400a805901de29f202cc0a1002a2d04346803b16aa14bc02b80a100b200a40a8403b80de015c599803b02ba028459e851b273e504c5aa80a503c22c3c2958641041900ee0378a7d00762ccc372848f0a36475406f95b100ee12b42fa86090bfa0ce406681c703f605a446e804080ef2cf402ec04f0005016e254850d1245015e0508617050200545a04051802a274a013c335004d00ee01480a0802b005400dc525015500568cc801b00ba43ac107839d002a00ec2fe8525095e2134363801f015e107ca0080ed010e018a01dc01b00a1005600d801500ba00ec2fe805080770e7402d8056803701748759199041e0e7431283e10a4a00ec00d91c3084a4b6432481cb0cfa02ea02ec52521d607048cc820f073a189496c84af0cfa124c09b813b238610940798091003e01f4426913300ed016e292893880a3149402d401b8a4a049c02d4015873a039a003c00701161a94392864d087247cc02082b128020efc00d801500de2c1c50f968500ba0d1c567401b800e022c0008b24802b03aca0b4007a3e600545a4808b00021a9497291f3002a024c5a4808b00021a94392864d017e17f4037848b000e57dc40d4007961a2cc48dc850d000e1b4c02d92b90d9d005605f808b0d4a1c943268631265a14ac21c91f3002a02840468001074a006c85281190b5221dc41f883b0ff6215c32b85dd087e09e407a401b81161a94392864d23e60efa00ac08b0d4a1c9432691f3077e1a94392864d002a0c0c58740158d4a0054286801b23e64cb429580f10d3e02fc21c83a510ee20fc40384a9090e130474e823f03b21b5c809401b81e202fc04586a50e4a193421c91f300022c3c1d290a5218a0144494801b01eb) (q (ReplayFast.packedGroup 5 0x5c15c850f003205940af8e0b1ebe3f0c01a8eac803300643d08d7b02c634cc69180351a15006670581630486370c6d981531b31005e13b80b1049207c2002c0230016296c005801314e218dc00580050db20f7c00b802d007602b428786610572293453c801b233226f42d4866e802f002c00280291102005c02f80370c220f7c31b86d910920014526821f1379005e4408019002e0ae200cc8470ccd005e00580008027002c0148013002e001419a805c802f475400b851b2d865b2200bc029167a0174027801300521844020824d04be005c0f586590a1a21544299591149a2a0c3e090d90a5619aa00bd1d50dca18c405383eb007a24ea009c013008602d40274013800a013c039802b000d00461a780068007002c04a400181621494000800307120614a00841e8007006400b83250466004430780030b52108c04e805306921df414f88570cbe20a42b940038006000400e82ab055a007c00c8013009e1b3a00ec0010026000c00e80210012060c368401d8032000400b83250466004429280b10c5a16a411192ef07ae261449d801c8043000c000801303061b5200ec60f0ab2108c32b809d0166012c429401980060304119801b0a4a23ec9b38487012a29341678a3d0bb2299a000c0010026005c19280110c1e000c00d8525016218b400c82270042192c13781cf27a606b423b803103d2168c2d4801d071206ec2bb882910ae0094371939b1006014a012c2af031d007629280b1030a0444157804c803300040098017064a000c008801b0a4a02c4316801908ee094400e80cb030a109408894c10b4e25240d182a125a500760d68389037602cc0208009003a00942d4962300e217ec157814a804b183c2bb94732c4900769e9956d07cd0066119852501620d5448380fb00d21f2c1cb8607031a04dc0519367007e0024180802f00b6172410b40018026005c19282330006006c29280b100320d5448380fb0f960e5c3038227031a04dc0da80a311f64d9c01f9179000200245178363005e007406b40098012013a00cc525002e06b419280030022006406084af071206ec04a40198006004c292801b0942009400c804f0329009625084a9003313cc02788890da1004e00186a50cee005c119823b003202040a6802f0d7a010412b81d3032e28bc1b180128033000c35386a5002e08cc00880b10476013c0208257003213cc36286c103a628bc1b19109201e359483c8fa7215a3f9c09f80e10b6e255200cc5252819005e29280b102dd004600d8a788007006c53c801b14fe015c29285b50c1e00640088017035a15d44148857046602dc001877d01b500663078a7f0b6a) (ReplayFast.packedGroup 4 0x60078017000a002c00d80010571006e87f8a828033005c00786370052006402382b908d6143c0f540198016003c00b868d000a006c15c80190641006e31b846b0a1e43fc04489c08033002c00290eb233206dcb058007009e01ca00bc68d001e00140098b390016005c5258a3b2962223c42380191376199c0424019800a016200bc68d001629cc17c86650cbe18dc01486110ea606941a487bf291e26ec8c085eb0fde214c0008627111e0ae43fc846b07821e8421e843b0a5614cc1d088a914c9003e00280130052005c59c8635009e0174007865f001600344dd83350002292c03086ee801f0074002802900ba013c009801716721844bb0888110f21ec486c94b1003200440319181089e01b419a869b0036007c8d381d5140a003c151401f91e61d4c50e40198026001400b8b3900525d8443c90d92962007400c8005005201740278013002e2ce408392e7267200344e2401980525d8443c90d92962460434d801904122a8a00ec013002e002c52c401b9446148456e40118022116200cc0290c22579c0368aaa802f002c00b80050032006c014805d009e003400e92e71379007600b8a4c8037001c506401980520174027807306720cd45264017800a00a402e804f0c220c1c181800b001a010c00b89f90a422a0a00bc277019e))) (q (ReplayFast.packedGroup 2 0x140098007167200a4bb0887921b252c451d4007802e00a4000976110f24364007800721fe46fca5882b906860044b3485712ce201ec4e2807900120032003c00f07be005c01480012ec2220400289e9000e0034002804e800f00a4b388037070a001a00bc005002d00060028019000200ca00bc04f0085) (q (ReplayFast.packedGroup 1 0xa400097611102003c43c90d9000a52c44238009001a0d9454c400d80520004bb0887921b20014a58801314750026074809e800b001454140078002) (ReplayFast.packedGroup 0 0x2a01bc001800b000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37553 : (runProg 6 (evenMask 217) (s37553,get4 s37553 0) p37553).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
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
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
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
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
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
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h24 h26 h32 h48 h64 h74 h77 h78 h91 h96 h100 h106 h112 h120 h122
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37553 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3692,Z7578,(R u1 Z4 1)⟩,⟨(R u4 Z990 4),(R Z5206 u26 26),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1942,(R Z6238 u77 77),Z1942,Z1942⟩,⟨(R u117 Z2747 117),(R Z7021 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3877,(R Z7717 u64 64),(R u1 Z176 1)⟩,⟨Z1156,(R (R (R Z5401 u26 26) u48 48) u112 112),Z1156,Z1156⟩,⟨(R (R Z2079 u100 100) u120 120),Z6494,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u121 Z2942 121),(R Z7123 u74 74),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4402,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1444 u91 91),Z5695,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2332,(R Z6740 u74 74),Z2332,Z2332⟩,⟨(R Z3209 u122 122),(R Z7233 u24 24),(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨Z749,(R (R (R Z4972 u15 15) u48 48) u112 112),Z749,Z749⟩,⟨(R u65 Z1692 65),(R Z5982 u24 24),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2607 u122 122),(R Z6884 u74 74),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3441,(R Z7423 u24 24),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3749,(R Z7636 u24 24),(R u65 Z25 65)⟩,⟨(R u53 Z1033 53),(R (R Z5285 u48 48) u112 112),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1973,Z6309,Z1973,Z1973⟩,⟨(R u53 Z2763 53),(R (R Z7052 u64 64) u74 74),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z251,Z4122,(R Z7768 u64 64),Z251⟩,⟨Z1177,(R (R (R Z5457 u48 48) u91 91) u112 112),Z1177,Z1177⟩,⟨(R u106 Z2164 106),Z6546,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z3014 57),(R Z7159 u74 74),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z526,(R (R Z4621 u48 48) u112 112),Z526,Z526⟩,⟨(R Z1498 u77 77),(R (R Z5796 u48 48) u112 112),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨(R u78 Z2384 78),(R Z6768 u77 77),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3257,Z7272,Z3257,Z3257⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5039 u15 15) u48 48) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1765,(R Z6038 u77 77),Z1765,Z1765⟩,⟨Z2660,Z6909,Z2660,Z2660⟩,⟨Z3505,(R Z7443 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3793,(R Z7652 u24 24),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1097 u24 24),(R (R Z5322 u26 26) u91 91),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨Z2004,Z6362,Z2004,Z2004⟩,⟨(R u53 Z2820 53),(R Z7076 u74 74),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z310,Z4234,(R Z7829 u64 64),Z310⟩,⟨(R u121 Z1270 121),(R Z5500 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2215,Z6606,Z2215,Z2215⟩,⟨Z3086,(R Z7186 u77 77),Z3086,Z3086⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4662 u48 48) u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1548 u96 96),(R (R (R Z5839 u48 48) u112 112) u120 120),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2441,Z6812,Z2441,Z2441⟩,⟨Z3331,(R (R Z7333 u24 24) u77 77),Z3331,Z3331⟩⟩,⟨⟨Z899,(R Z5087 u26 26),Z899,Z899⟩,⟨Z1817,(R Z6098 u64 64),Z1817,Z1817⟩,⟨Z2690,Z6944,Z2690,Z2690⟩,⟨Z3591,(R Z7482 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3835,(R Z7676 u24 24),(R u4 Z154 4)⟩,⟨Z1118,(R Z5370 u26 26),Z1118,Z1118⟩,⟨Z2027,Z6438,Z2027,Z2027⟩,⟨(R u57 Z2916 57),(R (R Z7106 u64 64) u74 74),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4310 u26 26),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1349,(R (R Z5569 u48 48) u112 112),Z1349,Z1349⟩,⟨Z2239,(R Z6713 u74 74),Z2239,Z2239⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7209,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 Z693 78),(R (R (R Z4914 u15 15) u48 48) u112 112),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R (R Z1600 u91 91) u96 96),Z5856,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6847 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3384,(R (R Z7396 u64 64) u77 77),Z3384,Z3384⟩⟩,⟨⟨Z942,(R (R Z5173 u48 48) u112 112),Z942,Z942⟩,⟨(R u117 Z1900 117),(R (R Z6168 u64 64) u74 74),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2726 53),(R Z6975 u24 24),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3641,(R Z7521 u64 64),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3725,Z7591,(R u1 Z10 1)⟩,⟨(R u68 Z1006 68),(R Z5220 u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1954,(R Z6254 u77 77),Z1954,Z1954⟩,⟨(R u117 Z2751 117),(R Z7030 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3881,(R Z7731 u64 64),(R u1 Z186 1)⟩,⟨Z1161,(R Z5406 u26 26),Z1161,Z1161⟩,⟨(R u57 Z2095 57),Z6526,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2947 57),(R Z7129 u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4486 u48 48) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1450,Z5719,Z1450,Z1450⟩,⟨(R Z2346 u77 77),(R Z6746 u74 74),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨(R Z3232 u64 64),Z7240,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z753 u77 77),(R (R (R Z5005 u15 15) u48 48) u112 112),(R Z753 u77 77),(R Z753 u77 77)⟩,⟨Z1712,Z5994,Z1712,Z1712⟩,⟨Z2613,(R Z6888 u74 74),Z2613,Z2613⟩,⟨Z3469,(R Z7427 u24 24),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3757,(R Z7640 u24 24),(R u65 Z29 65)⟩,⟨(R u117 Z1056 117),(R (R (R Z5294 u48 48) u112 112) u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1977,Z6322,Z1977,Z1977⟩,⟨(R u117 Z2787 117),(R (R Z7057 u74 74) u77 77),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u78 Z263 78),Z4134,(R Z7786 u64 64),(R u78 Z263 78)⟩,⟨Z1181,(R (R (R Z5481 u48 48) u91 91) u112 112),Z1181,Z1181⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u122 122),Z6557,(R (R u106 (R Z2185 u74 74) 106) u122 122),(R (R u106 (R Z2185 u74 74) 106) u122 122)⟩,⟨(R u121 Z3028 121),(R (R Z7166 u64 64) u74 74),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R Z543 u91 91),Z4628,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u32 Z1504 32),(R (R Z5800 u48 48) u112 112),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u78 Z2394 78),Z6782,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3261,(R Z7282 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u65 Z854 65),(R Z5048 u15 15),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1788,(R Z6054 u24 24),Z1788,Z1788⟩,⟨Z2666,(R Z6916 u64 64),Z2666,Z2666⟩,⟨Z3531,Z7461,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3800,(R (R Z7659 u24 24) u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1102 u24 24),(R Z5331 u26 26),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2010,Z6378,Z2010,Z2010⟩,⟨(R u117 Z2844 117),(R Z7080 u74 74),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z321,(R (R (R Z4285 u26 26) u48 48) u112 112),(R Z7841 u64 64),Z321⟩,⟨(R Z1282 u91 91),(R (R Z5535 u48 48) u112 112),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2220,(R Z6626 u64 64),Z2220,Z2220⟩,⟨Z3096,(R Z7190 u24 24),Z3096,Z3096⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4668 u48 48) u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1557 32),(R (R (R Z5843 u48 48) u112 112) u120 120),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2445,(R Z6821 u24 24),Z2445,Z2445⟩,⟨Z3351,(R (R Z7338 u24 24) u77 77),Z3351,Z3351⟩⟩,⟨⟨Z908,(R Z5101 u91 91),Z908,Z908⟩,⟨(R u4 Z1828 4),(R Z6114 u74 74),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2701,Z6953,Z2701,Z2701⟩,⟨Z3613,Z7491,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3854,(R Z7683 u24 24),(R u4 Z158 4)⟩,⟨Z1122,(R (R Z5386 u26 26) u120 120),Z1122,Z1122⟩,⟨Z2031,(R Z6453 u24 24),Z2031,Z2031⟩,⟨(R u57 Z2921 57),(R (R Z7110 u24 24) u74 74),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4324 u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1367,(R Z5573 u120 120),Z1367,Z1367⟩,⟨(R (R Z2265 u42 42) u48 48),(R Z6719 u24 24),(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,⟨Z3158,Z7216,Z3158,Z3158⟩⟩,⟨⟨(R u78 (R (R Z700 u74 74) u77 77) 78),(R (R Z4933 u15 15) u120 120),(R u78 (R (R Z700 u74 74) u77 77) 78),(R u78 (R (R Z700 u74 74) u77 77) 78)⟩,⟨(R (R Z1604 u91 91) u96 96),Z5866,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2560,(R Z6862 u64 64),Z2560,Z2560⟩,⟨Z3412,Z7403,Z3412,Z3412⟩⟩,⟨⟨Z956,(R (R Z5177 u48 48) u112 112),Z956,Z956⟩,⟨(R u117 Z1909 117),Z6182,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2732 53),(R Z6979 u24 24),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3647,Z7540,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3730,Z7606,(R u1 Z14 1)⟩,⟨(R u68 Z1013 68),Z5233,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1963,(R Z6270 u77 77),Z1963,Z1963⟩,⟨(R u53 Z2755 53),(R (R Z7037 u74 74) u77 77),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3885,Z7746,(R u65 Z207 65)⟩,⟨Z1165,(R (R Z5414 u26 26) u120 120),Z1165,Z1165⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6532 u64 64),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z3000 57),(R Z7139 u74 74),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R (R Z466 u14 14) u26 26) u42 42),Z4502,(R (R (R Z466 u14 14) u26 26) u42 42),(R (R (R Z466 u14 14) u26 26) u42 42)⟩,⟨Z1473,(R (R Z5735 u48 48) u112 112),Z1473,Z1473⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),Z6750,(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,⟨Z3242,Z7248,Z3242,Z3242⟩⟩,⟨⟨Z758,(R (R (R Z5022 u15 15) u48 48) u112 112),Z758,Z758⟩,⟨(R Z1736 u42 42),Z6010,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2639,(R Z6895 u74 74),Z2639,Z2639⟩,⟨Z3475,(R Z7431 u24 24),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3778,(R Z7644 u24 24),(R u65 Z33 65)⟩,⟨(R u117 Z1064 117),Z5302,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1984,Z6338,Z1984,Z1984⟩,⟨Z2806,(R (R (R Z7067 u64 64) u74 74) u77 77),Z2806,Z2806⟩⟩,⟨⟨(R u78 Z274 78),(R Z4174 u120 120),Z7801,(R u78 Z274 78)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R (R (R Z5490 u48 48) u91 91) u112 112) u120 120),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2189,(R Z6565 u64 64),Z2189,Z2189⟩,⟨Z3052,(R (R Z7172 u64 64) u74 74),Z3052,Z3052⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4650 u48 48) u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u78 Z1532 78),(R (R Z5818 u48 48) u112 112),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2415,Z6791,Z2415,Z2415⟩,⟨(R (R Z3313 u96 96) u112 112),(R Z7294 u77 77),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨Z887,(R Z5069 u120 120),Z887,Z887⟩,⟨Z1802,Z6066,Z1802,Z1802⟩,⟨Z2672,(R Z6926 u77 77),Z2672,Z2672⟩,⟨Z3540,Z7468,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3823,(R Z7665 u24 24),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1107,(R (R Z5336 u26 26) u120 120),Z1107,Z1107⟩,⟨Z2016,(R Z6402 u24 24),Z2016,Z2016⟩,⟨(R u117 Z2848 117),(R Z7087 u74 74),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z328,(R Z4290 u26 26),(R Z7852 u64 64),Z328⟩,⟨Z1325,(R Z5555 u120 120),Z1325,Z1325⟩,⟨Z2224,(R Z6650 u64 64),Z2224,Z2224⟩,⟨(R Z3100 u122 122),Z7196,(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨(R Z595 u74 74),Z4676,(R Z595 u74 74),(R Z595 u74 74)⟩,⟨Z1564,(R (R (R Z5847 u48 48) u112 112) u120 120),Z1564,Z1564⟩,⟨(R Z2449 u112 112),(R Z6825 u24 24),(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3357,(R (R Z7361 u64 64) u77 77),Z3357,Z3357⟩⟩,⟨⟨Z915,(R (R Z5131 u48 48) u112 112),Z915,Z915⟩,⟨(R u4 Z1836 4),(R Z6129 u74 74),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2716 u100 100),(R Z6959 u24 24),(R Z2716 u100 100),(R Z2716 u100 100)⟩,⟨Z3619,(R Z7503 u24 24),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3861,Z7688,(R u68 Z164 68)⟩,⟨Z1126,(R (R (R Z5390 u26 26) u48 48) u112 112),Z1126,Z1126⟩,⟨Z2042,(R Z6462 u24 24),Z2042,Z2042⟩,⟨(R u57 Z2929 57),(R (R Z7114 u24 24) u74 74),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4354 u91 91) u120 120),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u32 Z1401 32),(R (R Z5680 u48 48) u112 112),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u106 Z2272 106),(R Z6731 u74 74),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3182 u64 64),Z7221,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u78 (R Z704 u74 74) 78),(R (R (R (R Z4945 u15 15) u26 26) u48 48) u112 112),(R u78 (R Z704 u74 74) 78),(R u78 (R Z704 u74 74) 78)⟩,⟨(R u32 Z1618 32),Z5954,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2580,Z6869,Z2580,Z2580⟩,⟨Z3418,(R Z7410 u64 64),Z3418,Z3418⟩⟩,⟨⟨(R Z968 u91 91),(R Z5194 u26 26),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u117 Z1917 117),Z6194,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2738 117),Z6990,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3672,Z7555,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3737,(R Z7626 u64 64),(R u65 Z21 65)⟩,⟨Z1023,Z5263,Z1023,Z1023⟩,⟨Z1968,Z6294,Z1968,Z1968⟩,⟨(R u53 Z2759 53),(R Z7042 u74 74),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z225 u77 77),(R (R (R Z4094 u15 15) u48 48) u112 112),(R Z7758 u64 64),(R Z225 u77 77)⟩,⟨Z1172,(R (R (R Z5424 u48 48) u91 91) u112 112),Z1172,Z1172⟩,⟨(R u121 Z2125 121),Z6538,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3010 57),(R Z7152 u74 74),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z517,Z4536,Z517,Z517⟩,⟨Z1484,(R Z5743 u120 120),Z1484,Z1484⟩,⟨(R u106 Z2380 106),Z6762,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3246,Z7259,Z3246,Z3246⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z5034 u15 15),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1744,(R Z6026 u64 64),Z1744,Z1744⟩,⟨Z2648,(R (R Z6900 u64 64) u74 74),Z2648,Z2648⟩,⟨Z3493,Z7436,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3786,(R Z7648 u24 24),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1070,(R (R Z5318 u26 26) u91 91),Z1070,Z1070⟩,⟨Z1998,Z6350,Z1998,Z1998⟩,⟨(R u53 Z2810 53),(R Z7071 u74 74),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z303 u15 15),Z4206,(R Z7814 u64 64),(R Z303 u15 15)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5494 u91 91),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2200,Z6578,Z2200,Z2200⟩,⟨(R Z3075 u64 64),(R Z7177 u77 77),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4656 u48 48) u112 112),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u78 Z1543 78),(R (R Z5822 u48 48) u112 112),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R (R Z2426 u15 15) u48 48),Z6801,(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,⟨Z3317,(R (R Z7306 u64 64) u77 77),Z3317,Z3317⟩⟩,⟨⟨Z892,(R Z5077 u26 26),Z892,Z892⟩,⟨(R Z1813 u100 100),Z6082,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2679,(R Z6934 u24 24),Z2679,Z2679⟩,⟨Z3581,Z7474,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3829,(R (R Z7672 u24 24) u64 64),(R u4 Z147 4)⟩,⟨Z1114,(R Z5365 u26 26),Z1114,Z1114⟩,⟨Z2023,Z6414,Z2023,Z2023⟩,⟨(R (R Z2883 u24 24) u64 64),(R Z7096 u74 74),(R (R Z2883 u24 24) u64 64),(R (R Z2883 u24 24) u64 64)⟩⟩,⟨⟨Z334,(R (R Z4298 u26 26) u120 120),Z334,Z334⟩,⟨(R (R Z1339 u74 74) u122 122),Z5564,(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,⟨Z2234,(R Z6670 u64 64),Z2234,Z2234⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7203 u24 24),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4699,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1593,(R (R Z5851 u48 48) u112 112),Z1593,Z1593⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6833,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3375,(R Z7386 u77 77),Z3375,Z3375⟩⟩,⟨⟨Z935,Z5143,Z935,Z935⟩,⟨(R u53 Z1874 53),(R Z6146 u74 74),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2722 53),(R Z6971 u24 24),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3633,(R Z7510 u24 24),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3873,(R Z7704 u64 64),(R u68 Z169 68)⟩,⟨Z1146,(R (R (R Z5397 u26 26) u48 48) u112 112),Z1146,Z1146⟩,⟨(R Z2055 u48 48),(R Z6486 u24 24),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2938 121),(R Z7118 u74 74),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4376,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1436,(R (R Z5690 u48 48) u112 112),Z1436,Z1436⟩,⟨Z2299,(R Z6735 u74 74),Z2299,Z2299⟩,⟨(R Z3205 u122 122),(R Z7229 u24 24),(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨Z739,(R (R Z4955 u15 15) u91 91),Z739,Z739⟩,⟨Z1659,Z5970,Z1659,Z1659⟩,⟨Z2585,(R Z6877 u64 64),Z2585,Z2585⟩,⟨Z3425,Z7416,Z3425,Z3425⟩⟩,⟨⟨(R u4 Z978 4),(R (R (R Z5201 u26 26) u48 48) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1933,Z6210,Z1933,Z1933⟩,⟨(R u117 Z2742 117),(R Z7008 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3684,(R Z7571 u24 24),Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3696,Z7582,(R u1 Z7 1)⟩,⟨(R u68 Z999 68),(R Z5207 u26 26),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1945,(R Z6242 u77 77),Z1945,Z1945⟩,⟨(R u117 Z2748 117),Z7022,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3878,Z7721,(R u1 Z180 1)⟩,⟨Z1157,(R (R (R Z5402 u26 26) u48 48) u112 112),Z1157,Z1157⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z6498,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨(R u121 Z2943 121),(R Z7126 u74 74),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4406 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1445 u91 91) u96 96),Z5696,(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2342,(R Z6741 u74 74),Z2342,Z2342⟩,⟨Z3211,(R Z7236 u24 24),Z3211,Z3211⟩⟩,⟨⟨Z750,(R (R Z4975 u15 15) u120 120),Z750,Z750⟩,⟨(R u65 Z1698 65),Z5986,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2608 u122 122),(R (R Z6885 u74 74) u77 77),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3443,(R Z7424 u24 24),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3750,(R Z7637 u24 24),(R u65 Z26 65)⟩,⟨(R u53 Z1038 53),Z5287,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1974,Z6310,Z1974,Z1974⟩,⟨(R u117 Z2784 117),(R (R Z7053 u74 74) u77 77),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4126 u26 26),Z7776,(R Z254 u14 14)⟩,⟨Z1178,(R Z5473 u91 91),Z1178,Z1178⟩,⟨(R u106 Z2167 106),Z6549,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 Z3015 57),(R Z7160 u74 74),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z532,(R (R Z4622 u48 48) u112 112),Z532,Z532⟩,⟨(R Z1499 u77 77),(R (R Z5797 u48 48) u112 112),(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R u106 Z2391 106),(R (R Z6778 u64 64) u77 77),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3258,(R Z7277 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5040 u15 15) u48 48) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1770,Z6042,Z1770,Z1770⟩,⟨Z2661,Z6910,Z2661,Z2661⟩,⟨Z3506,Z7451,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z88,Z3794,(R Z7653 u24 24),Z88⟩,⟨(R Z1098 u24 24),(R (R Z5325 u26 26) u91 91),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z2007,Z6366,Z2007,Z2007⟩,⟨(R u53 Z2821 53),(R Z7077 u74 74),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z315,(R Z4238 u120 120),(R Z7831 u64 64),Z315⟩,⟨(R u121 Z1271 121),(R (R Z5525 u48 48) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2216,Z6610,Z2216,Z2216⟩,⟨Z3087,(R (R Z7187 u64 64) u77 77),Z3087,Z3087⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4663 u48 48) u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1553,(R (R Z5840 u48 48) u112 112),Z1553,Z1553⟩,⟨Z2442,(R Z6818 u24 24),Z2442,Z2442⟩,⟨Z3337,(R (R Z7334 u24 24) u77 77),Z3337,Z3337⟩⟩,⟨⟨Z901,(R Z5088 u91 91),Z901,Z901⟩,⟨(R u4 Z1822 4),(R Z6100 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2692,(R Z6945 u64 64),Z2692,Z2692⟩,⟨Z3593,(R Z7485 u64 64),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3837,(R (R Z7677 u24 24) u64 64),(R u4 Z155 4)⟩,⟨Z1119,(R Z5371 u26 26),Z1119,Z1119⟩,⟨Z2028,Z6442,Z2028,Z2028⟩,⟨(R u57 Z2917 57),(R (R Z7107 u24 24) u74 74),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4311 u26 26),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1358,(R (R Z5570 u48 48) u112 112),Z1358,Z1358⟩,⟨Z2241,Z6714,Z2241,Z2241⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7213,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z694 78),(R Z4919 u15 15),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R (R Z1601 u91 91) u96 96),Z5860,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6850,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3385,(R (R Z7397 u64 64) u77 77),Z3385,Z3385⟩⟩,⟨⟨Z944,(R (R (R Z5174 u48 48) u112 112) u120 120),Z944,Z944⟩,⟨(R u117 Z1903 117),(R Z6170 u77 77),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2728 53),(R Z6976 u24 24),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3642,Z7523,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3726,(R Z7596 u64 64),(R u1 Z11 1)⟩,⟨(R u68 Z1008 68),(R Z5221 u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1957,(R Z6258 u77 77),Z1957,Z1957⟩,⟨(R u117 Z2752 117),(R Z7033 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z192 1),Z3882,(R Z7732 u64 64),(R u1 Z192 1)⟩,⟨Z1162,(R Z5407 u26 26),Z1162,Z1162⟩,⟨(R u57 Z2097 57),(R Z6529 u64 64),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2948 57),(R Z7131 u74 74),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z436 u74 74) u77 77),(R (R Z4488 u48 48) u112 112),(R (R Z436 u74 74) u77 77),(R (R Z436 u74 74) u77 77)⟩,⟨Z1459,(R (R Z5725 u48 48) u112 112),Z1459,Z1459⟩,⟨(R Z2347 u77 77),(R (R Z6747 u64 64) u74 74),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨(R Z3233 u64 64),Z7242,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z754 u77 77),(R Z5007 u15 15),(R Z754 u77 77),(R Z754 u77 77)⟩,⟨Z1724,Z5998,Z1724,Z1724⟩,⟨Z2623,(R (R Z6889 u24 24) u74 74),Z2623,Z2623⟩,⟨Z3470,(R Z7428 u24 24),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3763,(R Z7641 u24 24),(R u65 Z30 65)⟩,⟨(R u117 Z1058 117),(R (R Z5295 u48 48) u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1979,Z6326,Z1979,Z1979⟩,⟨(R u117 Z2788 117),(R (R Z7061 u74 74) u77 77),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z264,Z4144,(R Z7793 u64 64),Z264⟩,⟨Z1209,(R Z5483 u91 91),Z1209,Z1209⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u122 122),Z6558,(R (R u106 (R Z2186 u74 74) 106) u122 122),(R (R u106 (R Z2186 u74 74) 106) u122 122)⟩,⟨(R u121 Z3036 121),(R Z7168 u74 74),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z544 u91 91),Z4632,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1509,(R (R Z5801 u48 48) u112 112),Z1509,Z1509⟩,⟨Z2401,Z6784,Z2401,Z2401⟩,⟨Z3263,(R Z7286 u64 64),Z3263,Z3263⟩⟩,⟨⟨Z859,(R Z5057 u26 26),Z859,Z859⟩,⟨Z1789,Z6058,Z1789,Z1789⟩,⟨Z2667,(R Z6919 u77 77),Z2667,Z2667⟩,⟨Z3534,Z7462,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3801,(R Z7661 u24 24),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1103,(R Z5332 u26 26),Z1103,Z1103⟩,⟨Z2012,Z6390,Z2012,Z2012⟩,⟨(R u117 Z2845 117),(R (R Z7081 u64 64) u74 74),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z322,(R (R (R Z4286 u26 26) u48 48) u112 112),(R Z7842 u64 64),Z322⟩,⟨Z1315,Z5536,Z1315,Z1315⟩,⟨Z2221,Z6630,Z2221,Z2221⟩,⟨Z3097,Z7191,Z3097,Z3097⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4670 u48 48) u112 112),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1558 32),(R (R Z5844 u48 48) u112 112),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2446,(R Z6822 u24 24),Z2446,Z2446⟩,⟨Z3352,(R (R Z7341 u24 24) u77 77),Z3352,Z3352⟩⟩,⟨⟨Z911,Z5103,Z911,Z911⟩,⟨(R u4 Z1831 4),(R Z6118 u74 74),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2707,Z6954,Z2707,Z2707⟩,⟨Z3614,(R Z7500 u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3858,(R (R Z7684 u24 24) u64 64),(R u68 Z160 68)⟩,⟨Z1123,(R Z5387 u26 26),Z1123,Z1123⟩,⟨Z2033,(R Z6454 u24 24),Z2033,Z2033⟩,⟨(R u57 Z2922 57),(R (R Z7111 u24 24) u74 74),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4342 u48 48) u91 91) u112 112),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1394,Z5575,Z1394,Z1394⟩,⟨(R Z2266 u42 42),Z6720,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3179 u64 64),Z7217,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u78 (R (R Z701 u74 74) u77 77) 78),(R (R (R Z4937 u15 15) u26 26) u91 91),(R u78 (R (R Z701 u74 74) u77 77) 78),(R u78 (R (R Z701 u74 74) u77 77) 78)⟩,⟨(R u32 Z1607 32),Z5868,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2572,Z6863,Z2572,Z2572⟩,⟨Z3413,Z7404,Z3413,Z3413⟩⟩,⟨⟨(R Z964 u91 91),Z5181,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u117 Z1911 117),(R Z6186 u24 24),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2735 53),(R Z6980 u24 24),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3649,Z7546,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3732,(R Z7617 u64 64),(R u1 Z17 1)⟩,⟨(R u68 Z1015 68),Z5234,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1964,(R Z6282 u77 77),Z1964,Z1964⟩,⟨(R u53 Z2756 53),(R Z7038 u74 74),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3886,(R Z7747 u64 64),(R u65 Z208 65)⟩,⟨Z1166,(R Z5417 u26 26),Z1166,Z1166⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6533,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z3001 57),(R (R Z7144 u64 64) u74 74),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z493,Z4504,Z493,Z493⟩,⟨Z1474,(R (R Z5736 u48 48) u112 112),Z1474,Z1474⟩,⟨(R (R (R Z2371 u14 14) u42 42) u48 48),(R Z6752 u24 24),(R (R (R Z2371 u14 14) u42 42) u48 48),(R (R (R Z2371 u14 14) u42 42) u48 48)⟩,⟨Z3243,Z7251,Z3243,Z3243⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R Z5026 u15 15),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R Z1737 u42 42),Z6014,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2645,(R Z6896 u74 74),Z2645,Z2645⟩,⟨Z3488,(R Z7432 u24 24),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3780,(R Z7645 u24 24),(R u65 Z34 65)⟩,⟨(R u117 Z1065 117),Z5312,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1986,Z6342,Z1986,Z1986⟩,⟨(R u53 Z2807 53),(R Z7068 u74 74),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z277,(R Z4192 u26 26),(R Z7802 u64 64),Z277⟩,⟨(R Z1231 u120 120),(R (R (R Z5491 u48 48) u91 91) u112 112),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2194,(R Z6566 u64 64),Z2194,Z2194⟩,⟨Z3072,(R Z7173 u77 77),Z3072,Z3072⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4651 u48 48) u112 112),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1533,(R (R (R Z5819 u48 48) u112 112) u120 120),Z1533,Z1533⟩,⟨Z2418,(R Z6792 u64 64),Z2418,Z2418⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R Z7295 u24 24) u77 77),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R Z888 u26 26),Z5071,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1803,Z6070,Z1803,Z1803⟩,⟨Z2673,(R (R Z6931 u64 64) u77 77),Z2673,Z2673⟩,⟨Z3543,Z7469,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3826,(R (R Z7666 u24 24) u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1108,(R Z5338 u26 26),Z1108,Z1108⟩,⟨Z2018,Z6406,Z2018,Z2018⟩,⟨Z2871,(R Z7089 u74 74),Z2871,Z2871⟩⟩,⟨⟨Z329,(R Z4291 u26 26),Z329,Z329⟩,⟨(R Z1336 u122 122),Z5557,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2225,Z6658,Z2225,Z2225⟩,⟨(R Z3101 u122 122),Z7197,(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨Z618,(R Z4678 u120 120),Z618,Z618⟩,⟨Z1566,(R (R (R Z5848 u48 48) u112 112) u120 120),Z1566,Z1566⟩,⟨(R Z2450 u112 112),(R Z6826 u24 24),(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3359,(R (R Z7369 u64 64) u77 77),Z3359,Z3359⟩⟩,⟨⟨Z916,(R Z5134 u120 120),Z916,Z916⟩,⟨(R u4 Z1837 4),(R Z6130 u74 74),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R (R Z2717 u100 100) u120 120),Z6964,(R (R Z2717 u100 100) u120 120),(R (R Z2717 u100 100) u120 120)⟩,⟨Z3620,(R Z7505 u24 24),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3862,Z7691,(R u68 Z165 68)⟩,⟨Z1127,(R Z5391 u26 26),Z1127,Z1127⟩,⟨Z2046,(R Z6466 u24 24),Z2046,Z2046⟩,⟨(R u121 Z2935 121),(R (R Z7115 u24 24) u74 74),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4359 u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1403,(R (R Z5687 u48 48) u112 112),Z1403,Z1403⟩,⟨(R u106 Z2284 106),(R (R Z6732 u74 74) u77 77),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3183,(R Z7226 u64 64),Z3183,Z3183⟩⟩,⟨⟨Z736,(R (R Z4946 u15 15) u26 26),Z736,Z736⟩,⟨(R (R u32 (R Z1628 u24 24) 32) u64 64),(R Z5958 u74 74),(R (R u32 (R Z1628 u24 24) 32) u64 64),(R (R u32 (R Z1628 u24 24) 32) u64 64)⟩,⟨Z2581,Z6872,Z2581,Z2581⟩,⟨Z3420,(R Z7411 u24 24),Z3420,Z3420⟩⟩,⟨⟨(R Z969 u91 91),(R Z5197 u26 26),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1919,Z6198,Z1919,Z1919⟩,⟨(R u117 Z2739 117),(R Z6991 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3674,(R Z7560 u64 64),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3738,(R Z7632 u64 64),(R u65 Z22 65)⟩,⟨(R u53 Z1027 53),Z5267,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1969,Z6298,Z1969,Z1969⟩,⟨(R u53 Z2760 53),(R Z7045 u74 74),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z228,(R (R (R Z4096 u15 15) u48 48) u112 112),(R Z7762 u64 64),Z228⟩,⟨Z1174,(R (R Z5427 u91 91) u120 120),Z1174,Z1174⟩,⟨(R u121 Z2126 121),Z6541,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3011 57),(R Z7154 u74 74),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4594 u48 48) u112 112),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1495,Z5745,Z1495,Z1495⟩,⟨(R u106 (R u78 Z2381 78) 106),(R Z6763 u64 64),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨Z3247,(R Z7264 u64 64),Z3247,Z3247⟩⟩,⟨⟨Z811,(R (R (R Z5036 u15 15) u48 48) u112 112),Z811,Z811⟩,⟨(R u106 Z1746 106),(R Z6028 u64 64),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2649,Z6902,Z2649,Z2649⟩,⟨Z3495,Z7437,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3787,(R Z7649 u24 24),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1076,(R (R Z5319 u26 26) u91 91),Z1076,Z1076⟩,⟨Z2000,(R Z6354 u24 24),Z2000,Z2000⟩,⟨(R u53 Z2817 53),(R Z7073 u74 74),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z304,Z4224,(R Z7816 u64 64),Z304⟩,⟨Z1235,(R Z5496 u91 91),Z1235,Z1235⟩,⟨Z2204,Z6594,Z2204,Z2204⟩,⟨(R Z3077 u64 64),(R Z7180 u77 77),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4658 u48 48) u112 112) u120 120),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1544,Z5823,Z1544,Z1544⟩,⟨Z2438,Z6804,Z2438,Z2438⟩,⟨Z3319,(R (R Z7308 u24 24) u77 77),Z3319,Z3319⟩⟩,⟨⟨Z894,(R Z5080 u26 26),Z894,Z894⟩,⟨(R Z1814 u100 100),Z6086,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2680,Z6935,Z2680,Z2680⟩,⟨Z3585,Z7477,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3830,(R Z7673 u24 24),(R u4 Z149 4)⟩,⟨Z1115,(R (R (R Z5366 u26 26) u48 48) u112 112),Z1115,Z1115⟩,⟨Z2024,Z6418,Z2024,Z2024⟩,⟨(R (R Z2884 u24 24) u64 64),(R Z7097 u74 74),(R (R Z2884 u24 24) u64 64),(R (R Z2884 u24 24) u64 64)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4302 u26 26),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1340 u74 74) u122 122),(R (R Z5566 u48 48) u112 112),(R (R Z1340 u74 74) u122 122),(R (R Z1340 u74 74) u122 122)⟩,⟨Z2235,(R Z6672 u64 64),Z2235,Z2235⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7204,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z4714 u120 120),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1594,(R (R Z5852 u48 48) u112 112),Z1594,Z1594⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6837,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3376,(R (R Z7387 u64 64) u77 77),Z3376,Z3376⟩⟩,⟨⟨Z938,(R (R Z5158 u48 48) u112 112),Z938,Z938⟩,⟨(R u53 Z1877 53),(R Z6158 u74 74),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2723 53),(R Z6972 u24 24),(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3635,(R (R Z7511 u24 24) u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3874,Z7706,(R u68 Z171 68)⟩,⟨(R Z1151 u24 24),(R (R (R Z5398 u26 26) u48 48) u112 112),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2060,(R (R Z6490 u24 24) u64 64),Z2060,Z2060⟩,⟨(R u121 Z2939 121),(R Z7120 u74 74),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z384,(R (R Z4394 u48 48) u112 112),Z384,Z384⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5691 u48 48) u112 112),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2304,(R (R Z6736 u24 24) u74 74),Z2304,Z2304⟩,⟨(R Z3206 u122 122),(R Z7230 u24 24),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨Z740,(R (R Z4957 u15 15) u91 91),Z740,Z740⟩,⟨(R u1 Z1663 1),Z5974,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2598,(R Z6880 u64 64),Z2598,Z2598⟩,⟨Z3427,Z7417,Z3427,Z3427⟩⟩,⟨⟨(R u4 Z980 4),(R Z5202 u26 26),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1935,Z6222,Z1935,Z1935⟩,⟨(R u117 Z2743 117),Z7010,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3686,(R Z7572 u24 24),Z3686,Z3686⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3719,(R Z7587 u64 64),(R u1 Z8 1)⟩,⟨(R u68 Z1002 68),(R Z5214 u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1947,(R (R Z6246 u24 24) u77 77),Z1947,Z1947⟩,⟨(R u117 Z2749 117),Z7025,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z181 1),Z3879,(R Z7722 u64 64),(R u1 Z181 1)⟩,⟨Z1158,(R Z5403 u26 26),Z1158,Z1158⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z6502,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨(R u121 Z2944 121),(R (R Z7127 u64 64) u74 74),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u1 Z405 1),Z4411,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1446 u96 96),Z5699,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R Z2344 u77 77),(R Z6742 u74 74),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3230,(R (R Z7237 u24 24) u64 64),Z3230,Z3230⟩⟩,⟨⟨Z751,(R Z4977 u15 15),Z751,Z751⟩,⟨(R u65 Z1700 65),Z5989,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2610 u122 122),(R Z6886 u74 74),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3445,(R Z7425 u24 24),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3754,(R Z7638 u24 24),(R u65 Z27 65)⟩,⟨(R u53 Z1043 53),(R (R Z5292 u48 48) u112 112),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1975,Z6314,Z1975,Z1975⟩,⟨(R u117 Z2785 117),(R (R Z7055 u74 74) u77 77),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u78 Z256 78),(R Z4128 u26 26),(R Z7781 u64 64),(R u78 Z256 78)⟩,⟨Z1179,(R (R (R Z5474 u48 48) u91 91) u112 112),Z1179,Z1179⟩,⟨(R u106 Z2173 106),Z6553,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z3026 121),(R Z7161 u74 74),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4623 u48 48) u112 112),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1500,(R (R (R Z5798 u48 48) u112 112) u120 120),Z1500,Z1500⟩,⟨(R u106 (R u78 Z2392 78) 106),Z6779,(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨Z3259,Z7279,Z3259,Z3259⟩⟩,⟨⟨(R u65 Z849 65),(R Z5042 u15 15),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1782,Z6046,Z1782,Z1782⟩,⟨Z2663,Z6911,Z2663,Z2663⟩,⟨Z3527,(R Z7452 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3797,(R Z7654 u24 24),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1099 u24 24),(R (R Z5326 u26 26) u91 91),(R Z1099 u24 24),(R Z1099 u24 24)⟩,⟨Z2008,Z6370,Z2008,Z2008⟩,⟨(R u53 Z2822 53),(R Z7078 u74 74),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z316,Z4242,(R Z7832 u64 64),Z316⟩,⟨(R u121 Z1279 121),(R Z5528 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2217,Z6618,Z2217,Z2217⟩,⟨Z3088,Z7188,Z3088,Z3088⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4664 u48 48) u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1554 32),(R (R Z5841 u48 48) u112 112),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2443,(R Z6819 u24 24),Z2443,Z2443⟩,⟨Z3339,(R (R Z7335 u24 24) u77 77),Z3339,Z3339⟩⟩,⟨⟨Z903,(R (R (R Z5095 u48 48) u91 91) u112 112),Z903,Z903⟩,⟨(R u4 Z1825 4),(R (R Z6106 u74 74) u77 77),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2694,(R Z6947 u24 24),Z2694,Z2694⟩,⟨Z3594,(R Z7487 u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3839,(R Z7679 u24 24),(R u4 Z156 4)⟩,⟨Z1120,(R Z5382 u26 26),Z1120,Z1120⟩,⟨Z2029,(R Z6446 u64 64),Z2029,Z2029⟩,⟨(R u57 Z2918 57),(R (R Z7108 u24 24) u74 74),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4314 u91 91),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1363,(R (R Z5571 u48 48) u112 112),Z1363,Z1363⟩,⟨Z2242,Z6716,Z2242,Z2242⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7214 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z698 78),(R Z4928 u15 15),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R (R Z1602 u91 91) u96 96),Z5861,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6855 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3386,(R Z7399 u24 24),Z3386,Z3386⟩⟩,⟨⟨Z947,(R (R Z5175 u48 48) u112 112),Z947,Z947⟩,⟨(R u117 Z1905 117),Z6174,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2729 53),(R Z6977 u24 24),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3644,(R Z7530 u64 64),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3727,Z7599,(R u1 Z12 1)⟩,⟨(R u68 Z1010 68),(R (R Z5228 u48 48) u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1961,(R Z6262 u77 77),Z1961,Z1961⟩,⟨Z2753,(R Z7035 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z193 1),Z3883,(R Z7740 u64 64),(R u1 Z193 1)⟩,⟨Z1163,(R Z5410 u26 26),Z1163,Z1163⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6530 u64 64),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2951 57),(R (R Z7136 u64 64) u74 74),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4490,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1469,(R (R Z5733 u48 48) u112 112),Z1469,Z1469⟩,⟨Z2348,(R Z6748 u77 77),Z2348,Z2348⟩,⟨(R Z3234 u64 64),Z7246,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z755 u77 77),(R Z5009 u15 15),(R Z755 u77 77),(R Z755 u77 77)⟩,⟨(R Z1734 u42 42),Z6002,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2634,(R Z6890 u74 74),Z2634,Z2634⟩,⟨Z3471,(R Z7429 u24 24),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3775,(R (R Z7642 u24 24) u64 64),(R u65 Z31 65)⟩,⟨(R u117 Z1059 117),(R (R Z5296 u48 48) u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1981,Z6330,Z1981,Z1981⟩,⟨(R u117 Z2789 117),(R (R Z7062 u74 74) u77 77),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u78 Z268 78),(R (R Z4162 u48 48) u112 112),(R Z7796 u64 64),(R u78 Z268 78)⟩,⟨Z1211,(R (R (R Z5488 u48 48) u91 91) u112 112),Z1211,Z1211⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u122 122),Z6561,(R (R u106 (R Z2187 u74 74) 106) u122 122),(R (R u106 (R Z2187 u74 74) 106) u122 122)⟩,⟨(R u121 Z3037 121),(R (R Z7169 u64 64) u74 74),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4634 u120 120),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u32 Z1515 32),(R Z5813 u120 120),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2412,Z6785,Z2412,Z2412⟩,⟨Z3291,(R Z7291 u64 64),Z3291,Z3291⟩⟩,⟨⟨Z864,(R Z5058 u91 91),Z864,Z864⟩,⟨Z1790,Z6061,Z1790,Z1790⟩,⟨Z2668,(R (R Z6920 u24 24) u77 77),Z2668,Z2668⟩,⟨Z3536,Z7466,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3803,(R Z7663 u24 24),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1104,(R (R (R Z5333 u26 26) u48 48) u112 112),Z1104,Z1104⟩,⟨Z2013,Z6394,Z2013,Z2013⟩,⟨(R u117 Z2846 117),(R (R Z7083 u24 24) u74 74),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z323,(R (R (R Z4287 u26 26) u48 48) u112 112),(R Z7847 u64 64),Z323⟩,⟨Z1316,Z5540,Z1316,Z1316⟩,⟨Z2222,Z6642,Z2222,Z2222⟩,⟨Z3098,Z7194,Z3098,Z3098⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4672 u48 48) u112 112),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1560 32),(R (R Z5845 u48 48) u112 112),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2447,(R Z6823 u24 24),Z2447,Z2447⟩,⟨Z3353,(R (R (R Z7342 u24 24) u64 64) u77 77),Z3353,Z3353⟩⟩,⟨⟨Z913,(R Z5111 u120 120),Z913,Z913⟩,⟨(R u4 Z1833 4),(R (R Z6122 u24 24) u74 74),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R (R Z2713 u100 100) u120 120),Z6957,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,⟨Z3615,(R Z7501 u24 24),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3859,(R (R Z7686 u24 24) u64 64),(R u68 Z161 68)⟩,⟨Z1124,(R Z5388 u26 26),Z1124,Z1124⟩,⟨Z2034,(R Z6456 u24 24),Z2034,Z2034⟩,⟨(R u57 Z2927 57),(R (R Z7112 u24 24) u74 74),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4344 u48 48) u91 91) u112 112),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u32 Z1399 32),(R (R Z5656 u48 48) u112 112),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R (R Z2268 u42 42) u48 48),Z6725,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R Z3180 u64 64),Z7219,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u78 (R Z702 u77 77) 78),(R (R Z4943 u15 15) u26 26),(R u78 (R Z702 u77 77) 78),(R u78 (R Z702 u77 77) 78)⟩,⟨(R u32 Z1609 32),Z5914,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2575,Z6864,Z2575,Z2575⟩,⟨Z3415,Z7405,Z3415,Z3415⟩⟩,⟨⟨Z966,(R Z5183 u120 120),Z966,Z966⟩,⟨(R u117 Z1913 117),Z6190,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2736 53),(R (R Z6981 u24 24) u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3651,(R Z7551 u64 64),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3733,Z7621,(R u1 Z18 1)⟩,⟨(R u68 Z1016 68),(R (R Z5251 u48 48) u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1965,(R Z6286 u77 77),Z1965,Z1965⟩,⟨(R u53 Z2757 53),(R Z7039 u74 74),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4062 u15 15) u91 91),(R Z7753 u64 64),(R u65 Z213 65)⟩,⟨Z1167,(R Z5422 u91 91),Z1167,Z1167⟩,⟨(R u121 Z2121 121),Z6534,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3002 57),(R Z7146 u74 74),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z514 u15 15),Z4518,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1475,(R (R Z5737 u48 48) u112 112),Z1475,Z1475⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),Z6753,(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,⟨Z3244,Z7255,Z3244,Z3244⟩⟩,⟨⟨(R u78 Z785 78),(R Z5027 u15 15),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R Z1738 u42 42),Z6018,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2646,(R Z6898 u74 74),Z2646,Z2646⟩,⟨Z3489,(R (R Z7433 u24 24) u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3783,(R Z7646 u24 24),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1067 117),(R (R Z5313 u26 26) u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1992,(R Z6346 u64 64),Z1992,Z1992⟩,⟨(R u53 Z2808 53),(R Z7069 u74 74),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z281,(R Z4194 u91 91),(R Z7807 u64 64),Z281⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R (R Z5492 u48 48) u91 91) u112 112),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2196,(R Z6568 u64 64),Z2196,Z2196⟩,⟨(R Z3073 u64 64),(R Z7174 u77 77),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4654 u48 48) u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u78 Z1534 78),(R (R Z5820 u48 48) u112 112),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R (R Z2423 u15 15) u48 48),Z6795,(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u120 120),(R Z7296 u77 77),(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R Z890 u26 26),Z5072,(R Z890 u26 26),(R Z890 u26 26)⟩,⟨Z1805,Z6074,Z1805,Z1805⟩,⟨Z2677,Z6932,Z2677,Z2677⟩,⟨Z3575,Z7472,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3827,(R Z7667 u24 24),(R u4 Z144 4)⟩,⟨Z1110,(R Z5339 u26 26),Z1110,Z1110⟩,⟨Z2021,Z6409,Z2021,Z2021⟩,⟨(R Z2880 u64 64),(R Z7093 u74 74),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z330,(R Z4292 u26 26),Z330,Z330⟩,⟨(R (R Z1337 u74 74) u122 122),(R (R Z5559 u48 48) u112 112),(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,⟨Z2230,Z6662,Z2230,Z2230⟩,⟨(R Z3102 u122 122),Z7200,(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨Z619,Z4682,Z619,Z619⟩,⟨Z1568,(R (R (R Z5849 u48 48) u112 112) u120 120),Z1568,Z1568⟩,⟨(R Z2451 u112 112),(R Z6827 u24 24),(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3372,(R (R Z7376 u64 64) u77 77),Z3372,Z3372⟩⟩,⟨⟨Z917,(R (R Z5141 u48 48) u112 112),Z917,Z917⟩,⟨(R u4 Z1838 4),(R Z6138 u74 74),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R (R Z2718 u100 100) u120 120),Z6965,(R (R Z2718 u100 100) u120 120),(R (R Z2718 u100 100) u120 120)⟩,⟨Z3625,(R Z7506 u24 24),Z3625,Z3625⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3866,(R Z7696 u64 64),(R u68 Z166 68)⟩,⟨Z1128,(R Z5394 u26 26),Z1128,Z1128⟩,⟨(R Z2052 u48 48),(R Z6469 u24 24),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2936 121),(R (R Z7116 u24 24) u74 74),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4362 u91 91),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1418 u26 26),(R (R Z5688 u48 48) u112 112),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R (R Z2293 u100 100) u112 112),(R Z6733 u74 74),(R (R Z2293 u100 100) u112 112),(R (R Z2293 u100 100) u112 112)⟩,⟨Z3199,(R Z7227 u24 24),Z3199,Z3199⟩⟩,⟨⟨Z737,(R (R Z4950 u15 15) u26 26),Z737,Z737⟩,⟨(R (R u32 (R Z1630 u24 24) 32) u64 64),Z5962,(R (R u32 (R Z1630 u24 24) 32) u64 64),(R (R u32 (R Z1630 u24 24) 32) u64 64)⟩,⟨Z2582,(R Z6873 u64 64),Z2582,Z2582⟩,⟨Z3422,Z7412,Z3422,Z3422⟩⟩,⟨⟨Z970,(R Z5199 u26 26),Z970,Z970⟩,⟨Z1924,Z6202,Z1924,Z1924⟩,⟨(R u117 Z2740 117),(R Z7000 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3682,(R Z7567 u24 24),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3739,(R Z7633 u24 24),(R u65 Z23 65)⟩,⟨(R u53 Z1030 53),Z5277,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1971,(R Z6302 u24 24),Z1971,Z1971⟩,⟨(R u53 Z2761 53),(R Z7047 u74 74),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4104 u15 15),(R Z7765 u64 64),(R Z249 u14 14)⟩,⟨Z1175,(R Z5429 u91 91),Z1175,Z1175⟩,⟨(R u121 Z2128 121),Z6542,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3012 57),(R (R Z7157 u64 64) u74 74),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z520,(R (R Z4596 u48 48) u112 112),Z520,Z520⟩,⟨(R Z1496 u77 77),Z5746,(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨Z2382,(R Z6766 u77 77),Z2382,Z2382⟩,⟨Z3254,Z7266,Z3254,Z3254⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5037 u15 15) u48 48) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u106 Z1755 106),(R Z6030 u74 74),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2658,Z6904,Z2658,Z2658⟩,⟨Z3498,Z7438,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3789,(R Z7650 u24 24),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1093,(R (R (R (R Z5320 u26 26) u48 48) u91 91) u112 112),Z1093,Z1093⟩,⟨Z2001,Z6358,Z2001,Z2001⟩,⟨(R u53 Z2818 53),(R Z7074 u74 74),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z306 u15 15),(R (R Z4226 u48 48) u112 112),(R Z7817 u64 64),(R Z306 u15 15)⟩,⟨(R u57 Z1248 57),(R Z5497 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2207,(R Z6600 u64 64),Z2207,Z2207⟩,⟨Z3084,(R Z7181 u77 77),Z3084,Z3084⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4659 u48 48) u112 112) u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u78 Z1545 78),Z5837,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2439,(R Z6805 u64 64),Z2439,Z2439⟩,⟨Z3323,(R (R Z7319 u64 64) u77 77),Z3323,Z3323⟩⟩,⟨⟨Z895,(R (R (R Z5081 u26 26) u48 48) u112 112),Z895,Z895⟩,⟨(R Z1815 u100 100),Z6090,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2683,Z6937,Z2683,Z2683⟩,⟨Z3586,(R Z7478 u64 64),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3832,(R Z7674 u24 24),(R u4 Z152 4)⟩,⟨Z1116,(R Z5367 u26 26),Z1116,Z1116⟩,⟨Z2025,Z6422,Z2025,Z2025⟩,⟨(R (R Z2885 u24 24) u64 64),(R Z7101 u74 74),(R (R Z2885 u24 24) u64 64),(R (R Z2885 u24 24) u64 64)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4303 u26 26),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1346,(R (R Z5567 u48 48) u112 112),Z1346,Z1346⟩,⟨Z2236,Z6702,Z2236,Z2236⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7205,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4727,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1595,Z5854,Z1595,Z1595⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6838 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3380,(R Z7390 u77 77),Z3380,Z3380⟩⟩,⟨⟨Z940,(R (R Z5165 u48 48) u112 112),Z940,Z940⟩,⟨(R u53 Z1879 53),(R Z6162 u74 74),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2724 53),(R Z6973 u24 24),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3637,Z7512,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u100 100),Z3875,Z7710,(R (R u68 Z174 68) u100 100)⟩,⟨(R Z1153 u24 24),(R (R (R (R Z5399 u26 26) u48 48) u112 112) u120 120),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R Z6492 u24 24) u64 64),(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨(R u121 Z2940 121),(R Z7121 u74 74),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z387,(R (R Z4396 u48 48) u112 112),Z387,Z387⟩,⟨(R (R Z1442 u91 91) u96 96),(R (R Z5692 u48 48) u112 112),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨Z2308,(R Z6737 u74 74),Z2308,Z2308⟩,⟨(R Z3207 u122 122),(R Z7231 u24 24),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨Z741,(R (R (R (R Z4959 u15 15) u48 48) u91 91) u112 112),Z741,Z741⟩,⟨Z1680,Z5978,Z1680,Z1680⟩,⟨Z2599,(R Z6882 u64 64),Z2599,Z2599⟩,⟨Z3428,Z7421,Z3428,Z3428⟩⟩,⟨⟨(R u4 Z984 4),(R Z5203 u26 26),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1937,Z6226,Z1937,Z1937⟩,⟨(R u117 Z2744 117),(R Z7015 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3689,(R Z7576 u24 24),Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3722,Z7588,(R u1 Z9 1)⟩,⟨(R u68 Z1004 68),(R Z5217 u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1948,(R Z6253 u77 77),Z1948,Z1948⟩,⟨(R u117 Z2750 117),(R Z7026 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z182 1),Z3880,(R Z7726 u64 64),(R u1 Z182 1)⟩,⟨Z1160,(R Z5405 u26 26),Z1160,Z1160⟩,⟨Z2083,Z6510,Z2083,Z2083⟩,⟨(R (R u121 Z2945 121) u122 122),(R Z7128 u74 74),(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R u65 Z427 65),Z4414,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1447,(R (R Z5718 u48 48) u112 112),Z1447,Z1447⟩,⟨(R Z2345 u77 77),(R Z6743 u74 74),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3231,Z7238,Z3231,Z3231⟩⟩,⟨⟨(R Z752 u77 77),(R (R (R Z4995 u15 15) u48 48) u112 112),(R Z752 u77 77),(R Z752 u77 77)⟩,⟨Z1706,Z5990,Z1706,Z1706⟩,⟨(R Z2611 u122 122),(R Z6887 u74 74),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3446,(R Z7426 u24 24),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3756,(R Z7639 u24 24),(R u65 Z28 65)⟩,⟨(R u117 Z1053 117),(R (R Z5293 u48 48) u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1976,Z6318,Z1976,Z1976⟩,⟨(R u117 Z2786 117),(R (R (R Z7056 u24 24) u74 74) u77 77),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u78 Z262 78),(R Z4130 u91 91),Z7785,(R u78 Z262 78)⟩,⟨Z1180,(R Z5476 u91 91),Z1180,Z1180⟩,⟨(R (R u106 Z2183 106) u122 122),Z6554,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R u121 Z3027 121),(R (R Z7162 u64 64) u74 74),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z541,Z4626,Z541,Z541⟩,⟨(R u32 Z1502 32),(R (R Z5799 u48 48) u112 112),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u106 (R u78 Z2393 78) 106),(R Z6781 u24 24),(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨Z3260,Z7281,Z3260,Z3260⟩⟩,⟨⟨(R u65 Z851 65),(R Z5044 u15 15),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1787,Z6050,Z1787,Z1787⟩,⟨Z2665,Z6913,Z2665,Z2665⟩,⟨Z3528,(R Z7460 u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3799,(R Z7658 u24 24),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1100 u24 24),(R Z5329 u26 26),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2009,Z6374,Z2009,Z2009⟩,⟨(R u117 Z2843 117),(R Z7079 u74 74),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z317,(R (R Z4256 u26 26) u91 91),(R Z7839 u64 64),Z317⟩,⟨(R u121 Z1280 121),Z5534,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2219,Z6622,Z2219,Z2219⟩,⟨Z3095,Z7189,Z3095,Z3095⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4666 u48 48) u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1555 32),(R (R Z5842 u48 48) u112 112),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2444,(R Z6820 u24 24),Z2444,Z2444⟩,⟨Z3341,(R (R Z7337 u24 24) u77 77),Z3341,Z3341⟩⟩,⟨⟨Z905,(R Z5100 u91 91),Z905,Z905⟩,⟨(R u4 Z1827 4),(R Z6110 u74 74),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2696,Z6948,Z2696,Z2696⟩,⟨Z3596,(R Z7488 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3841,(R (R Z7681 u24 24) u64 64),(R u4 Z157 4)⟩,⟨Z1121,(R (R (R Z5383 u26 26) u48 48) u112 112),Z1121,Z1121⟩,⟨Z2030,(R Z6450 u24 24),Z2030,Z2030⟩,⟨(R u57 Z2920 57),(R (R Z7109 u24 24) u74 74),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4322 u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1364,Z5572,Z1364,Z1364⟩,⟨(R (R Z2264 u42 42) u48 48),Z6718,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7215 u24 24),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 (R (R Z699 u74 74) u77 77) 78),(R Z4931 u15 15),(R u78 (R (R Z699 u74 74) u77 77) 78),(R u78 (R (R Z699 u74 74) u77 77) 78)⟩,⟨(R Z1603 u96 96),Z5862,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6857,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3390,Z7400,Z3390,Z3390⟩⟩,⟨⟨Z950,(R (R Z5176 u48 48) u112 112),Z950,Z950⟩,⟨(R u117 Z1907 117),Z6178,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2731 53),(R Z6978 u24 24),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3645,(R Z7538 u64 64),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3729,(R Z7604 u64 64),(R u1 Z13 1)⟩,⟨(R u68 Z1012 68),(R Z5231 u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1962,(R Z6266 u77 77),Z1962,Z1962⟩,⟨(R u53 Z2754 53),(R Z7036 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3884,Z7742,(R u65 Z202 65)⟩,⟨Z1164,(R Z5411 u26 26),Z1164,Z1164⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6531 u64 64),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z2999,(R Z7137 u74 74),Z2999,Z2999⟩⟩,⟨⟨(R (R (R Z465 u14 14) u26 26) u42 42),(R Z4498 u120 120),(R (R (R Z465 u14 14) u26 26) u42 42),(R (R (R Z465 u14 14) u26 26) u42 42)⟩,⟨Z1471,(R (R (R Z5734 u48 48) u112 112) u120 120),Z1471,Z1471⟩,⟨Z2356,Z6749,Z2356,Z2356⟩,⟨(R Z3235 u64 64),(R Z7247 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z757 u77 77),(R Z5010 u15 15),(R Z757 u77 77),(R Z757 u77 77)⟩,⟨Z1735,Z6006,Z1735,Z1735⟩,⟨Z2635,(R Z6892 u74 74),Z2635,Z2635⟩,⟨Z3472,(R Z7430 u24 24),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3776,(R Z7643 u24 24),(R u65 Z32 65)⟩,⟨(R u117 Z1062 117),(R (R Z5297 u48 48) u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1982,Z6334,Z1982,Z1982⟩,⟨(R Z2805 u120 120),(R (R Z7066 u74 74) u77 77),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u78 Z269 78),Z4166,Z7797,(R u78 Z269 78)⟩,⟨(R Z1229 u96 96),(R (R (R Z5489 u48 48) u91 91) u112 112),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u122 122),Z6562,(R (R u106 (R Z2188 u74 74) 106) u122 122),(R (R u106 (R Z2188 u74 74) 106) u122 122)⟩,⟨(R u121 Z3039 121),(R (R Z7171 u64 64) u74 74),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z546,(R Z4636 u120 120),Z546,Z546⟩,⟨Z1531,(R (R Z5817 u48 48) u112 112),Z1531,Z1531⟩,⟨Z2413,Z6787,Z2413,Z2413⟩,⟨(R (R Z3312 u96 96) u120 120),(R Z7292 u64 64),(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨(R Z885 u26 26),Z5059,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1791,Z6062,Z1791,Z1791⟩,⟨Z2671,(R Z6921 u77 77),Z2671,Z2671⟩,⟨Z3538,(R Z7467 u64 64),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3806,(R Z7664 u24 24),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1105,(R Z5334 u26 26),Z1105,Z1105⟩,⟨Z2014,(R Z6398 u64 64),Z2014,Z2014⟩,⟨(R u117 Z2847 117),(R Z7084 u74 74),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z327,(R (R (R Z4288 u26 26) u48 48) u112 112),(R Z7851 u64 64),Z327⟩,⟨Z1319,(R (R Z5552 u48 48) u112 112),Z1319,Z1319⟩,⟨Z2223,Z6646,Z2223,Z2223⟩,⟨(R Z3099 u122 122),Z7195,(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨(R u68 Z592 68),Z4674,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1562 32),(R (R Z5846 u48 48) u112 112),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R Z2448 u112 112),(R Z6824 u24 24),(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨Z3355,(R (R Z7352 u64 64) u77 77),Z3355,Z3355⟩⟩,⟨⟨Z914,Z5114,Z914,Z914⟩,⟨(R u4 Z1834 4),(R Z6126 u74 74),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R (R Z2715 u100 100) u120 120),(R Z6958 u64 64),(R (R Z2715 u100 100) u120 120),(R (R Z2715 u100 100) u120 120)⟩,⟨Z3617,(R Z7502 u24 24),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3860,(R (R Z7687 u24 24) u64 64),(R u68 Z162 68)⟩,⟨Z1125,(R Z5389 u26 26),Z1125,Z1125⟩,⟨Z2040,(R Z6458 u24 24),Z2040,Z2040⟩,⟨(R u57 Z2928 57),(R (R Z7113 u24 24) u74 74),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4346 u91 91),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u32 Z1400 32),(R (R Z5673 u48 48) u112 112),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u106 Z2271 106),(R Z6730 u64 64),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R Z3181 u64 64),Z7220,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u78 (R (R Z703 u74 74) u77 77) 78),(R (R Z4944 u15 15) u26 26),(R u78 (R (R Z703 u74 74) u77 77) 78),(R u78 (R (R Z703 u74 74) u77 77) 78)⟩,⟨(R u32 Z1612 32),Z5947,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2576,(R Z6868 u64 64),Z2576,Z2576⟩,⟨Z3417,Z7409,Z3417,Z3417⟩⟩,⟨⟨(R Z967 u91 91),Z5186,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 Z1914 117),Z6193,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2737 117),Z6986,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3671,Z7552,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3735,(R Z7622 u64 64),(R u65 Z20 65)⟩,⟨Z1018,(R (R Z5261 u48 48) u112 112),Z1018,Z1018⟩,⟨Z1966,(R (R Z6290 u64 64) u77 77),Z1966,Z1966⟩,⟨(R u53 Z2758 53),(R (R Z7041 u24 24) u74 74),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4066 u15 15),Z7757,(R u65 Z214 65)⟩,⟨Z1169,(R Z5423 u91 91),Z1169,Z1169⟩,⟨(R u121 Z2123 121),Z6537,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3003 57),(R (R Z7151 u64 64) u74 74),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4526 u48 48) u112 112),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1478,Z5741,Z1478,Z1478⟩,⟨(R u106 Z2379 106),Z6758,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3245,(R Z7256 u64 64),Z3245,Z3245⟩⟩,⟨⟨(R u78 Z786 78),(R (R (R Z5029 u15 15) u48 48) u112 112),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u106 Z1743 106),Z6022,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2647,(R Z6899 u74 74),Z2647,Z2647⟩,⟨Z3491,Z7435,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3784,(R Z7647 u24 24),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1069 117),(R (R Z5316 u26 26) u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1995,(R Z6348 u64 64),Z1995,Z1995⟩,⟨(R u53 Z2809 53),(R (R Z7070 u24 24) u74 74),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z302 u15 15),Z4198,Z7810,(R Z302 u15 15)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R (R Z5493 u48 48) u91 91) u112 112),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2198,Z6570,Z2198,Z2198⟩,⟨(R Z3074 u64 64),(R (R Z7176 u24 24) u77 77),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4655 u48 48) u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u78 Z1536 78),(R (R Z5821 u48 48) u112 112),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R (R Z2425 u15 15) u48 48),Z6800,(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),(R Z7301 u77 77),(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z891,(R Z5074 u26 26),Z891,Z891⟩,⟨Z1808,Z6078,Z1808,Z1808⟩,⟨Z2678,Z6933,Z2678,Z2678⟩,⟨Z3577,(R Z7473 u64 64),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3828,(R Z7671 u24 24),(R u4 Z145 4)⟩,⟨Z1113,(R (R (R Z5356 u26 26) u48 48) u112 112),Z1113,Z1113⟩,⟨Z2022,Z6410,Z2022,Z2022⟩,⟨(R (R Z2881 u24 24) u64 64),(R (R Z7094 u64 64) u74 74),(R (R Z2881 u24 24) u64 64),(R (R Z2881 u24 24) u64 64)⟩⟩,⟨⟨Z332,(R Z4296 u26 26),Z332,Z332⟩,⟨(R (R Z1338 u74 74) u122 122),(R Z5562 u120 120),(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨Z2233,Z6666,Z2233,Z2233⟩,⟨(R Z3104 u122 122),(R Z7201 u64 64),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4694 u120 120),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1571,(R (R Z5850 u48 48) u112 112),Z1571,Z1571⟩,⟨Z2507,(R (R Z6828 u24 24) u64 64),Z2507,Z2507⟩,⟨Z3373,(R (R Z7382 u64 64) u77 77),Z3373,Z3373⟩⟩,⟨⟨Z922,Z5142,Z922,Z922⟩,⟨Z1871,(R Z6142 u74 74),Z1871,Z1871⟩,⟨(R u53 Z2721 53),(R Z6970 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3632,(R Z7509 u24 24),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3868,Z7699,(R u68 Z168 68)⟩,⟨Z1129,(R Z5395 u26 26),Z1129,Z1129⟩,⟨Z2053,(R Z6470 u24 24),Z2053,Z2053⟩,⟨(R u121 Z2937 121),(R (R (R Z7117 u24 24) u64 64) u74 74),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4374,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1435,(R (R (R Z5689 u48 48) u112 112) u120 120),Z1435,Z1435⟩,⟨Z2295,(R Z6734 u74 74),Z2295,Z2295⟩,⟨Z3200,(R Z7228 u24 24),Z3200,Z3200⟩⟩,⟨⟨Z738,(R (R Z4951 u15 15) u26 26),Z738,Z738⟩,⟨(R (R u32 (R Z1632 u24 24) 32) u64 64),(R Z5966 u77 77),(R (R u32 (R Z1632 u24 24) 32) u64 64),(R (R u32 (R Z1632 u24 24) 32) u64 64)⟩,⟨Z2583,Z6876,Z2583,Z2583⟩,⟨Z3424,Z7415,Z3424,Z3424⟩⟩,⟨⟨(R u4 Z973 4),(R Z5200 u26 26),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1928,Z6206,Z1928,Z1928⟩,⟨(R u117 Z2741 117),Z7003,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3683,(R Z7568 u24 24),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3745,(R Z7635 u24 24),(R u65 Z24 65)⟩,⟨(R u53 Z1032 53),(R (R Z5278 u48 48) u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1972,Z6306,Z1972,Z1972⟩,⟨(R u53 Z2762 53),(R Z7048 u74 74),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4110 u15 15),(R Z7767 u64 64),(R Z250 u14 14)⟩,⟨Z1176,(R (R (R Z5447 u48 48) u91 91) u112 112),Z1176,Z1176⟩,⟨(R u106 Z2163 106),Z6545,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 Z3013 57),(R Z7158 u74 74),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z523,(R Z4606 u120 120),Z523,Z523⟩,⟨(R Z1497 u77 77),(R (R Z5789 u48 48) u112 112),(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨(R u78 Z2383 78),(R (R Z6767 u24 24) u77 77),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3256,(R Z7271 u64 64),Z3256,Z3256⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R (R Z5038 u15 15) u48 48) u112 112) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1761 u100 100),Z6034,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2659,(R Z6905 u24 24),Z2659,Z2659⟩,⟨Z3500,Z7442,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3791,(R (R Z7651 u24 24) u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1095,(R (R Z5321 u26 26) u91 91),Z1095,Z1095⟩,⟨Z2003,Z6361,Z2003,Z2003⟩,⟨(R u53 Z2819 53),(R Z7075 u74 74),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z307 u15 15),Z4230,(R Z7822 u64 64),(R Z307 u15 15)⟩,⟨(R u121 Z1268 121),(R (R Z5499 u91 91) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2210,Z6602,Z2210,Z2210⟩,⟨Z3085,(R Z7182 u77 77),Z3085,Z3085⟩⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4660 u48 48) u112 112) u120 120),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u78 Z1546 78),(R (R Z5838 u48 48) u112 112),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2440,(R Z6806 u24 24),Z2440,Z2440⟩,⟨Z3327,(R (R Z7332 u24 24) u77 77),Z3327,Z3327⟩⟩,⟨⟨Z897,(R Z5086 u26 26),Z897,Z897⟩,⟨(R Z1816 u100 100),Z6094,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2684,Z6940,Z2684,Z2684⟩,⟨Z3589,Z7481,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3833,(R Z7675 u24 24),(R u4 Z153 4)⟩,⟨Z1117,(R Z5368 u26 26),Z1117,Z1117⟩,⟨Z2026,Z6426,Z2026,Z2026⟩,⟨(R u57 Z2914 57),(R Z7103 u74 74),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4306 u26 26),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1347,(R (R (R Z5568 u48 48) u112 112) u120 120),Z1347,Z1347⟩,⟨Z2238,(R Z6710 u64 64),Z2238,Z2238⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7207,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4907 u15 15),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1599,Z5855,Z1599,Z1599⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6842,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3382,(R (R Z7394 u64 64) u77 77),Z3382,Z3382⟩⟩,⟨⟨Z941,(R (R Z5172 u48 48) u112 112),Z941,Z941⟩,⟨(R u53 Z1885 53),(R (R Z6166 u64 64) u74 74),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2725 53),(R Z6974 u24 24),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3639,Z7516,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z175,Z3876,Z7712,Z175⟩,⟨(R Z1154 u24 24),(R (R (R Z5400 u26 26) u48 48) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R Z2078 u100 100) u112 112),Z6493,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R u121 Z2941 121),(R Z7122 u74 74),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4398,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1443 u91 91) u96 96),Z5693,(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨Z2316,(R Z6739 u74 74),Z2316,Z2316⟩,⟨Z3208,(R Z7232 u24 24),Z3208,Z3208⟩⟩,⟨⟨Z748,(R (R Z4960 u15 15) u91 91),Z748,Z748⟩,⟨(R u65 Z1689 65),(R Z5981 u24 24),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2602,(R Z6883 u64 64),Z2602,Z2602⟩,⟨Z3430,(R Z7422 u64 64),Z3430,Z3430⟩⟩,⟨⟨(R u4 Z986 4),(R Z5205 u26 26),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1939,(R Z6234 u77 77),Z1939,Z1939⟩,⟨(R u117 Z2745 117),Z7017,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3691,(R (R Z7577 u24 24) u64 64),Z3691,Z3691⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37553 ok37553)
