import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s24783 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227975) (lf 90117) (lf 90117)) (node (lf 6715398561535624495238) (lf 1135001672419491884) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1597507) (lf 1135039055815114836) (lf 1597507) (lf 1597507)) (node (lf 66527500755045) (lf 7674728321559367811092) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1646761) (lf 3219847) (lf 1646761) (lf 1646761)) (node (lf 8707709976289488437388) (lf 136351522422836) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 51132458639373) (lf 1022408385615937568) (lf 51132458639373) (lf 51132458639373)) (node (lf 1957999) (lf 118757993938976) (lf 1957999) (lf 1957999))) (node (node (lf 14161240211) (lf 100064484294710) (lf 14161240211) (lf 14161240211)) (node (lf 31339638579221) (lf 688204) (lf 31339638579221) (lf 31339638579221)) (node (lf 118211661586583) (lf 1044959920871243838) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443547829) (lf 118759604551736) (lf 16443547829) (lf 16443547829))) (node (node (lf 2214813711) (lf 138547391594574) (lf 2214813711) (lf 2214813711)) (node (lf 136901614297257) (lf 117653516173388) (lf 136901614297257) (lf 136901614297257)) (node (lf 8523571287) (lf 5903633721598635327502) (lf 8523571287) (lf 8523571287)) (lf 3293449))) (node (node (node (lf 1335431) (lf 3178841) (lf 1335431) (lf 1335431)) (node (lf 11342766245) (lf 8043591159733843034158) (lf 11342766245) (lf 11342766245)) (node (lf 1026930679425286276) (lf 9372081028500401651824) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136904835899561) (lf 91269531746326) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1155085) (lf 8926117895) (lf 1155085) (lf 1155085)) (node (lf 97318524477583) (lf 102266795671606) (lf 97318524477583) (lf 97318524477583)) (node (lf 62128917192783) (lf 1044959919126413348) (lf 62128917192783) (lf 62128917192783)) (node (lf 17114718383) (lf 107763145932836) (lf 17114718383) (lf 17114718383))) (node (node (lf 7896026202252887867526) (lf 1089612) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103916265447589) (lf 16107044942) (lf 103916265447589) (lf 103916265447589)) (node (lf 103972048137830297584074776) (lf 15235481688) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 13872496543863466033208) (lf 118759872987196) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 516119) (lf 139646903238740) (lf 516119) (lf 516119)) (node (lf 94905178115550791936065562) (lf 1008926169741606988) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332555800609) (lf 90169483231246) (lf 53332555800609) (lf 53332555800609)) (lf 3244321))) (node (node (node (lf 1351813) (lf 3514795) (lf 1351813) (lf 1351813)) (node (lf 90067113590792198824411146) (lf 1008901980485681198) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 4899528773) (lf 1130485979371716622) (lf 4899528773) (lf 4899528773)) (node (lf 614443) (lf 10067083286) (lf 614443) (lf 614443))) (node (node (lf 3288473615) (lf 1144008871808172037) (lf 3288473615) (lf 3288473615)) (node (lf 62125695672361) (lf 9371972910223507357750) (lf 62125695672361) (lf 62125695672361)) (node (lf 5839167571) (lf 15235072038) (lf 5839167571) (lf 5839167571)) (node (lf 974931) (lf 104464745218086) (lf 974931) (lf 974931))) (node (node (lf 14563877015) (lf 15301910628) (lf 14563877015) (lf 14563877015)) (node (lf 31339772698647) (lf 136353804124246) (lf 31339772698647) (lf 31339772698647)) (node (lf 6241869851) (lf 675616916093714444) (lf 6241869851) (lf 6241869851)) (node (lf 1007675) (lf 114362497499206) (lf 1007675) (lf 1007675))) (node (node (lf 55528894308389) (lf 1144040758250029158) (lf 55528894308389) (lf 55528894308389)) (node (lf 1423205656064114732) (lf 136347495596110) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 1859779) (lf 846754801445732366) (lf 1859779) (lf 1859779)) (lf 3522863))) (node (node (node (lf 598041) (lf 3375473) (lf 598041) (lf 598041)) (node (lf 90673421238059478307651620) (lf 8855464071760653877294) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15638012101) (lf 124804502618132) (lf 15638012101) (lf 15638012101)) (node (lf 7584194661) (lf 114359544709146) (lf 7584194661) (lf 7584194661))) (node (node (lf 14027071633) (lf 98964972666932) (lf 14027071633) (lf 14027071633)) (node (lf 1080961228892078224) (lf 139650460008506) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 48933972254741) (lf 882806688678707256) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007157) (lf 972874282710007856) (lf 2007157) (lf 2007157))) (node (node (lf 10805797013) (lf 17046757502) (lf 10805797013) (lf 10805797013)) (node (lf 855785096552530086) (lf 126459138850916) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 68725987057749) (lf 101164465455116) (lf 68725987057749) (lf 68725987057749)) (lf 17114808558)) (node (node (lf 8412526037914533249156) (lf 11543363628) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4228341807) (lf 1144040757645852750) (lf 4228341807) (lf 4228341807)) (node (lf 9003074083391570215076) (lf 127552879132686) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3391803)))) (node (node (node (node (lf 155659) (lf 3440973) (lf 155659) (lf 155659)) (node (lf 8486322024707295297670) (lf 1035922479140995116) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13624713411) (lf 8265123247394833252438) (lf 13624713411) (lf 13624713411)) (node (lf 66528037642341) (lf 118757188632596) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1812045835) (lf 3441021) (lf 1812045835) (lf 1812045835)) (node (lf 26941189349391) (lf 1035926877187440692) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535523139655) (lf 1044959918857977888) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584210991) (lf 91270471270436) (lf 7584210991) (lf 7584210991))) (node (node (lf 10182836929063844724740) (lf 1135007170716205110) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 33538930286613) (lf 15301640268) (lf 33538930286613) (lf 33538930286613)) (node (lf 118761685827734) (lf 1022435875957178438) (lf 118761685827734) (lf 118761685827734)) (node (lf 8121147479) (lf 855787289467928636) (lf 8121147479) (lf 8121147479))) (node (node (lf 270359) (lf 117656670355540) (lf 270359) (lf 270359)) (node (lf 833265998702641304) (lf 131948912164940) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1040475) (lf 82472901722126) (lf 1040475) (lf 1040475)) (lf 3244301))) (node (node (node (lf 1597579) (lf 3293529) (lf 1597579) (lf 1597579)) (node (lf 11879653541) (lf 11677581358) (lf 11879653541) (lf 11879653541)) (node (lf 56630151028807) (lf 1022407284762116108) (lf 56630151028807) (lf 56630151028807)) (node (lf 9150666052579048063144) (lf 101165136543766) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 11610988683) (lf 11543814188) (lf 11610988683) (lf 11610988683)) (node (lf 131403519221903) (lf 119858981978166) (lf 131403519221903) (lf 131403519221903)) (node (lf 101553310987325458780586000) (lf 1022418281623388198) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 13577312605488510992464) (lf 11006607396) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1677910037) (lf 1105998) (lf 1677910037) (lf 1677910037)) (node (lf 134702591025301) (lf 14362001492) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709622509721) (lf 2056284) (lf 123709622509721) (lf 123709622509721)) (node (lf 136905641238713) (lf 114361960628286) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1297089471455625232) (lf 1026938371845161046) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 105015911276699) (lf 1135026961187029068) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101264080) (lf 91268994875406) (lf 15101264080) (lf 15101264080)) (lf 3309861))) (node (node (node (lf 188423) (lf 3457381) (lf 188423) (lf 188423)) (node (lf 11745452195) (lf 1116988373153202222) (lf 11745452195) (lf 11745452195)) (node (lf 5436416069) (lf 1130512367651176462) (lf 5436416069) (lf 5436416069)) (node (lf 1941707) (lf 91269800181786) (lf 1941707) (lf 1941707))) (node (node (lf 5435957261) (lf 11678048302) (lf 5435957261) (lf 5435957261)) (node (lf 11216124826914795094032) (lf 9372026953419035902006) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14430134467) (lf 882802292242808880) (lf 14430134467) (lf 14430134467)) (node (lf 111830139851395718072385586) (lf 7969822198936891752496) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12416458905) (lf 15436144742) (lf 12416458905) (lf 12416458905)) (node (lf 93696104730989123407855638) (lf 125358956118106) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 137453652033738) (lf 7010501415318493364236) (lf 137453652033738) (lf 137453652033738)) (node (lf 2056379) (lf 118761215164496) (lf 2056379) (lf 2056379))) (node (node (lf 88255274414891845003001860) (lf 1144050653250650119) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12685107373) (lf 1080981565829988430) (lf 12685107373) (lf 12685107373)) (node (lf 57731139018789) (lf 855762000700489742) (lf 57731139018789) (lf 57731139018789)) (lf 3424565))) (node (node (node (lf 1253511) (lf 3482023) (lf 1253511) (lf 1253511)) (node (lf 95119232770189) (lf 9371981913024715604014) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663051) (lf 1130494776001740822) (lf 1663051) (lf 1663051)) (node (lf 8389501029) (lf 91270202834976) (lf 8389501029) (lf 8389501029))) (node (node (lf 1543675923) (lf 1080962875541815348) (lf 1543675923) (lf 1543675923)) (node (lf 3557187619) (lf 1144016568389828666) (lf 3557187619) (lf 3557187619)) (node (lf 102762974708232082422267924) (lf 101161714286648) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8121131061) (lf 8560136028093227171896) (lf 8121131061) (lf 8121131061))) (node (node (lf 12684845205) (lf 117656804573260) (lf 12684845205) (lf 12684845205)) (node (lf 1515577) (lf 139653278580836) (lf 1515577) (lf 1515577)) (node (lf 12839492374438441861204) (lf 103363488743436) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 140204511707326)) (node (node (lf 56628003282983) (lf 123156845821996) (lf 56628003282983) (lf 56628003282983)) (node (lf 69823216672815) (lf 1135024762163740756) (lf 69823216672815) (lf 69823216672815)) (node (lf 108203214782563847118798886) (lf 720657310414012436) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3522875)))) (node (node (node (node (lf 548899) (lf 3211601) (lf 548899) (lf 548899)) (node (lf 3825541159) (lf 9371909854331165917228) (lf 3825541159) (lf 3825541159)) (node (lf 8338874188302428700867) (lf 9371954913417183887446) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66528037642281) (lf 5903651740395191353366) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10403029131) (lf 3359103) (lf 10403029131) (lf 10403029131)) (node (lf 34637770711055) (lf 1135006070466002996) (lf 34637770711055) (lf 34637770711055)) (node (lf 7449747535) (lf 1022413883442593828) (lf 7449747535) (lf 7449747535)) (node (lf 8523735119) (lf 96768029491236) (lf 8523735119) (lf 8523735119))) (node (node (lf 12147957909) (lf 12483354682) (lf 12147957909) (lf 12147957909)) (node (lf 93091568025198314593337380) (lf 16912449612) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 66526426882133) (lf 16845946950) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986798679) (lf 107764756545596) (lf 7986798679) (lf 7986798679))) (node (node (lf 1812127759) (lf 123154362794068) (lf 1812127759) (lf 1812127759)) (node (lf 1116994424628641944) (lf 119852807913548) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1040463) (lf 84671925010446) (lf 1040463) (lf 1040463)) (lf 3162383))) (node (node (node (lf 7158066364012550996100) (lf 3440987) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637815465) (lf 123156980039726) (lf 15637815465) (lf 15637815465)) (node (lf 127008023060679) (lf 1022421578413490188) (lf 127008023060679) (lf 127008023060679)) (node (lf 9150666052578913616040) (lf 103364159832086) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 81605370723237347941498886) (lf 963864884028997637) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8781442908838841073806) (lf 138550679928886) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 132506252353681) (lf 1130507971215212582) (lf 132506252353681) (lf 132506252353681)) (node (lf 1085498367919587536) (lf 96768163708966) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 3825410069) (lf 14362001413) (lf 3825410069) (lf 3825410069)) (node (lf 9002857885867424759972) (lf 16107044948) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 136904298930329) (lf 5903597691702104670220) (lf 136904298930329) (lf 136904298930329)) (node (lf 136905574121656) (lf 8560181070686570725444) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 1335331) (lf 1135026961925505114) (lf 1335331) (lf 1335331)) (node (lf 9224218816401005428890) (lf 1135032458745249868) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123709555343520) (lf 7231916388498450808846) (lf 123709555343520) (lf 123709555343520)) (lf 3375405))) (node (node (node (lf 1237127) (lf 3408231) (lf 1237127) (lf 1237127)) (node (lf 1417261) (lf 1144009971320127534) (lf 1417261) (lf 1417261)) (node (lf 7047094345) (lf 1022407285298987028) (lf 7047094345) (lf 7047094345)) (node (lf 1958091) (lf 792718202986954778) (lf 1958091) (lf 1958091))) (node (node (lf 9731956877) (lf 981880382318559239) (lf 9731956877) (lf 9731956877)) (node (lf 132503030849681) (lf 117660227125306) (lf 132503030849681) (lf 132503030849681)) (node (lf 981902380672499858) (lf 124806381666352) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2007219) (lf 103365904662576) (lf 2007219) (lf 2007219))) (node (node (lf 6107389979) (lf 16644087928) (lf 6107389979) (lf 6107389979)) (node (lf 101717107957911) (lf 138553095848026) (lf 101717107957911) (lf 101717107957911)) (node (lf 1126020317460381850) (lf 7010555458514021908492) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 14020088513050138345532) (lf 14496268376) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 99517413499043) (lf 783720898263105580) (lf 99517413499043) (lf 99517413499043)) (node (lf 139100905971885) (lf 1080983764853276750) (lf 139100905971885) (lf 139100905971885)) (node (lf 134705812644037) (lf 882783598464761870) (lf 134705812644037) (lf 134705812644037)) (lf 3424567))) (node (node (node (lf 1253509) (lf 3252619) (lf 1253509) (lf 1253509)) (node (lf 103915728511117) (lf 12080218164) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698504331) (lf 1130512368188047382) (lf 14698504331) (lf 14698504331)) (node (lf 8389500973) (lf 7969822190140798730272) (lf 8389500973) (lf 8389500973))) (node (node (lf 10134659219) (lf 1144013270459334708) (lf 10134659219) (lf 10134659219)) (node (lf 12148170915) (lf 8855419042361449857082) (lf 12148170915) (lf 12148170915)) (node (lf 5973401671) (lf 1022425979681292348) (lf 5973401671) (lf 5973401671)) (node (lf 7852564565) (lf 7674728341350577111096) (lf 7852564565) (lf 7852564565))) (node (node (lf 12684894349) (lf 139646903238732) (lf 12684894349) (lf 12684894349)) (node (lf 66524279136281) (lf 139653412798566) (lf 66524279136281) (lf 66524279136281)) (node (lf 794715) (lf 107761535320076) (lf 794715) (lf 794715)) (lf 3416479)) (node (node (lf 88859811120682653817520134) (lf 138550008840236) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140200551866551) (lf 1135026961187029076) (lf 140200551866551) (lf 140200551866551)) (node (lf 128108608413863) (lf 792714904452071444) (lf 128108608413863) (lf 128108608413863)) (lf 3350935)))) (node (node (node (node (lf 1335429) (lf 3375445) (lf 1335429) (lf 1335429)) (node (lf 7046766629) (lf 9298167914032467279916) (lf 7046766629) (lf 7046766629)) (node (lf 97926090784102505085681668) (lf 9372026973210245202010) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 136905372803301) (lf 720658409925640214) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11476787339) (lf 3473791) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943850287122137102) (lf 1135006070466052148) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1712209) (lf 1022421580024102948) (lf 1712209) (lf 1712209)) (node (lf 17114734831) (lf 103365099356196) (lf 17114734831) (lf 17114734831))) (node (node (lf 5838921751) (lf 1026922978548154426) (lf 5838921751) (lf 5838921751)) (node (lf 101716973740197) (lf 14630469710) (lf 101716973740197) (lf 101716973740197)) (node (lf 66526426865689) (lf 13959454800) (lf 66526426865689) (lf 66526426865689)) (node (lf 66528440164409) (lf 936852082760745020) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 221199) (lf 131950321729620) (lf 221199) (lf 221199)) (node (lf 33539064487979) (lf 136347495596108) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510321697) (lf 720654011879129102) (lf 6510321697) (lf 6510321697)) (lf 3293461))) (node (node (node (lf 303109) (lf 3195229) (lf 303109) (lf 303109)) (node (lf 3020251171) (lf 136351119769646) (lf 3020251171) (lf 3020251171)) (node (lf 8486466154191170060422) (lf 124803965747212) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 892971) (lf 107762206408726) (lf 892971) (lf 892971))) (node (node (lf 95667109314694) (lf 1080958476085460997) (lf 95667109314694) (lf 95667109314694)) (node (lf 1450033) (lf 1144014369366589494) (lf 1450033) (lf 1450033)) (node (lf 131956429430928) (lf 936839988602601510) (lf 131956429430928) (lf 131956429430928)) (node (lf 1085498367650955440) (lf 101166210285606) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 5973155865) (lf 14630838362) (lf 5973155865) (lf 5973155865)) (node (lf 9002857885867424645268) (lf 119861129461846) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1117012018962432152) (lf 6051198665889813790732) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 2056315) (lf 118760409858116) (lf 2056315) (lf 2056315))) (node (node (lf 12013854883) (lf 1144037459110920199) (lf 12013854883) (lf 12013854883)) (node (lf 68723570860085) (lf 1135039055815114828) (lf 68723570860085) (lf 68723570860085)) (node (lf 843875) (lf 7010591488410552565774) (lf 843875) (lf 843875)) (lf 3359023))) (node (node (node (lf 598023) (lf 3359083) (lf 598023) (lf 598023)) (node (lf 33538393350181) (lf 9298140893534214635566) (lf 33538393350181) (lf 33538393350181)) (node (lf 14564270279) (lf 1022421578950361108) (lf 14564270279) (lf 14564270279)) (node (lf 2056363) (lf 103364428267546) (lf 2056363) (lf 2056363))) (node (node (lf 10805715085) (lf 819754097153851444) (lf 10805715085) (lf 10805715085)) (node (lf 1080961229026328744) (lf 126456320278586) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 51132995625029) (lf 11812167728) (lf 51132995625029) (lf 51132995625029)) (node (lf 1859795) (lf 107763951239216) (lf 1859795) (lf 1859795))) (node (node (lf 14698111115) (lf 16912539772) (lf 14698111115) (lf 14698111115)) (node (lf 105015642841255) (lf 131956428636256) (lf 105015642841255) (lf 105015642841255)) (node (lf 51133398294605) (lf 96766418878476) (lf 51133398294605) (lf 51133398294605)) (lf 139105000128700)) (node (node (lf 125906229469349) (lf 8486313016404165951532) (lf 125906229469349) (lf 125906229469349)) (node (lf 1564735) (lf 1144037459110920270) (lf 1564735) (lf 1564735)) (node (lf 9003074085041039229124) (lf 936826793993306126) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3227961))) (node (node (node (lf 1384593) (lf 3424633) (lf 1384593) (lf 1384593)) (node (lf 8707709976289488486564) (lf 119858847760436) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 51132458688525) (lf 16845553686) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175177901) (lf 104464342564896) (lf 16175177901) (lf 16175177901))) (node (node (lf 10403111059) (lf 12214919222) (lf 10403111059) (lf 10403111059)) (node (lf 12282388627) (lf 9371972912422530613306) (lf 12282388627) (lf 12282388627)) (node (lf 5839151175) (lf 1130531062436134972) (lf 5839151175) (lf 5839151175)) (node (lf 16712114405) (lf 7969930289725995352120) (lf 16712114405) (lf 16712114405))) (node (node (lf 103364831690892) (lf 119855827861582) (lf 103364831690892) (lf 103364831690892)) (node (lf 11511308765289616048152) (lf 138555109113976) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 8523620431) (lf 127552744914956) (lf 8523620431) (lf 8523620431)) (lf 3178761)) (node (node (lf 100617059360931) (lf 1026915279751970860) (lf 100617059360931) (lf 100617059360931)) (node (lf 1144019321196298414) (lf 1144039658134208596) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1044962122311188646) (lf 828743701471100948) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3227973))))) (node (node (node (node (node (lf 548869) (lf 3260743) (lf 548869) (lf 548869)) (node (lf 8486285992611741450374) (lf 1144008871808450604) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4765294659) (lf 1144046255204073556) (lf 4765294659) (lf 4765294659)) (node (lf 57731273498697) (lf 107762072190996) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 7379454317793767374980) (lf 3375485) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1433647) (lf 138550545711156) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947140) (lf 1022424878290599968) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584211047) (lf 10738171936) (lf 7584211047) (lf 7584211047))) (node (node (lf 7748434236364146507923) (lf 981884783385329718) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538661834773) (lf 14362001484) (lf 33538661834773) (lf 33538661834773)) (node (lf 118761685926086) (lf 16845881406) (lf 118761685926086) (lf 118761685926086)) (node (lf 1135043461982748852) (lf 1044936275599786040) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 270363) (lf 138547525812302) (lf 270363) (lf 270363)) (node (lf 136901614297241) (lf 123151745400908) (lf 136901614297241) (lf 136901614297241)) (node (lf 745559) (lf 6789077437138304417806) (lf 745559) (lf 745559)) (lf 3326217))) (node (node (node (lf 1597575) (lf 3211609) (lf 1597575) (lf 1597575)) (node (lf 11879653543) (lf 100067235512366) (lf 11879653543) (lf 11879653543)) (node (lf 125357547602052) (lf 1022395190134030348) (lf 125357547602052) (lf 125357547602052)) (node (lf 136905372803273) (lf 7231916392896497319958) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 9887652990688889487364) (lf 8926167047) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 131403519221927) (lf 12214435894) (lf 131403519221927) (lf 131403519221927)) (node (lf 62127843434513) (lf 15235055652) (lf 62127843434513) (lf 62127843434513)) (node (lf 1974385) (lf 936838888621211684) (lf 1974385) (lf 1974385))) (node (node (lf 963870386017198214) (lf 1105996) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 103916265447573) (lf 16643981390) (lf 103916265447573) (lf 103916265447573)) (node (lf 103972048137830297449857048) (lf 16846094424) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 113643491687329514818043960) (lf 1044938474623041596) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 516111) (lf 981902375571374166) (lf 516111) (lf 516111)) (node (lf 94905178124557991190806554) (lf 1026940568519524428) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332555735073) (lf 7231871352502177021966) (lf 53332555735073) (lf 53332555735073)) (lf 3178789))) (node (node (node (lf 1613957) (lf 3375461) (lf 1613957) (lf 1613957)) (node (lf 11745468587) (lf 1080959575597350958) (lf 11745468587) (lf 11745468587)) (node (lf 5436416071) (lf 1130494775464869902) (lf 5436416071) (lf 5436416071)) (node (lf 109412288176133264657432618) (lf 127553416003606) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5435957263) (lf 1144008872278605868) (lf 5435957263) (lf 5435957263)) (node (lf 62125695672337) (lf 9298194941127789690934) (lf 62125695672337) (lf 62125695672337)) (node (lf 6107603027) (lf 16845684774) (lf 6107603027) (lf 6107603027)) (node (lf 974899) (lf 11140825126) (lf 974899) (lf 974899))) (node (node (lf 10805780629) (lf 15301927012) (lf 10805780629) (lf 10805780629)) (node (lf 34638307581975) (lf 138552827412566) (lf 34638307581975) (lf 34638307581975)) (node (lf 6107586635) (lf 6493974566855176880140) (lf 6107586635) (lf 6107586635)) (node (lf 2072827) (lf 13288308806) (lf 2072827) (lf 2072827))) (node (node (lf 55528894341157) (lf 1135039055815114757) (lf 55528894341157) (lf 55528894341157)) (node (lf 103916399665325) (lf 138546787287118) (lf 103916399665325) (lf 103916399665325)) (node (lf 1859747) (lf 8560136005003482988558) (lf 1859747) (lf 1859747)) (lf 3211569))) (node (node (node (lf 79791760605869320014184452) (lf 3408241) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 90673421238059478307651596) (lf 9150611976940543574062) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14564335817) (lf 15234924564) (lf 14564335817) (lf 14564335817)) (node (lf 8389533805) (lf 10335518746) (lf 8389533805) (lf 8389533805))) (node (node (lf 14027202705) (lf 98961684070407) (lf 14027202705) (lf 14027202705)) (node (lf 1466419) (lf 102259816497210) (lf 1466419) (lf 1466419)) (node (lf 51132995510293) (lf 1022424879901212728) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389599349) (lf 118759067680816) (lf 8389599349) (lf 8389599349))) (node (node (lf 10805797005) (lf 8926117964) (lf 10805797005) (lf 10805797005)) (node (lf 855785096552530070) (lf 131956697071716) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 68725987057741) (lf 7010609501709550452748) (lf 68725987057741) (lf 68725987057741)) (lf 140204511707326)) (node (node (lf 8412526040113757855876) (lf 11543412780) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 69823216705583) (lf 1135039055815114830) (lf 69823216705583) (lf 69823216705583)) (node (lf 1892455) (lf 82473304375316) (lf 1892455) (lf 1892455)) (lf 3440955)))) (node (node (node (node (lf 548875) (lf 3457357) (lf 548875) (lf 548875)) (node (lf 1384489) (lf 1135001672419541036) (lf 1384489) (lf 1384489)) (node (lf 14161584323) (lf 8855419057754612645974) (lf 14161584323) (lf 14161584323)) (node (lf 66527500738633) (lf 1044916484390486036) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 2885787659) (lf 3473789) (lf 2885787659) (lf 2885787659)) (node (lf 34637904994343) (lf 98961684283444) (lf 34637904994343) (lf 34637904994343)) (node (lf 5436465227) (lf 15235022880) (lf 5436465227) (lf 5436465227)) (node (lf 8523735143) (lf 7010555471708161441828) (lf 8523735143) (lf 8523735143))) (node (node (lf 10182981044251920580612) (lf 1144014369970962486) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 31339638464533) (lf 15435874380) (lf 31339638464533) (lf 31339638464533)) (node (lf 118211594469526) (lf 124807858061382) (lf 118211594469526) (lf 118211594469526)) (node (lf 8121147447) (lf 104466221613116) (lf 8121147447) (lf 8121147447))) (node (node (lf 4228128783) (lf 117656804573268) (lf 4228128783) (lf 4228128783)) (node (lf 1116994424628740264) (lf 136347495546956) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 8523538511) (lf 5903651735997144842254) (lf 8523538511) (lf 8523538511)) (lf 3260685))) (node (node (node (lf 1335443) (lf 3342681) (lf 1335443) (lf 1335443)) (node (lf 12416524453) (lf 11677630510) (lf 12416524453) (lf 12416524453)) (node (lf 56630687948871) (lf 1022408384273760268) (lf 56630687948871) (lf 56630687948871)) (node (lf 8855486620552901755048) (lf 7010609507207108591638) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11611021453) (lf 11543830572) (lf 11611021453) (lf 11611021453)) (node (lf 105015105872015) (lf 123157516910646) (lf 105015105872015) (lf 105015105872015)) (node (lf 101553901350691461298454544) (lf 1022420480646676518) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 13577312605488510992432) (lf 6789194543922755797030) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 2214797335) (lf 688133) (lf 2214797335) (lf 2214797335)) (node (lf 103915996881045) (lf 14630469716) (lf 103915996881045) (lf 103915996881045)) (node (lf 136903762043081) (lf 15571116136) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905641107641) (lf 12751437886) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 15100813465) (lf 1144031962157006934) (lf 15100813465) (lf 15100813465)) (node (lf 9224227824150620029098) (lf 1144034160575987788) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709555343520) (lf 6789194530728616263694) (lf 123709555343520) (lf 123709555343520)) (lf 3162407))) (node (node (node (lf 319495) (lf 3506533) (lf 319495) (lf 319495)) (node (lf 12550791339) (lf 981880382318870574) (lf 12550791339) (lf 12550791339)) (node (lf 5973286981) (lf 936826794463068174) (lf 5973286981) (lf 5973286981)) (node (lf 1941675) (lf 6789194537325686030362) (lf 1941675) (lf 1941675))) (node (node (lf 3288604689) (lf 95666571952174) (lf 3288604689) (lf 3288604689)) (node (lf 11216124826914660876304) (lf 12482871354) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14430134419) (lf 1130512369932877872) (lf 14430134419) (lf 14430134419)) (node (lf 2056437) (lf 8560118009296671146032) (lf 2056437) (lf 2056437))) (node (node (lf 14563942553) (lf 16107044869) (lf 14563942553) (lf 14563942553)) (node (lf 93696104703966975552176150) (lf 126458467762266) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 137453652033690) (lf 7674584201973245181964) (lf 137453652033690) (lf 137453652033690)) (node (lf 14020088513050675347548) (lf 1044949469739319376) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 95119098552483) (lf 1144052852743716988) (lf 95119098552483) (lf 95119098552483)) (node (lf 139100906021037) (lf 1135024762163740750) (lf 139100906021037) (lf 139100906021037)) (node (lf 107598678076773038304280644) (lf 104463134605326) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3473717))) (node (node (node (lf 1384583) (lf 3359091) (lf 1384583) (lf 1384583)) (node (lf 103915728511141) (lf 9372026949020989390894) (lf 103915728511141) (lf 103915728511141)) (node (lf 5302231115) (lf 1130500273559961622) (lf 5302231115) (lf 5302231115)) (node (lf 7315693645) (lf 7010555469509138186272) (lf 7315693645) (lf 7315693645))) (node (node (lf 1812111379) (lf 1116991671687872519) (lf 1812111379) (lf 1812111379)) (node (lf 3959873587) (lf 1008908577555464250) (lf 3959873587) (lf 3959873587)) (node (lf 102762974726246480931749908) (lf 124806918537272) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8389566565) (lf 103366441533496) (lf 8389566565) (lf 8389566565))) (node (node (lf 12684845197) (lf 119855693643852) (lf 12684845197) (lf 12684845197)) (node (lf 31339772813353) (lf 131956831289446) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510305367) (lf 7231979437793722482700) (lf 6510305367) (lf 6510305367)) (lf 3162371)) (node (node (lf 56628540203047) (lf 125355869110316) (lf 56628540203047) (lf 56628540203047)) (node (lf 8523341879) (lf 1008926169741606996) (lf 8523341879) (lf 8523341879)) (node (lf 108203214782563297027211302) (lf 87970862596116) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3195197)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244369) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046766631) (lf 8265123224305089069100) (lf 7046766631) (lf 7046766631)) (node (lf 1613893) (lf 9372026971011221946454) (lf 1613893) (lf 1613893)) (node (lf 136904835916005) (lf 693636812161368086) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 11476770955) (lf 3383707) (lf 11476770955) (lf 11476770955)) (node (lf 91276186993368266130636814) (lf 1144013269854961716) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 5436465167) (lf 1022418281489170468) (lf 5436465167) (lf 5436465167)) (node (lf 8523735087) (lf 7231952429390097743908) (lf 8523735087) (lf 8523735087))) (node (node (lf 810731505810817156) (lf 102263507484730) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93091568025198314593337364) (lf 17046683724) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 66526963769431) (lf 1022435876628267088) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986798647) (lf 7969885255928744820796) (lf 7986798647) (lf 7986798647))) (node (node (lf 4228079639) (lf 125353251864660) (lf 4228079639) (lf 4228079639)) (node (lf 1116994424494424216) (lf 123151745450060) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1843297) (lf 6493974567954688507918) (lf 1843297) (lf 1843297)) (lf 3195157))) (node (node (node (lf 1089541) (lf 3473755) (lf 1089541) (lf 1089541)) (node (lf 15637881001) (lf 125356003328046) (lf 15637881001) (lf 15637881001)) (node (lf 127008023044291) (lf 1130511268005314572) (lf 127008023044291) (lf 127008023044291)) (node (lf 909421) (lf 104463671476246) (lf 909421) (lf 909421))) (node (node (lf 783705509597364358) (lf 981879282806915077) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 8781505959783715651726) (lf 139650191573046) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 131956429430984) (lf 1022424878693253158) (lf 131956429430984) (lf 131956429430984)) (node (lf 1085498367919587504) (lf 7010591501604692099110) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 5972893717) (lf 14362402902) (lf 5972893717) (lf 5972893717)) (node (lf 9002857885867424759956) (lf 16643981396) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1117015867454570696) (lf 6493893502061884063756) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 136905573990584) (lf 108864805060676) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 2617548835) (lf 1144034161180262490) (lf 2617548835) (lf 2617548835)) (node (lf 9224227823600260169882) (lf 1080990361923141708) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709555343520) (lf 7674638246268285353998) (lf 123709555343520) (lf 123709555343520)) (lf 3440941))) (node (node (node (lf 1368199) (lf 3424615) (lf 1368199) (lf 1368199)) (node (lf 26941055131661) (lf 8855401021365870575662) (lf 26941055131661) (lf 26941055131661)) (node (lf 7047159881) (lf 1022408384810631188) (lf 7047159881) (lf 7047159881)) (node (lf 1958059) (lf 96767358402586) (lf 1958059) (lf 1958059))) (node (node (lf 10805715087) (lf 1116988373152940039) (lf 10805715087) (lf 10805715087)) (node (lf 132503030833321) (lf 119859250413626) (lf 132503030833321) (lf 132503030833321)) (node (lf 51133264076883) (lf 1044959919931719728) (lf 51133264076883) (lf 51133264076883)) (node (lf 2056419) (lf 104465416306736) (lf 2056419) (lf 2056419))) (node (node (lf 12550627475) (lf 16643981319) (lf 12550627475) (lf 12550627475)) (node (lf 105015777091751) (lf 139652607492186) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332555817045) (lf 7231916387398939181068) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852565098911132447113276) (lf 15570108508) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 125905692565667) (lf 8486285994806401679404) (lf 125905692565667) (lf 125905692565667)) (node (lf 16980091061) (lf 1135026961187029070) (lf 16980091061) (lf 16980091061)) (node (lf 134705812644005) (lf 107761669537806) (lf 134705812644005) (lf 134705812644005)) (lf 3473719))) (node (node (node (lf 1384581) (lf 3309943) (lf 1384581) (lf 1384581)) (node (lf 130303739076749) (lf 12080234548) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388921869) (lf 1022435872735952918) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315497005) (lf 828750298540867616) (lf 7315497005) (lf 7315497005))) (node (node (lf 10403094675) (lf 837769595174993974) (lf 10403094675) (lf 10403094675)) (node (lf 12148170899) (lf 9150566947541339553850) (lf 12148170899) (lf 12148170899)) (node (lf 7986683991) (lf 1130512370738184252) (lf 7986683991) (lf 7986683991)) (node (lf 7852564533) (lf 7969876246530466807864) (lf 7852564533) (lf 7852564533))) (node (node (lf 12684796045) (lf 139647037456460) (lf 12684796045) (lf 12684796045)) (node (lf 66524279119897) (lf 136355548954736) (lf 66524279119897) (lf 66524279119897)) (node (lf 6510272591) (lf 936825694481678348) (lf 6510272591) (lf 6510272591)) (lf 3514795)) (node (node (lf 96218610196643) (lf 139649520484396) (lf 96218610196643) (lf 96218610196643)) (node (lf 140200551866543) (lf 1135030259721961556) (lf 140200551866543) (lf 140200551866543)) (node (lf 131407143297191) (lf 96766955749396) (lf 131407143297191) (lf 131407143297191)) (lf 3547567)))) (node (node (node (node (lf 1597573) (lf 3424597) (lf 1597573) (lf 1597573)) (node (lf 3825606697) (lf 9371954890327439704108) (lf 3825606697) (lf 3825606697)) (node (lf 97926681115941660810297348) (lf 9372081016405773746266) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 132506789388489) (lf 8560009908611962896406) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13624270987) (lf 3539327) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943849737030778894) (lf 9150611980239078457396) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 53331750412365) (lf 1130511269615927332) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175194287) (lf 855774095328395300) (lf 16175194287) (lf 16175194287))) (node (node (lf 118209782145171) (lf 1080966174076698682) (lf 118209782145171) (lf 118209782145171)) (node (lf 101716973740181) (lf 15033172046) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526963769417) (lf 15235416144) (lf 66526963769417) (lf 66526963769417)) (node (lf 66527500640313) (lf 8560226102284798001212) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 516123) (lf 136347495596039) (lf 516123) (lf 516123)) (node (lf 94905178124558541550665770) (lf 138546787287116) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510288977) (lf 8560009904213916385294) (lf 6510288977) (lf 6510288977)) (lf 3326229))) (node (node (node (lf 565253) (lf 3277149) (lf 565253) (lf 565253)) (node (lf 3959791659) (lf 138550143057966) (lf 3959791659) (lf 3959791659)) (node (lf 1035945575462789254) (lf 1044959917515800588) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 909411) (lf 936831192039817238) (lf 909411) (lf 909411))) (node (node (lf 1187857) (lf 1080958477495304236) (lf 1187857) (lf 1187857)) (node (lf 62125695688749) (lf 1080963973643927606) (lf 62125695688749) (lf 62125695688749)) (node (lf 1080987069898621072) (lf 1022435873809694758) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1085497268139327664) (lf 103365233573926) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10268893333) (lf 15033475168) (lf 10268893333) (lf 10268893333)) (node (lf 1499191) (lf 123159664394326) (lf 1499191) (lf 1499191)) (node (lf 9150593986187843141784) (lf 7674512144379207122956) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1024123) (lf 13154091076) (lf 1024123) (lf 1024123))) (node (node (lf 8338730055520019054755) (lf 1035953267547095140) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 68723570860077) (lf 1144046255204073548) (lf 68723570860077) (lf 68723570860077)) (node (lf 811075) (lf 7674674275065304383502) (lf 811075) (lf 811075)) (lf 3408175))) (node (node (node (lf 204817) (lf 3391851) (lf 204817) (lf 204817)) (node (lf 26941055082509) (lf 8855446057362144362542) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638012103) (lf 1130511268542185492) (lf 15638012103) (lf 15638012103)) (node (lf 1663147) (lf 7674701303260138422298) (lf 1663147) (lf 1663147))) (node (node (lf 11879456909) (lf 12080021509) (lf 11879456909) (lf 11879456909)) (node (lf 8855234388183685070992) (lf 131953878499386) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 46734814781461) (lf 16845766704) (lf 46734814781461) (lf 46734814781461)) (node (lf 1859763) (lf 108863462883376) (lf 1859763) (lf 1859763))) (node (node (lf 14698373275) (lf 17046683653) (lf 14698373275) (lf 14698373275)) (node (lf 105015642841239) (lf 136354475212896) (lf 105015642841239) (lf 105015642841239)) (node (lf 68725718605909) (lf 7231952416195958210572) (lf 68725718605909) (lf 68725718605909)) (lf 139105000063164)) (node (node (lf 125906229502117) (lf 100067101294636) (lf 125906229502117) (lf 125906229502117)) (node (lf 34638576148527) (lf 1035953265466703950) (lf 34638576148527) (lf 34638576148527)) (node (lf 9003074085041039229092) (lf 114358739402766) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3277113))) (node (node (node (lf 1646737) (lf 3449251) (lf 1646737) (lf 1646737)) (node (lf 8707655931444491223180) (lf 123157382692916) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 51132727140421) (lf 1022420479841370138) (lf 51132727140421) (lf 51132727140421)) (node (lf 16980484325) (lf 882793494069411872) (lf 16980484325) (lf 16980484325))) (node (node (lf 12013723795) (lf 100064484229174) (lf 12013723795) (lf 12013723795)) (node (lf 12550824099) (lf 9298239979323086733370) (lf 12550824099) (lf 12550824099)) (node (lf 5839052823) (lf 15235252284) (lf 5839052823) (lf 5839052823)) (node (lf 16712114357) (lf 936849883737489464) (lf 16712114357) (lf 16712114357))) (node (node (lf 103364428988556) (lf 126450682937351) (lf 103364428988556) (lf 103364428988556)) (node (lf 101717107974313) (lf 139654620758136) (lf 101717107974313) (lf 101717107974313)) (node (lf 794703) (lf 6493920524759159963662) (lf 794703) (lf 794703)) (lf 3211529)) (node (node (lf 127005338427555) (lf 1135001672419475500) (lf 127005338427555) (lf 127005338427555)) (node (lf 139650796044470) (lf 1080990361923141716) (lf 139650796044470) (lf 139650796044470)) (node (lf 1071983720075411622) (lf 103364025614356) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3260741))))) (node (node (node (node (node (lf 155655) (lf 3342663) (lf 155655) (lf 155655)) (node (lf 8486322021408760414342) (lf 981879282807242796) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97322144410151951708749891) (lf 1144050653250650196) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 66528037642343) (lf 936830092528189460) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1138699) (lf 3391869) (lf 1138699) (lf 1138699)) (node (lf 26941189349415) (lf 139650057355316) (lf 26941189349415) (lf 26941189349415)) (node (lf 100344827939109294114947084) (lf 1022425977802244128) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8523751535) (lf 127554087092256) (lf 8523751535) (lf 8523751535))) (node (node (lf 1220629) (lf 1026920779524898870) (lf 1220629) (lf 1220629)) (node (lf 29140480991253) (lf 14630469708) (lf 29140480991253) (lf 29140480991253)) (node (lf 118761685926038) (lf 15235317828) (lf 118761685926038) (lf 118761685926038)) (node (lf 8523817079) (lf 12348784696) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214780943) (lf 139646433083399) (lf 2214780943) (lf 2214780943)) (node (lf 136901614280873) (lf 125351037091916) (lf 136901614280873) (lf 136901614280873)) (node (lf 8523571279) (lf 7305586271203111387150) (lf 8523571279) (lf 8523571279)) (lf 3178765))) (node (node (node (lf 1204363) (lf 3227993) (lf 1204363) (lf 1204363)) (node (lf 12416524455) (lf 102266258800686) (lf 12416524455) (lf 12416524455)) (node (lf 125357748953220) (lf 1022399588180606988) (lf 125357748953220) (lf 125357748953220)) (node (lf 136905372803241) (lf 792716003963699222) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 9887797105876965343236) (lf 810742499852582956) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 105015240155279) (lf 12214452278) (lf 105015240155279) (lf 105015240155279)) (node (lf 62128917192781) (lf 16845668388) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913457) (lf 8560262117887677497380) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 963870385950048390) (lf 638981) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 101716973625493) (lf 16912449614) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709622509769) (lf 127558583386204) (lf 123709622509769) (lf 123709622509769)) (node (lf 13872496542763149099064) (lf 12617220156) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10551816850932691550222) (lf 1008923973335646294) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 105016045559963) (lf 1080983764853276748) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332287299617) (lf 7674593210272011567118) (lf 53332287299617) (lf 53332287299617)) (lf 3195173))) (node (node (node (lf 1105927) (lf 3391845) (lf 1105927) (lf 1105927)) (node (lf 11611234467) (lf 1008901980485697582) (lf 11611234467) (lf 11611234467)) (node (lf 5973286983) (lf 1022413881966198798) (lf 5973286983) (lf 5973286983)) (node (lf 1958125) (lf 720660608948895770) (lf 1958125) (lf 1958125))) (node (node (lf 2214731789) (lf 819750798753185838) (lf 2214731789) (lf 2214731789)) (node (lf 11215841098488869093392) (lf 9371981917422762115126) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6107619411) (lf 1022420481317765168) (lf 6107619411) (lf 6107619411)) (node (lf 811091) (lf 127554489745446) (lf 811091) (lf 811091))) (node (node (lf 12416393365) (lf 15435874309) (lf 12416393365) (lf 12416393365)) (node (lf 93694038668630720082395158) (lf 139652339056726) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6107586587) (lf 7674566187574735667212) (lf 6107586587) (lf 6107586587)) (node (lf 2089211) (lf 127556637229126) (lf 2089211) (lf 2089211))) (node (node (lf 88253503491431971867082756) (lf 1135039056419192944) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12685107381) (lf 981902372551442510) (lf 12685107381) (lf 12685107381)) (node (lf 1876069) (lf 103363622961166) (lf 1876069) (lf 1876069)) (lf 3309873))) (node (node (node (lf 1106053) (lf 3441009) (lf 1106053) (lf 1106053)) (node (lf 90673421238057828838834188) (lf 8855473078959908634670) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15638077641) (lf 16845537300) (lf 15638077641) (lf 15638077641)) (node (lf 7584194637) (lf 127553684439066) (lf 7584194637) (lf 7584194637))) (node (node (lf 7674638256168252850316) (lf 1026919680013271092) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3691421747) (lf 1008908577555447866) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726248130400632900) (lf 1130512370469748792) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121131109) (lf 11811913776) (lf 8121131109) (lf 8121131109))) (node (node (lf 12684894363) (lf 9060335692) (lf 12684894363) (lf 12684894363)) (node (lf 828762948696850582) (lf 136354743648356) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 68725718556749) (lf 7969840193544191967244) (lf 68725718556749) (lf 68725718556749)) (lf 17114808510)) (node (node (lf 1368103) (lf 117659287601196) (lf 1368103) (lf 1368103)) (node (lf 8523341883) (lf 1144046255204073550) (lf 8523341883) (lf 8523341883)) (node (lf 57731273252903) (lf 6493947549655459119124) (lf 57731273252903) (lf 57731273252903)) (lf 3473723)))) (node (node (node (node (lf 286739) (lf 3490125) (lf 286739) (lf 286739)) (node (lf 2751782949) (lf 8043744281021662281772) (lf 2751782949) (lf 2751782949)) (node (lf 13624729795) (lf 9298140915524447191126) (lf 13624729795) (lf 13624729795)) (node (lf 66527500738601) (lf 9932865556) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 5033271307) (lf 3506557) (lf 5033271307) (lf 5033271307)) (node (lf 26941189316623) (lf 1035926877187457076) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436465223) (lf 16845635616) (lf 5436465223) (lf 5436465223)) (node (lf 7449927759) (lf 7674638258362913259556) (lf 7449927759) (lf 7449927759))) (node (node (lf 83418980840614172431630340) (lf 12482723845) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 33538661720085) (lf 16107044940) (lf 33538661720085) (lf 33538661720085)) (node (lf 1777753) (lf 1044959921408114758) (lf 1777753) (lf 1777753)) (node (lf 8523800679) (lf 882808887232200764) (lf 8523800679) (lf 8523800679))) (node (node (lf 270351) (lf 119855693643860) (lf 270351) (lf 270351)) (node (lf 1116994424628740248) (lf 138546787237964) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 712783) (lf 7674539167076483022862) (lf 712783) (lf 712783)) (lf 3293453))) (node (node (node (lf 1597587) (lf 3359067) (lf 1597587) (lf 1597587)) (node (lf 15637749925) (lf 117659421818926) (lf 15637749925) (lf 15637749925)) (node (lf 98530627489893313900199942) (lf 1022413881831981068) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9150634525732254580904) (lf 7305757412386998288406) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 774698310208405636) (lf 94563100622853) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7010555477762724118670) (lf 125356540198966) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 101553901350691461164236816) (lf 1130506871703568422) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 13577312605488510795824) (lf 792724800056721446) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3825410071) (lf 1089620) (lf 3825410071) (lf 3825410071)) (node (lf 134702322458773) (lf 15033172052) (lf 134702322458773) (lf 134702322458773)) (node (lf 136903762043033) (lf 16846225512) (lf 136903762043033) (lf 136903762043033)) (node (lf 136904835801273) (lf 127556100358206) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 15100813457) (lf 1008926172358901850) (lf 15100813457) (lf 15100813457)) (node (lf 9224227824150620029082) (lf 1135030259721961548) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101264032) (lf 6936768483318561112078) (lf 15101264032) (lf 15101264032)) (lf 3309863))) (node (node (node (lf 581639) (lf 3539301) (lf 581639) (lf 581639)) (node (lf 12550758563) (lf 1008901980485746734) (lf 12550758563) (lf 12550758563)) (node (lf 7047028805) (lf 15234875406) (lf 7047028805) (lf 7047028805)) (node (lf 1958115) (lf 6936768489915630878746) (lf 1958115) (lf 1958115))) (node (node (lf 5436088337) (lf 963865986829303854) (lf 5436088337) (lf 5436088337)) (node (lf 132503030849709) (lf 12482887738) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698569923) (lf 936845486160740400) (lf 14698569923) (lf 14698569923)) (node (lf 2007267) (lf 101166881374256) (lf 2007267) (lf 2007267))) (node (node (lf 14564139161) (lf 16107217008) (lf 14564139161) (lf 14564139161)) (node (lf 93696104730988573316399126) (lf 131956025983066) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 137453651968154) (lf 90169349013516) (lf 137453651968154) (lf 137453651968154)) (node (lf 14020088513050675347516) (lf 13959397456) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 99517145063587) (lf 1144052852273938439) (lf 99517145063587) (lf 99517145063587)) (node (lf 16980091067) (lf 1144031961552699470) (lf 16980091067) (lf 16980091067)) (node (lf 107598678076773038304280612) (lf 7305793436785970806798) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3522869))) (node (node (node (lf 1646727) (lf 3391859) (lf 1646727) (lf 1646727)) (node (lf 97318390243469) (lf 9372080992216517935150) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107537483) (lf 1022420479572934678) (lf 6107537483) (lf 6107537483)) (node (lf 7315693613) (lf 7969786161343779700768) (lf 7315693613) (lf 7315693613))) (node (node (lf 3422724115) (lf 1144013269854748677) (lf 3422724115) (lf 3422724115)) (node (lf 12282405043) (lf 1116994970222968890) (lf 12282405043) (lf 12282405043)) (node (lf 102762974726248130400518164) (lf 16845832248) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8389566549) (lf 855785090444673080) (lf 8389566549) (lf 8389566549))) (node (node (lf 10805747853) (lf 123154362794060) (lf 10805747853) (lf 10805747853)) (node (lf 66524279136309) (lf 136354877866086) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510305359) (lf 7674701295563557027852) (lf 6510305359) (lf 6510305359)) (lf 3227907)) (node (node (lf 88858040197222780681601030) (lf 131952938975276) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8523341871) (lf 1026940568519524436) (lf 8523341871) (lf 8523341871)) (node (lf 131407277777095) (lf 7010510426915794632724) (lf 131407277777095) (lf 131407277777095)) (lf 3244349)))) (node (node (node (node (lf 1138821) (lf 3260753) (lf 1138821) (lf 1138821)) (node (lf 3288670245) (lf 9298140892434703007788) (lf 3288670245) (lf 3288670245)) (node (lf 55531042054213) (lf 9298167939321234718810) (lf 55531042054213) (lf 55531042054213)) (node (lf 136905372803303) (lf 84672461881366) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13624254603) (lf 3408255) (lf 13624254603) (lf 13624254603)) (node (lf 91277957943850287122169894) (lf 1026919677798547508) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5302181903) (lf 1022420480512458788) (lf 5302181903) (lf 5302181903)) (node (lf 7449731119) (lf 828752497564123172) (lf 7449731119) (lf 7449731119))) (node (node (lf 1237015) (lf 102263507501114) (lf 1237015) (lf 1237015)) (node (lf 93091568025196665124454420) (lf 688206) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 66526963769429) (lf 114355853819984) (lf 66526963769429) (lf 66526963769429)) (node (lf 113039213253971785714155574) (lf 108864268189756) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 221207) (lf 125351037140999) (lf 221207) (lf 221207)) (node (lf 1531963) (lf 125351037141068) (lf 1531963) (lf 1531963)) (node (lf 6510321753) (lf 6789122473134578204686) (lf 6510321753) (lf 6510321753)) (lf 3227925))) (node (node (node (lf 106501) (lf 3490139) (lf 106501) (lf 106501)) (node (lf 1400875) (lf 126455514972206) (lf 1400875) (lf 1400875)) (node (lf 963880284776317062) (lf 1022425976460066828) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 893027) (lf 7674728322658879438870) (lf 893027) (lf 893027))) (node (node (lf 79174434898054) (lf 1026915279751708677) (lf 79174434898054) (lf 79174434898054)) (node (lf 8781505959783715618958) (lf 1026920777310109750) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 123159329702032) (lf 1022425978204897318) (lf 123159329702032) (lf 123159329702032)) (node (lf 8892402629997261095088) (lf 7231952430489609371686) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 3825475609) (lf 14630469637) (lf 3825475609) (lf 3825475609)) (node (lf 9002839869819446395028) (lf 16912449620) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1008925627905540248) (lf 7305550241306580729868) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1121530463204868280) (lf 936856480807256132) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 11208532131) (lf 1026943869403299936) (lf 11208532131) (lf 11208532131)) (node (lf 1548349) (lf 1135033558256894028) (lf 1548349) (lf 1548349)) (node (lf 1859683) (lf 792711605917188110) (lf 1859683) (lf 1859683)) (lf 3457325))) (node (node (node (lf 1630343) (lf 3457383) (lf 1630343) (lf 1630343)) (node (lf 24741897609229) (lf 8265123225404600696878) (lf 24741897609229) (lf 24741897609229)) (node (lf 13490512069) (lf 1022418280415428628) (lf 13490512069) (lf 13490512069)) (node (lf 1859787) (lf 101165404979226) (lf 1859787) (lf 1859787))) (node (node (lf 11879456911) (lf 1144009971790233646) (lf 11879456911) (lf 11879456911)) (node (lf 132503030833297) (lf 123157785346106) (lf 132503030833297) (lf 132503030833297)) (node (lf 48933972369477) (lf 11811971120) (lf 48933972369477) (lf 48933972369477)) (node (lf 2056403) (lf 7674728336952530599984) (lf 2056403) (lf 2056403))) (node (node (lf 14698111123) (lf 16912449541) (lf 14698111123) (lf 14698111123)) (node (lf 105015777091735) (lf 125359358771296) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332555817037) (lf 7674638245168773726220) (lf 53332555817037) (lf 53332555817037)) (lf 139105000128748)) (node (node (lf 125906229436579) (lf 98967589650476) (lf 125906229436579) (lf 125906229436579)) (node (lf 16980091053) (lf 1144034160575987790) (lf 16980091053) (lf 16980091053)) (node (lf 128108474179749) (lf 891790797719519246) (lf 128108474179749) (lf 128108474179749)) (lf 3522871))) (node (node (node (lf 1646725) (lf 3375481) (lf 1646725) (lf 1646725)) (node (lf 130304812884109) (lf 12080283700) (lf 130304812884109) (lf 130304812884109)) (node (lf 51132458688581) (lf 124804636835862) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175177957) (lf 101165807632416) (lf 16175177957) (lf 16175177957))) (node (node (lf 12013707411) (lf 12214255621) (lf 12013707411) (lf 12013707411)) (node (lf 12550856883) (lf 9298140900131284402234) (lf 12550856883) (lf 12550856883)) (node (lf 5973401623) (lf 124807186972732) (lf 5973401623) (lf 5973401623)) (node (lf 7852433461) (lf 882806688208945208) (lf 7852433461) (lf 7852433461))) (node (node (lf 87971266199692) (lf 9060384846) (lf 87971266199692) (lf 87971266199692)) (node (lf 11511025036863824265240) (lf 138554572243056) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 8523620439) (lf 114358605185036) (lf 8523620439) (lf 8523620439)) (lf 3547567)) (node (node (lf 100616656707747) (lf 94563235102764) (lf 100616656707747) (lf 100616656707747)) (node (lf 140200551833775) (lf 1035953265466703956) (lf 140200551833775) (lf 140200551833775)) (node (lf 1071984270166999238) (lf 7231952420594004721684) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3359043)))) (node (node (node (node (lf 1138823) (lf 3473749) (lf 1138823) (lf 1138823)) (node (lf 7046832169) (lf 9298194935630231552044) (lf 7046832169) (lf 7046832169)) (node (lf 97926681115943860034904068) (lf 8486529217773582450784) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 132506789388457) (lf 87970996813846) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 13624369291) (lf 100064484048903) (lf 13624369291) (lf 13624369291)) (node (lf 105015240155307) (lf 9371972909123995729972) (lf 105015240155307) (lf 105015240155307)) (node (lf 62127843434573) (lf 936838889090973732) (lf 62127843434573) (lf 62127843434573)) (node (lf 17114718439) (lf 104464611000356) (lf 17114718439) (lf 17114718439))) (node (node (lf 819738705199775878) (lf 1135009369739460666) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 103915996995733) (lf 15301640270) (lf 103915996995733) (lf 103915996995733)) (node (lf 103971162662587912732344344) (lf 16846028880) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 13872496543863466164312) (lf 114361826410556) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 4228046863) (lf 138546787287047) (lf 4228046863) (lf 4228046863)) (node (lf 94905178124558541550665754) (lf 139646433132620) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510288929) (lf 87970459942926) (lf 6510288929) (lf 6510288929)) (lf 3473695))) (node (node (node (lf 1155205) (lf 3342685) (lf 1155205) (lf 1155205)) (node (lf 3959808043) (lf 139649654702126) (lf 3959808043) (lf 3959808043)) (node (lf 1035945575395639430) (lf 15234859020) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 909355) (lf 114359276273686) (lf 909355) (lf 909355))) (node (node (lf 1140973581) (lf 1080958476085460999) (lf 1140973581) (lf 1140973581)) (node (lf 62125695688745) (lf 1144014369366638646) (lf 62125695688745) (lf 62125695688745)) (node (lf 1080987069898621072) (lf 124805710577702) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 958563) (lf 7231979452087373643814) (lf 958563) (lf 958563))) (node (node (lf 10805780631) (lf 15033491552) (lf 10805780631) (lf 10805780631)) (node (lf 31339772796967) (lf 125358687682646) (lf 31339772796967) (lf 31339772796967)) (node (lf 1117015867454455960) (lf 7231799293808627335180) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1040507) (lf 127556503011396) (lf 1040507) (lf 1040507))) (node (node (lf 1351717) (lf 1117018059967332359) (lf 1351717) (lf 1351717)) (node (lf 68723570810925) (lf 1144052852273938508) (lf 68723570810925) (lf 68723570810925)) (node (lf 1876195) (lf 101164599672846) (lf 1876195) (lf 1876195)) (lf 3440943))) (node (node (node (lf 598033) (lf 3457387) (lf 598033) (lf 598033)) (node (lf 33538393350157) (lf 9298167915131978907694) (lf 33538393350157) (lf 33538393350157)) (node (lf 14027399365) (lf 936830092997951508) (lf 14027399365) (lf 14027399365)) (node (lf 9224444023323630321834) (lf 104463939911706) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14026940557) (lf 12080685108) (lf 14026940557) (lf 14026940557)) (node (lf 1080961229026328720) (lf 136351925076026) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 51133264076869) (lf 1022420481854636088) (lf 51133264076869) (lf 51133264076869)) (node (lf 1728691) (lf 936845485690978352) (lf 1728691) (lf 1728691))) (node (node (lf 120409073868939) (lf 17046741118) (lf 120409073868939) (lf 120409073868939)) (node (lf 100617327796375) (lf 138553498501216) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718605901) (lf 7674674273965792755724) (lf 68725718605901) (lf 68725718605901)) (lf 2089087)) (node (node (lf 6641602578041397330052) (lf 102266124582956) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4228341815) (lf 1080989262411497550) (lf 4228341815) (lf 4228341815)) (node (lf 8707908163813707907236) (lf 118756785979406) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3309881))) (node (node (node (lf 1384601) (lf 3473785) (lf 1384601) (lf 1384601)) (node (lf 8707709976289488486540) (lf 125356405981236) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535388872717) (lf 124804905271322) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676909) (lf 107762877497376) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161207443) (lf 100064484245558) (lf 14161207443) (lf 14161207443)) (node (lf 12550824083) (lf 9372026955618059157562) (lf 12550824083) (lf 12550824083)) (node (lf 119311441748119) (lf 16845865020) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980549861) (lf 114361557975096) (lf 16980549861) (lf 16980549861))) (node (node (lf 103364831641740) (lf 131948912164871) (lf 103364831641740) (lf 103364831641740)) (node (lf 101717107974297) (lf 139654889193596) (lf 101717107974297) (lf 101717107974297)) (node (lf 1040481) (lf 7674512145478718750734) (lf 1040481) (lf 1040481)) (lf 3227913)) (node (node (lf 127005875298467) (lf 1144008871808434220) (lf 127005875298467) (lf 127005875298467)) (node (lf 139650796044462) (lf 1117019159478976596) (lf 139650796044462) (lf 139650796044462)) (node (lf 1908841) (lf 855765299235373076) (lf 1908841) (lf 1908841)) (lf 3342661))))) (node (node (node (node (node (lf 548871) (lf 3375437) (lf 548871) (lf 548871)) (node (lf 8486322024707362447494) (lf 1008900880974118956) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 13356277955) (lf 1144052852273938516) (lf 13356277955) (lf 13356277955)) (node (lf 62129454243881) (lf 114359142055956) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1006739467) (lf 3416479) (lf 1006739467) (lf 1006739467)) (node (lf 34637904994347) (lf 98961281613876) (lf 34637904994347) (lf 34637904994347)) (node (lf 100344827939107644646129676) (lf 124805307924512) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584211023) (lf 7010510435711887654948) (lf 7584211023) (lf 7584211023))) (node (node (lf 46732801122323) (lf 1080963975053443126) (lf 46732801122323) (lf 46732801122323)) (node (lf 33538930286629) (lf 15033172044) (lf 33538930286629) (lf 33538930286629)) (node (lf 972895731106496662) (lf 16845930564) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 8121147495) (lf 127555697705016) (lf 8121147495) (lf 8121147495))) (node (node (lf 4228128791) (lf 139647037456462) (lf 4228128791) (lf 4228128791)) (node (lf 136901614280857) (lf 126450682937420) (lf 136901614280857) (lf 136901614280857)) (node (lf 745551) (lf 675618015605342222) (lf 745551) (lf 745551)) (lf 3195149))) (node (node (node (lf 1335435) (lf 3277145) (lf 1335435) (lf 1335435)) (node (lf 15637749927) (lf 11677564974) (lf 15637749927) (lf 15637749927)) (node (lf 1630279) (lf 1022401787203895308) (lf 1630279) (lf 1630279)) (node (lf 9150666052579048063176) (lf 96767089967126) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 9887797121270128132100) (lf 11543085061) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 131404458762415) (lf 12214501430) (lf 131404458762415) (lf 131404458762415)) (node (lf 62127843418129) (lf 1022413883576811558) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129454063665) (lf 1044925280483508260) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1253401) (lf 1089614) (lf 1253401) (lf 1253401)) (node (lf 134702591025317) (lf 17046683726) (lf 134702591025317) (lf 134702591025317)) (node (lf 136904298930391) (lf 1859676) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905641238745) (lf 127555966140476) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1318945) (lf 1026938369496236039) (lf 1318945) (lf 1318945)) (node (lf 103916399648923) (lf 1117012562409111628) (lf 103916399648923) (lf 103916399648923)) (node (lf 123709622460577) (lf 747675609643401230) (lf 123709622460577) (lf 123709622460577)) (lf 3260709))) (node (node (node (lf 122887) (lf 3424613) (lf 122887) (lf 122887)) (node (lf 12550774955) (lf 1080959575597367342) (lf 12550774955) (lf 12550774955)) (node (lf 7047028807) (lf 1022420479036063758) (lf 7047028807) (lf 7047028807)) (node (lf 1941731) (lf 87971265249306) (lf 1941731) (lf 1941731))) (node (node (lf 3288473613) (lf 11678031918) (lf 3288473613) (lf 3288473613)) (node (lf 91882494582086001678942224) (lf 9298239977124063477814) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14698602707) (lf 1022424879364341808) (lf 14698602707) (lf 14698602707)) (node (lf 811059) (lf 7231952435987167510576) (lf 811059) (lf 811059))) (node (node (lf 14563877013) (lf 15436128358) (lf 14563877013) (lf 14563877013)) (node (lf 93696104730989123407855654) (lf 123159932829786) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584816600607743361050) (lf 87970325725196) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2056411) (lf 972891874896052304) (lf 2056411) (lf 2056411))) (node (node (lf 88255274378863047984037892) (lf 1144046255673950320) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139100906021045) (lf 1008923970718318670) (lf 139100906021045) (lf 139100906021045)) (node (lf 59930430971941) (lf 7674701296663068655630) (lf 59930430971941) (lf 59930430971941)) (lf 3375413))) (node (node (node (lf 1187975) (lf 3457393) (lf 1187975) (lf 1187975)) (node (lf 97318390292645) (lf 9150620984139798331438) (lf 97318390292645) (lf 97318390292645)) (node (lf 15638143177) (lf 1022408384944848918) (lf 15638143177) (lf 15638143177)) (node (lf 7584194605) (lf 7231871362397781671968) (lf 7584194605) (lf 7584194605))) (node (node (lf 1204243) (lf 1026919677798285319) (lf 1204243) (lf 1204243)) (node (lf 3959857203) (lf 1026922976333365306) (lf 3959857203) (lf 3959857203)) (node (lf 102762974726248130400632852) (lf 936849884207251512) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121131093) (lf 127555160834096) (lf 8121131093) (lf 8121131093))) (node (node (lf 10403094669) (lf 8926167116) (lf 10403094669) (lf 10403094669)) (node (lf 855784546461073558) (lf 138553766936676) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 12839366271999406669900) (lf 8560136003903971360780) (lf 12839366271999406669900) (lf 12839366271999406669900)) (lf 140204511707326)) (node (node (lf 30239321546787) (lf 119858310889516) (lf 30239321546787) (lf 30239321546787)) (node (lf 4228309039) (lf 1144052852273938510) (lf 4228309039) (lf 4228309039)) (node (lf 108203214782563847118798918) (lf 84672327663636) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3506491)))) (node (node (node (node (lf 548883) (lf 3457359) (lf 548883) (lf 548883)) (node (lf 3288670247) (lf 8855401020266358947884) (lf 3288670247) (lf 3288670247)) (node (lf 14161600707) (lf 9371927891819419615318) (lf 14161600707) (lf 14161600707)) (node (lf 66528037642313) (lf 127553281785876) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9597722763) (lf 3539325) (lf 9597722763) (lf 9597722763)) (node (lf 34637904994319) (lf 1080962874132250676) (lf 34637904994319) (lf 34637904994319)) (node (lf 44535523106831) (lf 1022408385884373028) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449927727) (lf 8560081973902582349860) (lf 7449927727) (lf 7449927727))) (node (node (lf 10182981059645284720644) (lf 12483338298) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 64324987297813) (lf 16643981388) (lf 64324987297813) (lf 64324987297813)) (node (lf 53332287348821) (lf 15235334214) (lf 53332287348821) (lf 53332287348821)) (node (lf 8523800631) (lf 8560172059089269456956) (lf 8523800631) (lf 8523800631))) (node (node (lf 516129) (lf 119855827861588) (lf 516129) (lf 516129)) (node (lf 9150418326558640242840) (lf 139646433083468) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1040471) (lf 693632414114856974) (lf 1040471) (lf 1040471)) (lf 3326221))) (node (node (node (lf 1597603) (lf 3391835) (lf 1597603) (lf 1597603)) (node (lf 12416589993) (lf 119858445107246) (lf 12416589993) (lf 12416589993)) (node (lf 98531217821735768226848774) (lf 1022420478901846028) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9150666052579047833768) (lf 7969840199041750106134) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 5301985295) (lf 94566926155820) (lf 5301985295) (lf 5301985295)) (node (lf 8781505959783715651750) (lf 131953610063926) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132506252353737) (lf 1022421580158320678) (lf 132506252353737) (lf 132506252353737)) (node (lf 132506789224625) (lf 8560081975002093977638) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2214797333) (lf 1106004) (lf 2214797333) (lf 2214797333)) (node (lf 6936804533563976614036) (lf 15301640276) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 136904298930377) (lf 5682236762817187397644) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905574121688) (lf 7674737355146901635140) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 123156108083344) (lf 1135026961791287386) (lf 123156108083344) (lf 123156108083344)) (node (lf 9224227824150619963546) (lf 1144037459110920268) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101198496) (lf 7010555459613533536270) (lf 15101198496) (lf 15101198496)) (lf 3162411))) (node (node (node (lf 1171591) (lf 3359079) (lf 1171591) (lf 1171591)) (node (lf 12550758539) (lf 1135002771931168814) (lf 12550758539) (lf 12550758539)) (node (lf 5973352521) (lf 16845488142) (lf 5973352521) (lf 5973352521)) (node (lf 2056431) (lf 7231916395095520575514) (lf 2056431) (lf 2056431))) (node (node (lf 5436219409) (lf 981880382318559237) (lf 5436219409) (lf 5436219409)) (node (lf 132503030849705) (lf 12482936890) (lf 132503030849705) (lf 132503030849705)) (node (lf 14698569875) (lf 936845487771353136) (lf 14698569875) (lf 14698569875)) (node (lf 2007251) (lf 7010609521500759752752) (lf 2007251) (lf 2007251))) (node (node (lf 1269787) (lf 16643981317) (lf 1269787) (lf 1269787)) (node (lf 105015777091763) (lf 136354072559706) (lf 105015777091763) (lf 105015777091763)) (node (lf 1126020317460381850) (lf 7674593209172499939340) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 14020088513050675216444) (lf 127557308317776) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 125905424130211) (lf 1144052852877934716) (lf 125905424130211) (lf 125905424130211)) (node (lf 12685058221) (lf 1008926169741606990) (lf 12685058221) (lf 12685058221)) (node (lf 107598678076771388835266596) (lf 7674728318260832927758) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3359031))) (node (node (node (lf 1187973) (lf 3424627) (lf 1187973) (lf 1187973)) (node (lf 130304007577765) (lf 102266661453876) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698504387) (lf 1022425977131155478) (lf 14698504387) (lf 14698504387)) (node (lf 8389501005) (lf 96767761055776) (lf 8389501005) (lf 8389501005))) (node (node (lf 5570207763) (lf 1144013270325116980) (lf 5570207763) (lf 5570207763)) (node (lf 12550840499) (lf 1080966172667183162) (lf 12550840499) (lf 12550840499)) (node (lf 1761367) (lf 1022421581634715708) (lf 1761367) (lf 1761367)) (node (lf 8389566517) (lf 104465953177656) (lf 8389566517) (lf 8389566517))) (node (node (lf 12684894357) (lf 125353251864652) (lf 12684894357) (lf 12684894357)) (node (lf 66524279136297) (lf 138553901154406) (lf 66524279136297) (lf 66524279136297)) (node (lf 8523620443) (lf 104463000387596) (lf 8523620443) (lf 8523620443)) (lf 3260675)) (node (node (lf 88859811084653856798556166) (lf 136350985551916) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 105015911309487) (lf 1117012562409111636) (lf 105015911309487) (lf 105015911309487)) (node (lf 131407277777063) (lf 7674638249566820237332) (lf 131407277777063) (lf 131407277777063)) (lf 3309885)))) (node (node (node (node (lf 1204357) (lf 3342673) (lf 1204357) (lf 1204357)) (node (lf 3825541157) (lf 9371927868729675431980) (lf 3825541157) (lf 3825541157)) (node (lf 55531042086981) (lf 9371954915616207143002) (lf 55531042086981) (lf 55531042086981)) (node (lf 132506789404841) (lf 6789122477532624715798) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10403045515) (lf 3441023) (lf 10403045515) (lf 10403045515)) (node (lf 91277957943850287122169870) (lf 1116991671688134708) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100949364581849158054887438) (lf 1130506871569350692) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16175194343) (lf 7010609514903689986084) (lf 16175194343) (lf 16175194343))) (node (node (lf 3691192343) (lf 102263507550266) (lf 3691192343) (lf 3691192343)) (node (lf 103916265447603) (lf 14362001486) (lf 103916265447603) (lf 103916265447603)) (node (lf 66526426865737) (lf 124808529150032) (lf 66526426865737) (lf 66526426865737)) (node (lf 2039929) (lf 7969930291925018607676) (lf 2039929) (lf 2039929))) (node (node (lf 4228079631) (lf 126452763508820) (lf 4228079631) (lf 4228079631)) (node (lf 34638710399003) (lf 131948912214092) (lf 34638710399003) (lf 34638710399003)) (node (lf 6510321745) (lf 7674566188674247294990) (lf 6510321745) (lf 6510321745)) (lf 3277077))) (node (node (node (lf 172037) (lf 3539291) (lf 172037) (lf 172037)) (node (lf 3154485291) (lf 131953073193006) (lf 3154485291) (lf 3154485291)) (node (lf 1035937878814244998) (lf 1022431474018287628) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 893003) (lf 882787996511272982) (lf 893003) (lf 893003))) (node (node (lf 95667176464518) (lf 1026915281966759980) (lf 95667176464518) (lf 95667176464518)) (node (lf 8781505959233624260750) (lf 1144014369366573110) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131955422724240) (lf 1130512369261789222) (lf 131955422724240) (lf 131955422724240)) (node (lf 1085498367919390896) (lf 8560118003799113007142) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 5972959257) (lf 14630469639) (lf 5972959257) (lf 5972959257)) (node (lf 9002857884217955877012) (lf 17046683732) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1117015867454570648) (lf 7674485122781442850828) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 136904768684216) (lf 114362363281476) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 12013838499) (lf 1135030260460388448) (lf 12013838499) (lf 12013838499)) (node (lf 33539064504365) (lf 1144040757645852748) (lf 33539064504365) (lf 33539064504365)) (node (lf 827491) (lf 96766553096206) (lf 827491) (lf 827491)) (lf 3522861))) (node (node (node (lf 204807) (lf 3539303) (lf 204807) (lf 204807)) (node (lf 33538124898317) (lf 8486484154289517969454) (lf 33538124898317) (lf 33538124898317)) (node (lf 14027399367) (lf 1022420479438716948) (lf 14027399367) (lf 14027399367)) (node (lf 1859755) (lf 8560136011600552755226) (lf 1859755) (lf 1859755))) (node (node (lf 14026940559) (lf 1144009971924451374) (lf 14026940559) (lf 14026940559)) (node (lf 797232803100295312) (lf 125356808634426) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 48933972369429) (lf 15235153968) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056371) (lf 882802290162434096) (lf 2056371) (lf 2056371))) (node (node (lf 12550627467) (lf 16912523388) (lf 12550627467) (lf 12550627467)) (node (lf 101717107859607) (lf 126458870415456) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725987057755) (lf 792710506405560332) (lf 68725987057755) (lf 68725987057755)) (lf 1139548161054703804)) (node (node (lf 125905692598437) (lf 810742496027377708) (lf 125905692598437) (lf 125905692598437)) (node (lf 1135011022429913260) (lf 1135030259721961550) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 134705543946405) (lf 108861181181966) (lf 134705543946405) (lf 134705543946405)) (lf 3211577))) (node (node (node (lf 1253521) (lf 3408249) (lf 1253521) (lf 1253521)) (node (lf 6936768500368374268044) (lf 117659824472116) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 42336231399437) (lf 15234940950) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980517101) (lf 103364830920736) (lf 16980517101) (lf 16980517101))) (node (node (lf 14161191059) (lf 12214902838) (lf 14161191059) (lf 14161191059)) (node (lf 12282388643) (lf 8486529196882861523002) (lf 12282388643) (lf 12282388643)) (node (lf 48934106488855) (lf 1044959920737026108) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980582645) (lf 107764488110136) (lf 16980582645) (lf 16980582645))) (node (node (lf 103364831690900) (lf 117656804573262) (lf 103364831690900) (lf 103364831690900)) (node (lf 11511308765289750265880) (lf 139654083887216) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 794711) (lf 9395994636) (lf 794711) (lf 794711)) (lf 3383707)) (node (node (lf 127005875314855) (lf 981879282807177260) (lf 127005875314855) (lf 127005875314855)) (node (lf 105015844192430) (lf 1117018059967332436) (lf 105015844192430) (lf 105015844192430)) (node (lf 1071984270166999206) (lf 7969822183543728963604) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3490115)))) (node (node (node (node (lf 1204359) (lf 3490133) (lf 1204359) (lf 1204359)) (node (lf 7046897705) (lf 98967723868206) (lf 7046897705) (lf 7046897705)) (node (lf 109964384813188) (lf 9372081023002843512934) (lf 109964384813188) (lf 109964384813188)) (node (lf 136904835899593) (lf 7305658333195195957270) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7453250302387237781643) (lf 1105925) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015240155303) (lf 9371981916323250487348) (lf 105015240155303) (lf 105015240155303)) (node (lf 62127843434569) (lf 124805576359972) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040911023) (lf 7674728330355460833316) (lf 16040911023) (lf 16040911023))) (node (node (lf 963853893275631750) (lf 622597) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 99517816152213) (lf 15435874382) (lf 99517816152213) (lf 99517816152213)) (node (lf 103972048106303450790821912) (lf 124809066020952) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 13872496543863466164280) (lf 972880879779774524) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 188431) (lf 138547525812308) (lf 188431) (lf 188431)) (node (lf 94905178124558541550600218) (lf 1144031961552699468) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510223393) (lf 7674584203072756809742) (lf 6510223393) (lf 6510223393)) (lf 3211553))) (node (node (node (lf 1220741) (lf 3318163) (lf 1220741) (lf 1220741)) (node (lf 3959775267) (lf 95662746730542) (lf 3959775267) (lf 3959775267)) (node (lf 1646665) (lf 16845471756) (lf 1646665) (lf 1646665)) (node (lf 811051) (lf 1044917583902113814) (lf 811051) (lf 811051))) (node (node (lf 2214731791) (lf 1135001673023848492) (lf 2214731791) (lf 2214731791)) (node (lf 62125695688721) (lf 8855419040162426601526) (lf 62125695688721) (lf 62125695688721)) (node (lf 1728595) (lf 1044959919260631078) (lf 1728595) (lf 1728595)) (node (lf 974947) (lf 855775194840023078) (lf 974947) (lf 974947))) (node (node (lf 12416393367) (lf 15301640197) (lf 12416393367) (lf 12416393367)) (node (lf 34638441930791) (lf 131955757547606) (lf 34638441930791) (lf 34638441930791)) (node (lf 1794139) (lf 7674521151578461880332) (lf 1794139) (lf 1794139)) (node (lf 1007707) (lf 936857580318883910) (lf 1007707) (lf 1007707))) (node (node (lf 55528894275619) (lf 1135033558995271782) (lf 55528894275619) (lf 55528894275619)) (node (lf 1423171021246464044) (lf 117653516222542) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1892579) (lf 7010609502809062080526) (lf 1892579) (lf 1892579)) (lf 3457327))) (node (node (node (lf 335897) (lf 3285391) (lf 335897) (lf 335897)) (node (lf 33538124849165) (lf 8486529190285791756334) (lf 33538124849165) (lf 33538124849165)) (node (lf 14564270277) (lf 1022435872601735188) (lf 14564270277) (lf 14564270277)) (node (lf 1941613) (lf 107762474844186) (lf 1941613) (lf 1941613))) (node (node (lf 11879587985) (lf 12080701492) (lf 11879587985) (lf 11879587985)) (node (lf 1080961229026295952) (lf 138550948364346) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 51133264076821) (lf 1022421581366280248) (lf 51133264076821) (lf 51133264076821)) (node (lf 1126034062429536434) (lf 114361021104176) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 981886983751221386) (lf 17046683655) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 105015642742935) (lf 139653010145376) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332555767885) (lf 828739303424589836) (lf 53332555767885) (lf 53332555767885)) (lf 14093884496544902529086)) (node (node (lf 8412490009117514285188) (lf 11543347244) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 69823216705591) (lf 1135033558256894030) (lf 69823216705591) (lf 69823216705591)) (node (lf 9003056068993060733092) (lf 9530212366) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3359035))) (node (node (node (lf 1646745) (lf 3187075) (lf 1646745) (lf 1646745)) (node (lf 8707709974640019669132) (lf 131953475846196) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 51132727140365) (lf 1022407286104293408) (lf 51132727140365) (lf 51132727140365)) (node (lf 16980484269) (lf 114359947362336) (lf 16980484269) (lf 16980484269))) (node (node (lf 12013756563) (lf 100064618463286) (lf 12013756563) (lf 12013756563)) (node (lf 1482805) (lf 639052) (lf 1482805) (lf 1482805)) (node (lf 119311441649815) (lf 936853182742134846) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980549813) (lf 972878680756518968) (lf 16980549813) (lf 16980549813))) (node (node (lf 2214813719) (lf 136347495546887) (lf 2214813719) (lf 2214813719)) (node (lf 136901614297269) (lf 5637783628) (lf 136901614297269) (lf 136901614297269)) (node (lf 6107619407) (lf 81373390077966) (lf 6107619407) (lf 6107619407)) (lf 3260681)) (node (node (lf 127005875364007) (lf 1080958476085739564) (lf 127005875364007) (lf 127005875364007)) (node (lf 139650796011694) (lf 1144040757645852756) (lf 139650796011694) (lf 139650796011694)) (node (lf 62129454243941) (lf 104463537258516) (lf 62129454243941) (lf 62129454243941)) (lf 3162439))))))
set_option maxRecDepth 524288 in
private def p24783 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e565ca8c0d92b2020a5e9d0170fc92e562e2874905aa078c56f874907ae27c454183b70386325a2d1c5a3137f1d145be45a38e8e168c2938938929320444a1c8810f0d24e649c8581205924e6606858b17a5168e3a38911182a26c42d149118ade2d7247cc08305a228ea2d1d03b0a861abc31288c91a3a168c64648c9829622ae06f80828a8702ac81d86d30c9e1b2c35986b10e6240ac11780e30a8623240418fa100aa17dc45589be91bf16144c145438a86232602080431a5a32942e48d068a871bac33480e30d961cc481585b70a8522ae6968cc30bca34422a1c64f0da63e842fb822f010601543a387450e721d244b0891112722524345870d11920b34455823b0776250c1eb837f11f20bac2a18fc691931d144b0870d0d161d1c49c874912221ce446483e3047a2e541bf88df07720b9c1cd85438fca1f8c434887b10ba21bc32185430d912e563a289610e92244446483e307f223e40f58cb0815740ec369864f0e921b2c5ca8f890156186435986b10bb21cc42ed822f01c6010c0418fa100aa17dc4ac89111292250c1dd83b91156076c46f494399f232b42f28cf2815740ec32780ab128608bc31286b2a077193c36586230d6240e6231872e92873e245ca903b16ce1d2467e894305aa40e281dcf89172a196432787490d6e2d9c67e894301ba09f481ccad7077627aa4a1c9411286020a81bc0e1010502ae7c48b950d961cc4312862319fa40dc05583b916cd40de3a48ad681571b5c3658a7d06662d9c01f86590776250c4f5808305aa02ac13e4f89972a1b5c3a486cb2056186467e8f890e6633b40a3833318ca0c2453e4f898c322d9c30c8f88a0571b2c397814d0e613e267c483b915ad168e2d18d28974707ac3a2874907f22e8a7dbc7a50ef52e8e1038cb0972b40ac5b38747172a34a42ad856517451dfe3bf810b10be1e5a5f6c0631f6e209a5cac7471a522fb42ae8b94a06b1df44388812a0671d143a483faa0571b4c32787490d96186481586b30bb609ac1eb503181ae020a817c14d010540b62c28bcaa0571b4c37d86190e620c842ed502984760eec1cf5027859a1a6c1595025898e103c21a502386ce0d8407c813f023d408607081af00fe12ea42dc3c910b51fa63f487f3106d1d8e3a2869d0ec5407e314901d81be06ba80dc7f30fd140663e9901790d221527e4c6431f921f927e3c74107be3f1a80ac74105d60f741cd475f8e7a1d7c361839aa0273dd4441501181020b82807c42b1a1d403606a80b4a017195436c854ea01310ac2f350078c5240161178392a00711840414fe18e923d5c1d88f5905f60bf47f04f718e921d643ad86d11ee140067db80629eaf1d2432d824d049e3d5a7ffc7a10fb321c43ec4ffd845a18ba7fdc8290fbb20fc3ee4ff98be218b27fbc85d0c853fd634c87609fbf1d6436785488aa31d2436e82fb05fa3f7c2a84ff18e923fc42a54ff38e92056c2a6854b0cb63fc636e83b2910b1bb454b47718ee222127f7c49d0d591dde3bb88830e9920b63a483f30d421da23b3c893105914de34c87668a6703e409242dd8a6601fc29b42d985ba01e416c4fed8e7a1d2c7f5c8911fd31cf4386868b0ebd17ae2dc85ea9fcf0fd43b14fe5844e08842ed4fe38b7e170c10148598eee216432148358ea6190c441889310b11dce3b98834905f221c4174fe188e23f7e237803090a7214c44b4fdd8b82170c0184fdb9116202e434880a9fb31aac7ebc885110e218a7eacf5b10c13f4e35587b9112621827e8c73d0ebd3f3e2de86fd0cf6176a7dfc5bd0cfa3e8a448cfbf11211f060578db68eeb1dd43e047bd8bd21ef4429c87b10a53f361e483aa871b0e343214fcb8c8620cc7e4c86910b93f1e175839a9f8b08f417583a29f87131c2854fc1905a3efe44988828f7f21a43df4fbd817202dc0128077023d3eee07881129f730ddc3edc0630fb63ede42f877e86c70be436f80fd06c517be20384368547014c2f782a304053ed60208221036a078219cc35507110cbe19786d106713ece0298223053e08027d8c4c70a9503d607b80f50dbd3ebe17783aa9f5b115c25b4fab8dba140a7d4c03f028a020a7ccc5f108b63e627d3c1b503bd3e96111822104f13e8e3a482470cb90006005800109c610627ccc0531f313e86029822501053e7e1fb86a107f53e7610d83749f3722043e14f99840a00bc21c4f9780aa116c0414f959d0a1a9c73f4f9384e20b827c8c7450dbd3e3e1c883890df60cda7c6c16102ca0cda7c5c16d02e20cda3d2c8810f493e0e0298f829f0b08847c24f89870e186453e4f87829206ba7c2c053036a08127c0c29f1f013e0e102801901053e060298223040d1ffe43f87fe9eff1d0c33d86fd0ead3df623280829ef73dec3a988830eee1f7c435839b0c7e1b227bdc6350c721b241cd8f7990de21ec3f14f7780ee14d27bac8930fbd12e639e82eb0e1e0e8c7b3875e896712cc03d84b89ee7126c23584849ec316dc379866d1ec13dc632583aa9edf0bbc19b4f6d8b7a17627b5c45f0e5d3da63778671077a1d327b3c8951ecb221c3f04f6385ce0e6a7b0c1c30b9d216e12383ae871b221c42d438b871a01f41c54f5f880e115437c84209ebb1cfc0a8839e9eb7224c4484f598a9e1b741d84f578a9e133426780309eab16fc34f81ff0bf518a603b807d05c1189e31380810c51) (q (ReplayFast.packedGroup 6 0x150c4a0895705fe02ac23a8ba907ae010445483bd03863a625d4caa11737190c4ae4aa187e214da42ec53712b9190e2c8892688eb255c33485b70dde1cec01e804301562a8429b895d118e1a4c5cd890f077208f417383e307361f7c3f2889310d2220c42e87530c86248423c84751ad5203e434880e97370bd41238fcc9543255c1ec86690dde1cec46381b1121e0ee411e82e7139f0e6c3bbc7770fbd272e39d8feb0e9926be27089ce906b1bec41a49a38e8208f41ed839a836300f402081b0931b00fc020898185de0f1419b496b8622212642488690f95259e1eb8e98927300f402082cd048609ea3d9c84710f61eca48bc7bf0fc921be43d84bf10dd20962278824914b3de43644835807e010417688348f7b1a3c38981eb0f7a0a623dcc8930f7120d61bf8334904b268c03141b1848e06c23c3c06f00e60b5a39cc6970bed1766293872e8a8716f437c86190bb106c61e4827e815706c401e80410a8602ac32c87870d5e09ec30a87470e8a229439c89af139616144c047398cd617f42db87470e8a1ce43a486eb104a20d2481c869109122be66d8ca504b630fa452c97112d616144b147878f0e06c241ac917115e259c4d08997131a0eec11d868b08da157441a48258dd619a401f803d0082010c2db87390dae1b2c20b85650b9630cc62d8c9b108e21ec4448753076a097c186833711491e1e01e804312423474683847d187d1df61f58aa08b471a2c2f344ad90e21df40314343895640d403141b1895a1b2c81d85430c4a193c1a186b70156168c3c388ff0c2a17f42e287390dae1a8c38b8d1d191a20943968903010614b40a0814718ca2ea4688844317ae00dc63c804919da04d468e80cd0c9e1adc5cd8251059a24e401781b108422fac652821706162fc60318fb703892fae6838c7919da347436b8fb504da0d946618c3f068211f45514bd78dd619a42db8335066606f41da85cd0e9a2f16423887b11112e6e3a48b9a9753319401b80cd0dae1d243658439005e101c683844912720b340ef833517370f5c2b58cfc927331e40248ced026a080c661834104223ee2481c0d505a2313c3a2874903160ff468148259a3a1b2c47f8c8d019a1c5c691844f026e1694255881310e22094291852109de240c21c84071a0e1374694490389e23442256c6cb2076150c312864f06861adc3c388ff0c2a1a8c38b8d1d191a03345cd87331a4604dc2d289391a3a348c22786d509de14844128871102612b45d489030a0e03545d6c13f01052ea62f78d0708f634a25cdcd1d173614b404180d50926313a5cdcd1d127310ec2468d1091ff23244558732919b14c404148ab829222aa3c3c04f00aa1e1c39688cd120623fa436c88710da1b22481cd1d1a22123c62748ff8daa014402a850712ee348c27b8d10919b014463c478780a601443a387450dae0d943c38c79119a0d0467648cd80a6330a3c3c90b1206161447f43438156168c2a1903b0f0e0d0a2b5c56b13ba0ee44ea456b87760ef453743438d9615ac39986af0c2a18942e28cdb1a4623340418fa9024e0e1c0a4813f070631946468c79006e03a40658049068624e41028fb5005e329421082151a0e112c270877f8efe018a1a1c7450e92081c1fc8cc31a060d0c1458a22919b348c66d86d50cb2193c028804f00a6015463c8c4f19860ac46888507051a13dc46649cf939e042c465c8230f2722043c94787a07602ac2a185a30ad6037407084b111950b2e3c38f9b0595273e2258522919717146918c8d119630fa4d1c9430ef52476412887111bf1e840d448cb884a341c69484dd090216845c9456b8b8a1d1c2b580dd01c212c42128d291a0e323461f8481139e237c5d045758aae237a2b5c72d0d5e189432c864f0ad614c4293891d1f2e0144027805305622e6c2ba8c6b188231c41468495119515d60278575134631222bacb9b0aea268e27d89a28aeb014436b805306ca193c32c804f0562332c2ba8ce493471d1c3a28977135616144d14b9b80a6013c0288c4318d232dc27d849512ed23165f58565174115ae2b5864f009e196402982b100a21b5c1b28ced19b631e46278cc30aeb0d0414688c48ad7020c29687450aea2e6c2b5856d0ade2f325cdcb9b17b215fc60845758e8e1d142ba8c17179e162c60445758e8e1d142ba8c0f0ae62f522bac5750af22f125cdc581167524265a388df8ab62cb22d1c5430c4a40ec3a387450c9e1b2c2d186b712121ccc46f891d0e8e34a45cacb9517362eb42ac8bf29737154c2aa8b9a972b30545d4855f17e12dbe0a0811c939f1664694491d8a622446258808291bf26c446f89ce9213193c2d186b70a86189481d865912220f64484891d0706020c06b82b30e8a1d2456f8b7d07c628ea48ec7450e922dbc5be490987b21d1436b874900a2014c4e7891d06ce0f7c48447d190f61f42488c5430c4a40ec4888b951819244632785a30d6e1d1c3a284b116fa24445a84ba390f621be43786c8972b0e0c3a2874907f6340a4dfc87110491e4643f879092731d1432c864f0e9223e61fd82ae8b47150c055903b0d961abc2d18733137e23e40a4813f12712dbe56f83df156124e636a8505168615d42c585b117ad23e631289bf0e8e1b5447c82d101063e5c0288507127123e631286150d961ccc4df8749172a0dfc56f895911f22dbc55883e31745) (ReplayFast.packedGroup 6 0x1ef2439c711201121c63a38fde90d71d247ac44b987be12e2345c5b90d1521a63a28aa090cf1d147f3485f8e822faa2d1c5b90b45213e11788aa908f1d048144339827e0ce2422c0511f7921061ed8fc4907f036c7c9439f8e820e7a2e5c5b70b95042601b81088bcf16e42f341c78072071a0e4c0390391071601c81c4883300ec20c441b8076106a053c035014d028e01a80a2814b00d4052410d806e0432058c047016107be02581ee83e3012c0f841ed809607b2087c037021d107601d841c821700dc085442d809a10b2217c04d085d17a62dc85e8907b221c42246c991261b223c0c8930f012056449884e8f9f224c3e7401390be004a3fdc85f0ff51e9e42f87a68f17217c3c5480390be2052400c85f10051db6438876c8ff321c43fc479590e21e523f9c87110011f563f987d48f9b1fcc3e647b78fe61eda202c8410809207e420881e901b2104406483990d23fda415c86910cd206e43d88788f9321ec3e4481790f6206a402c87b108d1fc63f8883c8ffb1fc43fe47f78fe220aa3fac7f1102d1fbe3f888048e2b20fc38a47eb907e1fba3e2c83f0f891eb641f87ac8f5320fc3d447af910220e23d5c8810fd5090643f82408ed721fc3b5478390fe1eaa38ac8730e291b2643586c8880b1fdc20247818fea1012120c7af0481018e3c180628ef71e0403147798ef6018a3b7c77900c5004e3b780128edb1db40094cf3882e19ac3788487014209fc0de85ce87371d041cd43a38e820e8a1cec74107390e863a083a08e971cec3a547538e761d4a3a8c73b0ea1151e39f85468b9b16dc2e645cf8b6e173a60ac055182930360278c0c96df01445b74ced809e403239cc5bf0e71339602a902490b71d2442d4ccb8486409a29bc7450a6d330e3a28ff48547088c1514cb78b7a3f92658c03f1f7517be02a85ee8a6701442994cad8e8e3ec2654c7491f5d32961108fa69937089c7cc420180a60802101c0530405081602982048413014c104443980aa10e221ec055087910de02a8436886b015421a443b80aa10ea3b2c7450ec91d863a287608ed31d143b4420780a6081a0efc04103bd15363a3854c8a971d1c2a543b38e920eca2a4c7470a91153e3a3854e8eb31d0c3ac41bb8b8606ea208c5c1082102e602780b88bf716fc2fd411f80a2047a090c0510241049602881248247014409140b7809e02da059c04f016502d602780b4815b00f40564113807e044a08ec0510239176e2de85da8bbf16f42ef45f98b7e17e22fbc5bf0bed17d62df85f483bb01040ee41e38082078a0f0c04103c1107e021841e8847010c211442180861082212c04308490eae3a483aa875b1d241d643af8e920eba1d8c7490761325e39d8f688bbb16f42ee45e18b7a17823adc7430eb51d5e3a187568eab1d0c3aa4c1b809e306a4e7c73b139d259e39d89668f9701043e545438cea150a49cc679127132363a3900a98f3014c7f14c7180863d7a635c25d04b235323b5c76b002531a605980990136197262dcee71dc61c6c7664c4996ea28ec15d89f0988710e42e0840f0dbd310632b824f049a1b7c61fc4c9099600c24d7c133007626ba619c17d02ee0244056468b8d1617a260dc0d718193056206843698231b343974c0d813602d25d4c04f00a60ac24e7c73f0e822bd23efc6f90b7a176c398822b0fbd186637c86190e5d260633681c304c1259e39f873d1835233602a85088fa7372c1468ec087070e0c3e9485d8a5e233242ac141027e1cca3f0c6d10fbf1cbc398814d07111f4e1c080828f9701ac01081e08f8f014402983668f6b391470c81911b311dde2dc868f0e2607ac2f4474d8dd619a42db873b10861f1c44185cf062a138c3a946158dd619a423ac73b0e9902ae2df861480cb255c39d80430a8602ac032893908ea250446e88a90cd21bac41a88f71812243c11d83bb0f6a14dc4ae87771f8d1ed6175893911520eec11d80430a86250437586690e760f644e7447580ca24e44ab80430a86010417f894111520ef40e1896700ca190c416895c87f31f2c0d8c8690f6901964ab873b0086150c01f804103621b342df86db00ca11d44a088c7121e251c1fc88dd0cd21bac41a8337066a23dc1da836907b60bac0f587130ea60d1c3e8888888eb01944ab80430a8602ac377873b1282231c487866907720fe43a9888311261f7c5f583d907c621721fcc9210aca24b2032c06500e606c47f185bf00de00f402088c7128e0fe446e883517e60f0c47b82d7115207ac6538c2b04b6323a1fcc1b10b7e251c463806500e63f8c038803f00820bfc1fc88f7071207ac6548c530616323a1fcc0ab175106c60218543007e019400c804100e602ac0d884750eba26044a088c7121e23742db8693047a0f8c41a820111ee0fe430a870f05d6251c0f58ebd1d0e17242f4885110aa221c43487e10fa63f1c1a383b506d20cba604c3c517e700fc02086fb1edd11d623a898112ba0fdc29b4981807e010446e86fb130111d641a88dc8363010c2a18065003201cc23a82010c2a2fcc0d8875d00e20bfc039838900ca0064100803f00820fe4463890f11ee251c1f181eb181106c60d8894098133acc6f6830b1d0d06c647b88c7128e07ac03280730032080402081b11152070c7444bf381563fd44ae474f8e761d3a5f5c23d1ec52f5e1d281748c2b185439c44758086))) (q (q (ReplayFast.packedGroup 6 0x221e6ee804b1b5201346eb8c4f189a221c6e9915722b23e1464d8da10bbe37842e48995134e14444de515986ba1b7c207843ca2af456464d9157027e1cda8acc3570e65455e0908c9b00561cdc8aac2250409454e2f8872ea193432408e4cb1827632c28a8c1b503b9453e0f08fb5045a17da8a6c5e1045a3db282dc4a5094228fa0aec15d20b54476372911c8aa31b742a8514b882e44c28a4c70f1fa11aee11581e28d731aec32286b890e716e44394f0186da3c028a3c13d023d45163a58fb90e393f1634385b90c0a3f128a1c81511054506445882b0d5115462a784710aa144fe263850291bf12b446f513d8cfa09f288dc6090e39226e80d889b1fa11f0e88d85cc858b031c16280a312861f0a7dec71d1f7a179a89dcfd10c7a0e6a26bc7c910362e8c18984d70e4144e640d8864a26f0bd41d55135a04a107c2038502a267240c41951318b96120c897c80d10953dae21284611ed544b611681e2a2571d14894c2ed0dbd449e11d839aa24b06d41004fd58d0a1c143048fd51fa1444e8898898a247076c33e8278907b20f44315121a16e225a88fc6090b9a446c38f511d8c12172a88dc83d10ed44660a5911781c206ba88acf5b1fa1444e41586aaa2231bbc1dc8474a0c319f4830506d8e9241b27eacfd50d5128662b08a158dda1d2a3eac77703d6215c3ea834c9427443c0a0811f16de13f41ad910c94170d6c5b74a05942628545028557141528562a985611429284e5038a130ab62862887c0fb01fa443639386dea2170a440f6510986160712883c121220b03f407d86dea1970504865510385e20bdc1c4510185f609341d850ff8fba1e62875c4410806042c8758418a1fb04fc1128357071d43ee1928112a1f319d431647c58e021782163c77b0f8a0b1a3fec4190ffa1e3a87bc62f00fa14ea7f1c46508c6020403f8fe3072143d637d872ea1e7038c25e50f180ee14ea84bc07d212d43be875810aa1db166c2cb8f50a1d71ff43cd50e9829614ea873c72d0c5d4396114827e9fb3198c7ec50e388ae1422870c08105bd437e34f81ff0bed4376324865b04f1436e33f907ca1b308cc233872d0c61435e212841f0a6a14e4011862110b942ee06890baa1ab03fc36f50d3805a10d2868c0e90215433e0db81e0a19b042400480a2a19713fc08f50c986ba1b7a863c7a90f1943162ea84208f4703ac08547838f26042a0f8c1f10f061e8a058c0870161430e04780d101691d7e3a090c110721f9444c875ea1831afc3638f679fa23d9c1cd4fd99fb21d2a85fc0df1f0d400e0219002a17b1754212456b8ad62a0c4f883b715bd42ee04780aca173131c28250b790361c7a54bc6f10de61b9454b50b58c663f42859c6c910e942c65e285caa15f051419b50ad89be042a855c355024542a633886ed08e9214e3868fe910a6168a853c1030061429603f8390910f115444350a383660712842c7492109428612383aea13f04f4091509d81a602da654c24b19513de63768f78a1130bd41f890892115426e3359070a1331e2c3cb509780ee0b7a84ac46d090d424e37b872ea12303e408f4297846e0a5a7b4c37f1ed1423e12383c90755423608c8348a1170fc43b450898ca60eca843c3e515b5421617a86dea0f31bec83c508383861bcc2e650818772217a7b4c2ed1ed141fe376874ea0fb1bfc3ab48678d42219a83dc707174541e61bf8732a0ef0bb41bf8330a0eb1c0436f507382a20e82838c4170b9d41be0ed8336a0770f14177903b075932a61e28ca8875b0f141d6506d85de3104654506b84520b7a7c4c7011f1141a662083b0a0cf1c047b6505f8dde19c482f50659f5a16c2831c13b023941860ed85daa03340641a3505f877a1d4a82ec5b90e262e8a1d6c2ef0759416e12783aea02b08ec1dd9014852f02bc34a82968fdb1fb43ca8108a0b3196c13e50578282048a82ac225040d414e0a5853d20a301ec0d7504f82920e42826c0770979412e17783329f4f0f247d35049827a0472823c1db208b19f42f050438c6e1d2a7f0c15b1fc141061ea8756a07f1304272503d85de1b7a81dc3b104960ffa81ac8950ee21d2a816c6690dd61d2a815c099017140a61238ca8a04f074413c50258816107a7fac69d0ec132de3f988128bf317d42fc86450d3e32dc7fa8200a047143438e500d912211d2805c1b703b9402640f888c9fef035c1594ff5836a176a7f5c2e707723f9e23a901307393f96405881c9fc71cbc37d83889fbf19ec37e87549f9b116422d872e9f8b21cc38e8fbd902a21d27b1c67b1ec53eee04b80b29f731dc443b4fb7827e04727d8c2330c553ebe37286010e3d3e9e12383b09f370f141d84f9985660ad412482049f2f092c1d54e85812e02e2740ce851d021c6c73a42c98ef61f141644f938c022a863358aa09f13076c1984f7b9f821d4a7bcc6710ea53da637d83329ec71bf47b64f5f812e02d27acc6490ea93b0635087609d7b1a843b44eb38b963a262728e87903e212a722c5631c3319bc3a54ded81ae02da6ccc6510ec1061e6ce81871b1135ae10d8fb89a9b08a40f14d2d8dee1cc2691c2310c553476016811c9a2303e408e4cf98dce145438e4c698a12140c265811c97d7131c2a44aa1882e172a455c23d0745224e06a80b6910f101c21c48818a221c7243fc73b1ef521ee0278c6890f31f1c81147bd8b72) (ReplayFast.packedGroup 6 0x1234005519f827e0d5408e50d5a002209c2904dad833236b2080c10121a9466e23f80872335467603e8079035d466e05e80a484d309a432e519988b2020a8cbc72b01e946561ab8390a3271a8c259519181ae02d2140c467232109de13b864b050146460a590da8f0700ac10082f90dbd147e28f8783104510d622b8434a31f05341c8516f829a45ba8c6c1dd037207828c5c45b086941d61769074a31300b4200811f09de10b28c3c40708aa107a8c2c0c908fa02928c1c0c908fe460604480a48017204c40887f31286002c221842ca2ff08cc041517d8296034c0d7517b81b206ba8bcc0d3016945de882811e86b70d6c36f51758282047a8b9c0f1023d45c61a786dea2df08cc1c9453b88c6169c29d400b801602928b6c017003e020a193c015003a020a18cc32706321b7a8b5c443091a12a2759c9431d6543fe09883091f3a43fc0875169890202928b3c07700f614f2194c40908410c6e18c81e0812b044c18d83290dbd024e04980950cb9459623090c4a2a308848a8516380f202040568029083d1dfe01b877ea2c300dc099844f0efd266e33c899aa2bf050484850db807a03640414b958dc611d21e8c3d121b5231620584228aeb15d45ca88c50ac2158c5c845758aea2e52875c0eb218f138c87540a7814e431c851515d81d60c2c084515b8ba63ed23eec77b0fba0dd28acc07b00f210848abc02f03c1232e075813309be042c465851ca1d303e45b74f7780f63dda828c14b20a243a2400c20d03660722001c8012002000c2164f7d81c63df28a9c03b089640028a7cb550bfe2d5a87ec0971fb943361bf85f099271df457083dd15651df61f2877c98ab31446498cdd061a3152820c67f0d9a4102857c60517e941863028b60a073034465f4ffb808200f413f4c578112028a628cffb18ae0c1c6284ffb86120c2c64a4ff9871642bc1c84bf183662fc26bfcd7f0ef13f5606280cd186d3f3625687790f123ace3c990cc9aff1e4c0874cd3864a17c265fc08f0165329e6538cd3041e32fa653c21d0426329a671c6af1f61326e07589ae990701e403b839298e301fc0408392989f345c3538cd0988719847ea4bfd97ee17fc5fe4b6d8bfe2db22f8c5bd0b8617c25f6c5c919052f1e026804918dd272636c85bf0b8210dc28349bd8b7a170c11681e0934f19ac20b8eb2933b34142708d2093370b5435b49958b7a170421045a59a42346c2d28c8a92ff0b4c11986b28ba300fc2e849538b7a16fc036806b0c5523ae64985c919c5238e0a68083045e238a473cfb5055d238e115827a91a7080c1b248a38d9a119481c47fb8d9a3f32394c58f0b222f1a2f8c22b03c1175e11983888ba303cc0488fdc886316f42df807f00fa18aa0aac15902aa00c220dc6850e0a3f4220cc70120c1015e02480571b110dde5f6851c86bb0ddc7fd851e865b191432582b2837319f47b6405981e2047202bc04b1b5201346eb81b900ae0d5c6de80590df61c041ae8ddd0832116c22a8de1065a374a20cc7010df6012c6d4804d1bae17cc6e988e71bc20cb638d88d313363684270832d1afd0d760a084ff021b116429c4059809636a402b83571b7a06e40268dd7196235fc02c8ddd028213fc22c853918e21be43938dd31f6a0d746f04059996235fc0258da900ae0d5c6de81b9009a375c08684e11ba6115402c410d809636a4471830b1b423ed42e986f91bc21c6c4cd4059996235fc0dc804d1bae31c420380590be5015e0dc804d1bae17c427f8ddd086223ac6bf80571ba631c420385f30e0201662e885d71bc1015e4758d7f086201346eb85f109fe377427781b9009636a427088a300ae238c02c841b0b8a3ed46d085c9061637846de872921f90166028859d0b3636746ed813d01c2020c7d082211b7a0c2c6d0405789c213bc003800500ae016417f86ff021a26743cb879b0ff61fdc20c851d0ac6377a475c431009a375c2f884ff1bba06e40258da919620cb419486fb0e0236846de85f31ba6234c6f088e7844e3fe2469c71b0b9226f22f9c407084110c60268dd70be213fc6ee84ef009636a4218845b08ae11547c28de11bb6374c6d0859b0b92106c26e8dde8837001c02b80590a3a106c3fd88268be306e40258da9009a375c64d8de10be23774469807f010211540908dd3005603c41028d7f0be613844cd871b072236f2469c5f11bba01346eb804b1b52326c6f088d3024204ec09f8d7f1b7a1cdc38d899b09be377a469c1b9009a375c016802b01e210e46bf85f30bae1c042108dd309c2266c4ca871b0b9236f41938da08baf06e40258da921fa36f438d899b11d613841858dd31b42175c21045f3809a375c0258da90be61bec63886f9229e374c6d084e10b9226522f8c04d1bae012c6d48c9b1bc206e40a08459024214e407886fb18e21cac37c8d7f1ba636f47da835d9b420c2c2e488e68373012c6d4804d1bae313c62681b9028213fc22c8539220e01441ae83570e6217c46214887a20a04720dccddd009636a40268dd7189e313444385010dbe0d740dc88d3040a089c1128de10e5e36f438d895291a701346eb8c4d189e44142808ddd009636a42f891531fea3784469871b1b7a04fc86448d3939216444bf48879bba012c6d4804d1bae221c2f891531bc2269c1af835703fe372c3b18dbd0e36234c1f689c8934f313462791050249)) (q (ReplayFast.packedGroup 6 0x10c02085e0a4eb1b9c20b8e89246941c65e29070a4e7056c1258f9aa4e31c7426e85ca8207046c2658102a0f716e483d526f8d360ffa936c5650ab62eaa935c3cf1f1149a617986de88df149c85c43af84960ecc1d782fb05fa0e9c328847108de47a40298030a3d7156c8f54ee18df23b82933c6cf0e693e6e1778f9aa4cb11442565263882e46a2273c13109cd49863688734a4bf11ac41c525d891a179a26ac71d09aa43ea92dc05300aa17ea92cc65b04f5481e3419206a4af1c2c17284d6a4ab1c0481e4949929212a2929c3c91fc149460da8202a49f1a0c30287070bd149361e28fe0a0530fc4814524b82b632b2924c15b240933a61728ce8a48f03ac0845245806e00ec27552438c0a1c1c38f51d985ee4762920c49d235147f6378866523fa2a8283bc6fb20ed48fe897909499d31b9c3e4881b09ae0c4c39084df19d148f626386dea4771a3442c50958ab2425291cc2f9006122063738880a46f1a1c9165235882e43ea919c14f0a9922063848880a463357423d8d5aa45f01f4318522d893a1aa2915c6870c12198420b849d21f620f641e86a8a267198426186e708da105c89990fb029e212c406881f090e13ac050810502f547068e08df4906f20dc6fa51cd85e2473270dc4c30d1208f43a086651bea386c35f86c7106d48a611a8838a40303cc08948378e8220c441b8ba3203618fc1d144d78dce135a77fc45f083d37d62ac92009b2b36546fa8efe9f971d040a88e1b8ab211b47e54d9b9b36067c70d51cd848a4732913c6490cb609fa205c40b243910262de867d208e102490e522583f606ea911c041007a09da239c4730d5936be0c68daea443411c20c9075243f102c90d521da08e106490dc461083d2ec6332866117614866016815ea0df1c048375217882e47fa90ac1fb0e71357e77d847d1abd484e2358486a423036c0564fcb9f964802907c16704fd48363398838a41708bc16b4ef383a209fa70bc167064a09da6fbc0f9233d365677f84df09c63bca6c1cd831b2937d66fa84dd1bed365670b819f1b29360e0c4818d1b0540a61e190289fdf1a1c7f7520980f201dc1c852078c0a1aaa902c54b0a9a1b7432d83b0a403130c90052039206202c679511f8cc2447a900c46d0a8d47fe330860923fa43ea899c559226547f641e86aaa3f71b2442151f9a33e047408883328813102432e51f7845e0e428fac45f084144ce37886610c12130c20b846d0b9644cc2a351f38d121aaa8d0c3ef234147c6204841ea3df018c3fa84a8a3db051c0894eff9dfe37e42708ef4a3d7130c2a351e5a30e3db422d91e49fe33fc432d854c98272f9460c857f18250e9e36e83a70a9d47a61578ced056d3eae7d591e796de142a8f2d14d0c5e3db2005c47f0015478e1c883349f8b1b9c7e24ee18bc245340ee4df19dc237c42708ed6a3c319e435b5027848a409a8efc2ed03a247628eec13f023d476e2fe86aa81333a1405c80990761476612481f90375475e31e8fd0a35f19a437585cc9ff3133c12282f103a206ec1fa829f03e643748d785490d9e3fe2267d1d102aa152c2a684cf23ab11c401851d383fa06ea8e8c4cd239f11bc2a451cd83a206ea8e5c2ef1f4d47263308609120620ac87d847b0d5146be8d786dd0a9146be2a685490d9e133419881d102a9462e33c824704f1448630491210835444e342866108361824889508ba116194c8d751119eaa462c86f48718eb61924438500da01a3f42488c4af1221406638981eb2032471a840d111202642028e3c5ff0eed449e17383b7224d42be30490aea2e70db4385871e86bb04e41ae50d788be435a834c74920d140d6331903480170324005451f8266147a053c20d014d02560a28094800701340014c418e92310244dc70f113540fe376903e8f0731e43c150f788ce43da3eac7130fa9430631d90c0a2931a148a451658cee470a291c4530a4545760989164a06f014481b51098262457283ac5bd20e925fe33c897ea1cf085c8844faf8466439a3c0c7071f5d16ee2dd8780880b16ec202507d87a641f229dc14b0a750c6e115831aa24b04ec8b9511d8b4e4462851c20d214543ee330911ca157051487d48738d1a21ca505c0fb141502c605e80b08e1b04fc855468b8e1a1a2a2d1c70d0b4521063a08840907f08bc41f45f38442449202bc04700ad115622a85f2a08f1c0482351c588ae30522f7c4550bdd32960208ca491370f7c44d8fc6a35f0fc489b5035a06a4522179c2f3235d470e1ea875a8e9f406c447874ea3831fa41d051bf8c6618e47b351bd88ce14f2817c22f205d46ee2108029015946e61a98fb2a36f118c29c506783ba419c0ef45db8df2176a8dac053006207f408e51b381ae3d7a85ec461217942b607581332159148e09c871b0a454596185810ea18b1a8c25b4061845a1754030825103be00bc8b24061845a1754030805d087e3acc17f81e1005e43128d8c6450ca609e27bec2311ef912f607084bca35f0bc401851ad81ae12d281bc13d206d40f63a4903c9f473e9c7d191ab82ae054c7ee503f8aca40fa8d4c46b090543c67eb86ac981f115c21b4bcda1e22f342c38c0ea1e316342c18bd4856b01ec87842ad856a194c15651a78b721a0c42c51a583a606ea8d1c88b1206173a8d0c2f51f2d45ae0698f5e9f8b1c442888fc4a1a304a4868400ba2d6) (ReplayFast.packedGroup 6 0xd1c1b48c430dc622543b888991206225c0e3870b05d61d041a68b09160216dc334902d1746136426085cf160606f45c2832e869b1b8c175870b07be225c3e8834d112a1dc444c81c70eba1d041ca833b0cde39149538b2f0b6e0dbc5d18b31097e19e443783fb199628aa1a3cc430dc622543b8889710361f441ef870b05d61d041a3872103ca47347778b09160216dc269902c9ddf4a9c497892d099d310e37188950ee2225c40d83df0e160bac20c85fd0e3e0da46218ce90a8b151460b8b009887071c6214ce996564a9c5824c439f121b748e7921c97b327ec3d483b90dc622543b88a75254e29c25c2ccad17d6059c91349fb8b222c924f8c4a10d5920ee33289fa86e31a44906434d809601241a6436f8dc640d420d88971036226448186850e16444c8908c4321f60d248e480cf06e20dbc8a9883b0acd226e33485ce8c6b19bc92f45458aba386431a854511063d6c7ba8ce890df1d7c3f1c4690a911e661dd87a88ebf1d04349823d107118ee37f875889731d0411d866710710e8e1ef82eb0e820e8c25c85490fc618ec43743498dca446a0f7c4a1094a2e120e3c3b503de1ea444d81c713e22a0a0e3c3b507be0bac3858bd910361f443e48f670ebe0db4374917306260c441a483470426071c3cc90d0838f06cc0e3489b876a1ea40f7889a93e30f3c4f847a98e161b8c7e347818ade2c620f7c3df0eba1c5c1ca833b237e0bfc1b6838b07f63bba0e3c7ad0f5207bc3c081c6a37f0f4c3af8a74913708ec44d900d8d222c923afd29b076a1b9c806870b24ae2a0c1e78b11076a0bac1ef91bf13e208ec3af8b24a5370f4c1da925707aa0ed44ea823b11361a4453951d78b162ce2806c70b1f8d3d662a5854d0d9e3d627e3c2eb07be46fc23a8fc7201944f612182b084df16b48db85ae84cf099c137865c99d3475c1d1493d81e647b214bc2bb052d0ace32c82b29103091c89e4121827604821e8c3d115564b14440893d16aa2cee1e68f7e927b24f458d8b072456330c5ac493d90be220495a92c491034ab44408b5f258a4a7449e83a5255e2cec5e7d29b0ec122065e7929d0e160f64440893d076a2d7439d92c507a21c5c44b92bb14f60e2c674493da55a4b1449e893b1fc122064408fd0a58f0e2c9639126a58b0f4495092c4a58f33a43f152c5a53a0f441fd500da37e403260bc4c3182d3f1e441863d1eea3f1a961d2bf0ea940561dd9015216b404c3a94c178ab618d685a86350c76305c3a552c18ca20ac2674c70b06da33a288ac6630e950fa61f491148bf33db48c385f8a57f1b3c2a4525786da0f7c17587050e822f6431f925689ab135420d4bd38476226a4bfc22b236225fa420c84117a61dda269c4d3174540d63429034a57b08f47bc52b58a7e0e5445252ab8e8208ec906c46b24193e4e3738f92a53b1d9495b50b58e7621b45d18895111242d294ac5bf0c4e34aa90bcca506c9459633082bb21061ece3d98980a0fb0b9c18a48498386420c4248314a0370fb47e84fc987ca449a7b3c3e30d2608f47b348a5968e2b54447c3cd25390f4695a83d089ab18242db87050e7a1b9c44c88971206206c26a8ba291031a4458d474f9eea210a1e8cb5f0e9e1b9c3b283d907ea223c51887411f922cec2608709114a2d641e88a7b05ce1c2426086e71fbe2d542db860911010f4634483d107a62c1c4f48f7f0576485c5aa48a58e8219dc8b2907d1fbe27a453d8b55224e0b9c4524fc98eca0fd4518888f047a1d041ec874f25562d1c94a8beb198632b453d846916362d6458384b3029e3a141738695015e127433283a318963f22743c41715423a1c81f4f798d2a11ac42c4f5d8776211c7bc488f87e22b523f3c1510ab63d743f3901b0ee6223c3a9863723d54aee49e893b24994ae6329827c8e9f1d3c95bd2b516bd42d685a874aa3ab47448ea8548a56b164458d52b382b211c42a751e983f247a291dc67904f9410e2dc923a905f20bc3b8904323d51d3e3a7907587e21d9260ec60918391d3e37392ad0eca0f641fa8ad516ba28c483a8a7b0e9e1594583507596ba41d4958cb3b255f163458d507587ea28c411e87410e8a1b9c263907516aa19a4957888b16361a542db883908d22faa957d2a7160d42a61dd90a8a55b4aac5a3474f87721d3a955c587163541ce7ba9072a5530f8484052a78aca386291cc2f724714a9686182b09997090c1668ccb218609f2951cd9917d54a6e328929aa5431d947cf8760a53f19dc3aa5295a52a19545f54847a026211a94ec7590d9e1b4494c529b898e153a94cc15b07624a5e32d854ea52b1d1c2639228a527010401f83368ebf1a44235875ea4531bfc8944cf39016240c2db866b245233ca452c5b7114944ee7068f5109c23cea2f5c1eb0bd544563498fd0a1833d6c20d4c17a22a220a5ecc7e3112e44ea31fc63f2181217e42f8bcf8b2216245e7485f982e161c5ec474f8e9e217a948cdc5031a39da947cf211e2213846fd528d8d9e142a945c5050a12132421b528984460b5a870c07b21c14a1e26b8888a50b0f148455283879a1d6a7abc15b1ead4a066e2819f1c613e5e17783c51f2d49fe22e8424a4fb05446fa527b829606ba917d1bd08ce48ba7cbc3f31f2d42ce34e85f4910342cc440527988be109293ac55f0a2a1b9c91a860924ea240c360887d0e3920de2618836a4ef)))) (q (q (ReplayFast.packedGroup 6 0x48d6581922d167d48ce37f8b429f7b18047de522da46a48a65e29070a44f164458a50238c1248b2429c8531fd2109c44b85031036408a130c265018e09828e1c60d042e46ba8d4c51507a145fe37f8b24a2731bfc56b8b50a25f49c48164fff82b64a5c7cd4fc78d9e140a161c13503523ffc1ba42c185860b043ee4fc1965633ce2ae8b0097471bfc59a4693a25e2e8a11ad2270df608d45bd425587763f1a11ac6fb166608d444586fb238645fa11ac6fb161e45fc7e0896f0df609544819083037a105c2b2880b0cd21cec2db8b2313de1a4423586790c6a121c3498235014244e451c46938d2616dc9148cf284ab25bc8bf86690aca105c48190830b6e1cec12a91a8a4530f0c3af8adc84ab202c235825506e1489e6618fc0a3cf01ec03f81aea3a7130c20b855909d5473e20b923f2105472636791e70a053f163308565082e3f1483851c3a0e22c3a8dfc5b7077612e44458614a3531bec591517f8df61bfc5bc4fd1a12e40727e0c6ff0df62de47e08fd0a03743847f7c0e3096d3f4637d8b329f8325bc37d86e11f8219a45878b230aca105c70c8fc59fb649027e0c6fb16e52f6e0a889f896cf15945508bc50ea52cf692e86a892df1bec3808b6512de1c045974af98d26406a4b7c96f0e02164458e496fa37e3fd44b74af788b608b43184a198cc628624fccdf51f8241c2423c847215120be2ad882e92df25bc57b86930e0a27e44418f5b20352bde8df896f16ce1c0437086cf16c21c1c34787610ca21a645b18b1d0c0a3f1459e8af70a0614348a2855b17d62d2257bc4270bce46a44284ad78da21b3c1e2929892df1c044b78a32956b1b3c7f7876092df2ad4433896f237d2ad655a896f0e023af46548af8956b25bc3808ab515ae1c041fa8b6895af45fc56b4ab587e62da24b7cab512dd2b9e2c48b48956b0f643808b611fd222543b889f996ce41c43808b0892df470c8e4896f16ce1c046548af71fd222543b8907115cd25be380858917b61c045a48b67112a1dc4838836f0e022ad45b388950ee242a483887010da21f1c4b789f923be133a5edc7051fd23f443488bdaa393470c654870107ca2b5a8e1c701146546fe3808b68a3531dc48388b08a2ff0dbc55651458e0e198c3029144a287198c92791430e9543ce23190f296cf1c0437f8b66a2671984304913295f32b041b78af8a2671aac8ff886509ba206c1a450af969e18245a44bfda15e2ff2868cb31165e1824599509980fe01f4315873684ab0954243508d8316377a21cc4590871405606f82e09fcb42648684f57812e057a6dcc46522fd2fc633b886a841b08345f8486b8dee1d521d7c72b09fa1b7a1d3caa1082e48fa127c1eb16e1026e80a8ae101362df41e68f7f16d225744b0815d16a61d6c5898b370cee15648998b7682bb3d5c435409ba02a2b848df8b5302b61c5c19d903b07163f948df8b53164e4054570815d013628f20aed01515c246fc5a9815b12ba1c2c9398a8505ca093c44487d1075e32b40ae424fa37e2d4c80a8ae124e62a144b0895d24a6325c4f9415d968a0f64846409b82b60cec14180af07ce46a41ff8db9049e026c0ae83a7076546fe2c38b26a3530cec51e83ff017202bc1f38db8a2e746bc5e2902ca2730b3413d512381d21dfa890c3b9150925fe169897ea23716f494a51138e8648a284dc5bd24a9420e378909aa0e31bb49534aa18de22a825d8c66317613ebe17b91d293db19b4841431b88ce3eba0dbc1b7063521ae1e6815b07621b444f6886aa06b01e4318496b8cda420c0e1896aa02b071c1b78b36a01b3fe46cc92c29ff319143b04ba58ab615945d24fef8ca215227f2c36d15093ee633f91c29f13117c29c4f65845a0cba777c6712029380e2b28b0299d30f6429b49a380fe268a665c29f251118ee1e9863a98873f942434c178ac22c425ecc3b51ff11dd63ba902c90df19ec93b441b80e6010401f807107220cba1b7c41b06de071c4378b7c9747105c5c2486f872a0cec43747a989ba380a1b7c7a90cee1d6c1ee836e8eeb18043ba4b85893646a24f6c6490ead2756304834922721e624d1c077096d1ea60e3839506761ea45be886f87f60f74795856516251ea60e38b77164e0f741b78f7f16d248ac589436f876a0dba3ccc68709421aa23bacfb919f118ce3ba829a89b315ec58c44d59fea2d2a25fca7f143e0aec4ea441b872a0cec95043e9843a0b121d1c2eb13450dbe0e387170e820cec1ea83d3150a4b1c4f9434d8cca3fba1a3c50908ae4a2a0e3c34d038e15141ef870b068e3f44348841b16410d361ef870b068e3f4431983e90836071c175836f0dce0d3425f87a90f320ee460b89e7145e2d3453c82430cf20b34582827922464a9c0de907116910d361b786e7068e0f7c3858fd10c7a0e8c25f8799068e0f7c3858fd10d220fa420d81c70c9227845908929124e28a41a682cd204e133a1d1d233074512fe385834707be40347e8436f868e0f7c3858fd10d222c521a6c3df0e160d1c7e88691164a29cc1dc87a8868f0d341a386ff038e1d621a6c34d068e22547b281c707be0bac1b78f7f097e135426c85458cee1d6a26cc9ed224e29fa25fc9eb224e29f21b7c9e3224e29d21a6c3470cfe071c3ad4347912a1dc44fd86e30f320d1c4f192a713bd0d1e4fd86e305d61c2c1ef8bd90a8a1b8c44a877119d2) (q (ReplayFast.packedGroup 6 0x2bdc2fb404590e625bc11a848700b6144402286e1207e10ac2454045808a330c370896f046a121c02d851108561bfc5ba922b0dfe1f8c5da405f9f4a081a02dc05f00b6121c11a86ff034a017c0228cc300b6121c11a896f052e48b4306896f046a121c02d805f008a330c14b922d1545017e0228cc30d9e017c59085871ffe2d3202fc29b0d1a1b844b78235090e19a4816888b1206105402f82ff0c121a2491683431fb246bc15f845509171f8c58544558072450c8a2851904190fd6304860116d50a6e022805f00b6121c11a896f0e021bec37f829b07ea330c14187611fea1d9432286810c4e115430485411cca122c1d28e852266378415c8c49051a409c1048ec489171c1c3858ac288ab161c5f143f5a2720a6e243855b008a0a6c9518701008a330c37d8ff50c4e017c141823512de1b441e28099169a18246f080af16310af62bd87c0853701146619233090e08d491a896e852f2abc1b78ada83e32b1c1b78afa80bf016c2438045046a1bfc02f8a3b105a069656f836f1561017e2438045046a25bc760887480b721cc34680450b960fd411a84870bd225bc2c3887500b6330c91a405b808a0fd402d8045198625bc24386cf169a02bc4be8b0d2566105c2b280b91ba1016e11a896f0c121a5433483d900b60a5c15d8fd280b708d424383d9008a0fc41fa8695015e123c4b786090cd21cec19d82ff0dc2016c02f81a50c160a6c3558865100a206c2e68725042e07c214dc04b0c121a54334873b0b6e0af415f828503e246bc421880512062164432887d08d21aa43928beb093e3e7449a87da834b08d44b786090d2a121c2db84dd21f647fc4218805050a219442c848b0d51017e243823507b201141f883f5091e0cec4b7870105fe1b3c14d87e510fa222c30a805f0a1a1374282850323fe0d7c1aa8455057a0afc6d18eb5058602dc0698e6680bf25bc11a8487245a182437083490e4a1b0c02f91c3057a210c3dc829880bf0bfc36783750fae1eac1df88ab029e152c582405b890e08d434a80af091e25bc304804505fe1b84367805f00b61464360829b0f3a21f41a487250e0e0b0c09681a5029e152c26a46c18a32017c30486950cd21cec2db860b03e246bc421880510ca1aa43558285091621620f8c1b303e2428a305c6090d2a16dc38383491f7a44cc43e8285105620e424486a8891f08d44b786090cd2121c17f86e1205a0d0c7ec888b11120afc48188171036105487d85cd00760a6c1068519091e1b041a4429ba02e1efc11a8045249e0a6c7fa860a841b012c1064875944e330c9168a3690e71a3411a848712de21cc9168afe90e701146618b208d1b011411a848712de1bfc6618b75164a48ac588460b95b208f451a45cb8eca011220ac4150c16172a2f4c57b12de08d4243868d0bd201143e0c7610d3a2c7a346c57b22fd121e24384c59656161c58a4487925e24b42628acf162a25bc5d18669008a08d438086fb19862c0459890d1093a11ac3438487237e1aa451589e310c61a843b8876917b218522a3d0130c29121e2db84e710c2121a215c70908561a347de44c595ae011494286d1078a3e5c439809910ea2e8c4b187c12396053c0a98b01165625bc2ae846d205a2224441881b0ece151c36084c5165201143b086811fea08d44b786e10d9e472421389730a1a141408e8077035641924b9c3491f7a2fea3e0c2d916622c544f182bb0f81258e0228f97145521d6661804490e72cac2b88b2c890f1a1c8114045808a121c59b4775877627ca34bc45b086d1a4e3358aa10abe1a4a273c7412579123e28c84e70e49121e247896f12c61a5c4b789630cd2123c02282350dc21f8c5db8707090e210c43a8883225d17a638385610ee9121e40a8235008a1f8c5db870715f225bc4b18669091e1b843678873173e121c816888910361c742868fc7084e179c3468b8e890f20544b989710e76121c2678beb15d22e3c234868d208617a411d81e5239a27f2439c873171d2be64b1848f008a25bc936902d1116240c5508bab0b0e2e3a4bec70108aa49e47e3497b96261a5e9148aa0891f08d44b78609008a1a5c4b18bbb1806123c5f2469792de08d430080450d2e2f844b1896f046a18040228697176e123c5ff46978d2e011459b46978e021a5c2fe85f508aa1f8c4b78963082e159479d4963808a1bfc5be448f8aca25bc334902d1116202c931896f082e1c0479d8455084610947a1802900f6123c05a8dde914315ec5ea48538b1a2c9a3f1c0451fea2c4a3afc57b15fd18361b78aca89db02bc6c44487973a3ffc93643438c121a2415d8fd8808b1b3c91f8591008a0d0c1f28fff15c50d0e1a180450b22163c5c08853170d0d0e022875f24ba48fc36792270b221b4434f925b12c63ffc2678ae30a960924912814f03a2211c4fa40458dc208d4382922724ba25bc20b856520e2222440b881b09da222c48190831542183430585fd1f26202c916875f0cd248fc367857d0b221f8c01c8487090603241a1804512f622844be9215099d13b628c8721026213b23afc23524ba489c2c887050ebe41c44418f5b15f228a23afd23f24ae11a411a925d12de19a42c887050b6e28fc57c88990ebe2b5c571525d8b2245fa92bd2bf247d214e11a896f0c021c1437086cf10a549562c88b18a47f16442c48b18a07f105c8389009207d) (ReplayFast.packedGroup 6 0xcc40de8b7d090e2c4a127c283125a16fc12785bf0b8624b4141820907fe32ba281cc6d068232aa218c431125a140c3668ae9132a1cbc528c07f01020e424fec07f01020e224becad716ed25ee6428c810bca3222349c6690dd6468c81645038a061a4c19085f092a716fc2e191548a0725ec4a98431125a193432386cd0a0625f24e0cc8d0ae925f6359872f23ee05144ce85bd0b7e2edc5fc4503829a25ec4a98431125a193432385bf0b86170436686b10d661d5c7f1822f01c647dc102916d064e01940188503138233042f28d0e92f710c46954953886234ac5638b7691af34ac68285c919451a5e57c8c888d2710c42de8d2b1a0a25f4651409b81362dea127c24f147910c649685bd0b7e08cc4bd872d0d261a5c4a984311f622e0480184650712235c528832513fa1b6c3668f8b0b6527f632b864704fe0b8468d8d05187a2e8c23e89fc94a31b344bd864711ae1d5c119892d0d2e10c42de85bf1f6211944a98b8120061cb42fe86db1f1e06f44ce8bf9180e346c682917308f62e72485c6f116cd235e34b8953170208cc218900312f624b41c483230e5a235a47fc6570db62ed234bc97b0e5a1a5c36c85bf00a201544e08507130e403c4d546978d2e25ec31182330d9a242c4ae88fe92171a5c4bd8ab70d261cb42d948d7933a2cda127c24f15651a5e4bd86230d261cb42df892d0b8608cc102864d0b7a191c2e086b70962108434b8ac111ae3ea44858a51175207ac64c4ba98b7a17044bd86230d26193421082330c8e1adc25885bf125a170c102872d0d2e2b0446b8fa9133a2ffa528c5bd0b8225ec31186930c9a108411986470d6e12c42df892d0b86081439686971582235c7d48a50921732ec6598bd918a5235e49685bf00a2242c4e088d7139207ac4d58cbb18ce13dc65a4ac18d26193411986470d6e195c5d48ac112ba2442560c97b0c461a4c32682330c8e1adc258865717523ea42df892d0b86081415782b10d9a01c41c38855029226f45608bd707f6195c36d8f5f07612f5e32b864d056242ec3268657055e258c5eb83d69583195c3268ba90c8e2b02349c69316bd2b0660282789573193432b864705a20ac406b86b6956f16f42df846519c51a4e34986570c9a16fc49685c30466081455b8ab90d5e0ac406b8f8712f61cb455ecd210b3a322a55ccab712f61cb42d290bf189d2ade4bd872d0b7e24b42de8fb117023f8c7c385a48d272d7c2df892d0b8608cc10285fd0b7a28f46608c9115822af455c8693156d331e11985bd0b7e1b347d888ff189d29464ce8a509933267455e4c918b7e093a4bdc5bf125a08cc2de90a50c591d3e4f6874f224d24b64b18b7d0b7a24b44bd4c7f96fa31668908ae0989f193432386b696cf19a45b3499d933a318a602c6d90cae1b6c32385c30b8209ec0b980a902d6429a5fdca8512ba193432a86db0c8e44841de8ae11f4627ca4bdcb3712f62da25f6ccd1193e096c61c4be59932337c1858c5897ab1b34399492d8d9a17f4496873117a92f8e64885c9198d2f860aa8574973f46ac1d9492d8bfa191c496864d173e1aca5ecc4e1166d2e7e5cf8bd58b7a2da42df8b710c022dea5dbcbff0c0230125cfc96112ba24b42fe8b9e976b46ac1d84b9f8c9a191c35888a301c60e0a57ccbed18fd2a7e2de85bf153d05562e185c102a92a7e54e85ff153d25ce341868717c1258e32386cd0ea924b657c8b77125a0dfc4b9492d96ee2be44b1904116fa16f45b48a850de61984563892d15c20ee45898b67166d24b657c896312c225744964963950a17c42de8b6912c627ca5c7c1c313e52be657c843117022e3c0d78b9f16bd2e8e6518cd704b630f25cfcc8b0b32349a5c7c5bf0b7a189c323886b0b7e16f431386cd0e66149c2fe850d0b7a2da45be8b37168a2c4c3758e86970316f42df8b6b80f601e43154afb8b7e2dc234bc5bf0b821a5a51ac5bf0b7a2be45bb82311a4601ec170904114692be65bb86cd0e6225ca0aac15519192ba622f8994958f16f42df8ac716d12b5e51e82bb13e52b1e2ff8b7095871a9c66b4a3596d22df45938b131f8a2cda4bec5c916d125ce2de85bf16d22dc42ff911a83bf16f42e1826b0452077a4b7cc4f1a49258e0e18ca2925b193432a86db0c8e3e8a1fcc2e70de608ec0e1898107f20c4248bc5bd0b82108a455c0f921f921fe233862a90eb459c23184ba90e708dc8b247e38a4e424a3edc045252641b23dfc0df24151ee623189110a791eae23190308f3b115430490b711111c961e88b5a8e0328bc15d89e68b3f3a0c2cf8f4c83fb00bc0fe84368b4316847a446ffa4721b7a37dc66f0dc618148a08e188dc3188c31280828d8b1b3c30646c1a53e12da35fcddb092a3d02346c6e3228918f66a78d6d1aba0d4c11282008c1b014402a850a8c170b941b684d68bd32b6c590858d24962cfa2e5c92d125e020a28cc0f120c5140e02a9198853304fc8484293853218f414942958d1e0a5226acfaf0ba617da24fc0450e8e19542389268891f1a740fe85fa89171b1435e86bf0d8e21fa243d071178a420a1efc3df229111563318474852b0f6c1d181eb122e0a52215c22d03bd0d0e0228337066608ac82742bf9c6206146e2429b905a0b62048c091006108d63a3923c840f0114020803f0669026e04d8ab2834b01140398041007e01c48f1405b8bf6))) (q (q (ReplayFast.packedGroup 6 0xf2c33889510dc623a219fc9ab07220f2c3388afb12a21b8c382873d007e01042dc833f1132225c44a901710361dc464b874b08ea0ed44a0860b0d161c7c38e8369065e2364470833d09a50cfe1c883cb0ce22544371833f11d311d41da841b07220f2c64b88dc867f2bec1c8895113560f2c382873d11120cfc3058940867f222440d888b202e2bec1c889511fd226ac37187050e3e1a2c19f88f68c1716e402080430bfa18142ee85df0cea0114483899911d20ef430543cb915224e44a6824315f60e444a886e3007a010402186850cc60f2c13d8ffb05720ed422a888b10561aac2fe86090bba25021e5c5cb0722254433e8941245a24821c8c92112ae21bc4a089510b96105c039807113560e440378b8111ee0dbc1e5825105c22e3c1b688dd173f06944874b8f807a01040218e931ab6096c76343cb95f6105c01e804106de0f2c34291ff11520ae4121867f04f50f2e48d83cb11752e0649c88a90b9601cc03889ab072200fc0208b8107a60cba5c0c41700e601c41c888dd0082010c0e18e9316e30db447b41a585de06925b3c4a522812d863318750937706546c0441b9376106a57dcec112b92be637c904495d30f1c5f949b390de25022e5c07500e201cc03785ca87970f2c4d948b78cd219c445b4ad79f060aba563c3c317e51ec62db88590f6226024d3c6f1134d1ece4f683b70f65261e4c380831357190c4d5439d85ce1bd42b2866f07392b0e02282ed04692b062b28f5c953b105c7b0439d877242d41ce4a358cc63fb2437c6fd10dd27261ea89b29377011417692929367090c33f8ffa9357219c4ae498790ce26cc4c38867135626ce4d989778b1e16444bb49b380aa014428584c712f316242c889789357015402885870b1a26cc7e189aa915728f41f2c3e514491c6e7fa843a8a0f12642d444db8cd6452a1cbc49509263cba1aec71b06b904ee36c850708ae2722084c4630a69023e06280bf011e3f546118109184a46cc0bf8c2682130314047813b1faa1abc61d80bf1846042461584db186a17944dd804f11560e5a4ddc7cb0b7a16fc0208ac113750e5e04780c5027602fc611810918563f543578c3b09b630d42f286570db616fc6138a9d185e0ec456c8397146a30c2560c5c918512a7604780c5027602fc611810918563f543578c3b09b630d42f287cb0b7a16fc0ef8c290b922d8251ac2a51bd9023e05f8c4d011e33b409d46af88ca1aba201c403085904ee54e90c30275140e06a850291db28d44768bc695731a8c1704ab78466400a54fc64d0cae16fc2e18225040608147d0835301c63fda0e4c051039121263798848953b032c0628c2c946b01340258cb491d723ac68547258e4a2cb24cac2331f51256e0a181ae925b036493d49178af2217a47cc129224523c609e81ae8d5f16f42df86af1a4523b61ab895291d7347c27b8c7490ef0eec3a947d9898213aa3e5c9171a091e966958ac31a351e863d084f109ea31ba3d0cd0909f631ca301c13d2121105636c837980a2015428341c981e23f720e2c51d23521482048c5c30b8200f4048410984460a8463c40ed90ee1c72002c7a10fb21e7c3d28793026200dc10b830b22ba04241bc8375000a003407780ed0e161b9c25681c503921b2433688430829174633591308a070a947dd44db8b7e1704607443181921de21a0c2a511250c560a5901c856f09c416c42ab854a32fa127cb490386279a09dc0bf0196311202cc6010bfe2dca00fc01f07b204ec51e824f00b2195c36d895d07ba2e7c570424f8c9a195c0278053056d04ee02c83e7003d01963558fd708a901664968ab2803f24b4559892d0136093c51e892d003e01644b184310d9a25844ae813b0e66019455c82cf10b9019609d864700ca2f84693413b886228d202cc5bf0b86088c102401f925a0aac09d8059003e0fea09dc315003f04ec00f83c515090c562fe843102760aac00f824f125a16f43668a850682136c5b4809b0ba21cd418a85028ba317f4218892d0b7a1b345b4809b17c62ba439a450395d205bc57c44db886224b436d86cd06820cd218ac0cb043a17f4218892d0b7a16fc3668b7116d2026c4ad895f158e0d04301873505922ba409a88ea8277258c5be850305fe1bbc39d82e5003e0ed42de85bf16e22da457086690c2a0f2444588890276240c3e4905d0b9e0c5426d8b3680b3193432b82af00b23402281c39505fe195c1558963003e10c4496864707ae0d0413d817307f62f921a0c64d0cae16fc7c288f88557093c51e40598b7e170c1138204803f093c57d801f00b233ba09dca85171e2da202cc431125a1b6c366813b18da016428c833280b30164542413b80b210c466e892d0db616f42df85c30d9a01241a0812d1956081410482ab1f023e141058227188e33141988cf7018223b454e8a9f0c060b2202cc43119ba140c49685bf0b860dac09d8cab040a08241558f811f0a01f46238cc5192a315402c8c6d032231ec2e88c2f04b6021c162413b8862337417f892d0b7a170c1a08c6d0f96047403e813b03c231423e5c2ff086233742de85bf0b8617040788c51137a078467b80810bca10dc678450380a2014c281401f886216f44ca8ab7003e01a43e588f10226315255bc995156e41044ae8a8513e60edc47f8ae0956f2fec5be49958d9a191c3ab84310db61b3459b85bd16d2) (ReplayFast.packedGroup 6 0x81e01a80bd0edd08064e1867f117102ce03d80790c5d029e37186ef110901d612f80a680e711242288f3080e31984384851313a901be147828d1d7d010e6da8da705163722020c35506720114443403f894a1274575403d802a020c81782310e6100ce00a80e31efa40bc398401b802a01445d640198dda156c7bd91ea802f1914329827e802b005c00a8033118e243c00c820705c60bb401e83db11ed006600b890f00321b0c269803c80330da400d801508360ed44a8847900321bac26b879d129900f600d801508360ed400b890f0066231c11e84790032151c1cd401b8032005c00a8643006620d400d803d12ba231c47b82eb07b600fc1b49019128e1a741fb8768807f006c01988c7002a20d447b8479003200fc020832f076a151c1d1403d802a20d400b8643006625741de894c8037005c4874019802e243c00a80430032411c4a04019802a010402180190f8a250200cc8a9003211e41dd801b08f20eec1728479002a01144a089510cea1b8c4a684750d120aec1c7888a8037005441a8017008a010402189410bbe19d430982951299006623c80150082010c32f87c5116d005e12a80159242249c172807109ae005424e894c802b01bc26b803300e6006c16d8075096e005405988dd007a005c24b825b003234da00bc673046e01bc26b803300e6006c16d869508d601d425b88dd002e00fc0208ccf1bde3a34666830f061a0e34906886311161ab423a89c480e3006c26b80171176080445f4019806600fc01e8019008234ec6a58d5506160a3c146863c803701c414283d9015e01bc03a84d7096e2e6c00a8033016600f400d80430ec610dc1cb847d091a34d2142c28909ae005c4e2866f11ba420448d806f0066135c03982df05c101c626b80170512271433788dd0dde1cec34a806f00ea12dc5cd8015006602cc038803f00e6125c0578d7d18960a141858e191b76222c441863509ce0b7c1c4891b1b660fc41438dc6892f135c0378075096e005401980b3008202bc6cf428988f2080624e866500de01d426b84b711ba00fc02080430e761bbc10084750e960a242408e9f061a3802144c03f007a010469d830d1a950a1601e80431b9e120469b4201893a199434a846b00de01d426b84b71736005401980b311ba0064039888b1106203c41586ad0d5217f410084971896109c7bc90b3050a080c6d24201893a1994019803f00320104039828f05120a347bc8cb919fe317464e820106a60c2c67345cb8cc64aa226bc64319862572269c03307c2231a23cc01712ad0f2e7688d5904be3a4214ac033118e22a415d8294802f005c49d857b124d0ef61fb8536852b00cc4638947121e23dc11e8294802f0ef45f88016872f0e5c6e7848d1b99005e3218033002e23544e3868913660ef44b8866b07961bdc037803d008601cc3aa87590cfe0ed446182db046e0aec76b8d53199211e43d8863b11dd005e1de886f002e006c0398075201a3fd431587e309a234b437b87430ec21d94322864d0eae45c436f83170fc10f7e33b86990d650f2e3218971082e26821dec033118e21bc4a0863b11ba00cc7dc878710de190c4ae88a90386330c4a8804100e601d44a686310576182474743918dee1d621c7c82b0082010c93b85df0cbe476a1b8c47f1da90d2e0228f6e867f1bdc3ab43138ac612947a642e58066231a170c3c924450956022898c83cb105c2b2831280670b9401982e103ca2b1c49c88350b962bec47b894d121e255c1ef889104a90b964e481e484ab41c449041e580660b8441a85cb15f622a447b833f03ca255c172870f04a9079645485cb007a010c437894103ca24841a5841704be35c20f2c03305c220d447b8ae9121e2bec45481e517a50cfe37886ed128221bc4ab42e18b9600cc57d807100de0104021807300ea237437a833f06e2250443785430df2177c2f0861312ae253417086450c9624844a38565146a0f644c38ad686e322a40e1834b8b9601040218921082e3a8219fc0330696250419f8920869701040218af8867f24e44a6833f1392255a19fc5cb1f8a249a189d05f178a3d820ffd0df1eaa07fc39690cb06c90b96604890e8583012447c41e58d22249a0d2c6eb1c8900ce2e5807100de01cc03a898700660e441e58afb03ca0694479823b2152222c47d85b70e7a0dc447e41a583ca00cc1e58391034a23640e1848711f5079657d8951038e2e7c1c8895115f61c1401985b70e7a0f2c46e8c97077a0db4172928680670f2c57d839112a21b8c382873d00e2010c03989ab09a6222440d8033071e07944c9890511ca0db41de83130e41079601984d31112206c3e8833f13562bec1c889510dc6010402182c10bbe1774367864503ca23742698889103626ac57d839112a21b8c382834b16e21c821a5c39107960ef44d5807300e200cc1c784d311122bec4a886e30e0a1cf402188f706271f241b682e509ae0c4c2708ce083cb1c14480899711c217dc1b682e503ca1c841a5850d022a13d428289888583134c444881b072225443718afb0e0a17f438f89ab16e22374019c4d31112206c445882b13560e441e5867115f6254437187050082010c17f8045034a182c3e285df0cea17f438f871d0066246c48986850d52127448a4033827200cc0e38901113a241c28b868505821aaa305c993120a0dbc48c44d38722)) (q (ReplayFast.packedGroup 6 0x416c46e8a40901320244ef849d13c1202635182bb10121f6225dc4630b4e12ea493c0471b09030606080c71a6124960c68de0924327ac15d8a32923f390c0c28de0923727a415d8a3092331be47b648a18ae2228248bc47b21d524568928519122732c402287fc9223165c706490f808a0c7c36f490da0660102483c907121a08741078eb6921b241c75582131d95241e108821f04363aba482ceb9041e3b32480c21f24c923fe17a87d091fb0bf435648fb96e612942508b8a91f30f9c51247fd89fa0d6a007c00f033226ea007cd8b033e3842004c9af09c2002400787fc91ef11fc23e8dd08e433e1c39081ae91eb3f9405148ef82621dfa474c8e911de35dc23d8d7091e71bdc7fc875491df11f423f8f3a91d33cdc6ba84811e9922ee249848d1bad204e7ef92789023085c10d8e908e1f39042718e3887970f2c635870e8ff308f445d47ab8b5a16a428fc14901c20952230c2430b7a19f432e445b809e1eaa000c47b08920324254881310221fe44a1800122d10ca601b8fcc8547015422d899484cf06d415184610baa3294194826689ef13dc074851e91cb052c29a48e39d363bb41858dfc822b04543da817f030a363a113c053044e020a470c5930d15237652d849d1489236e12f85c913d500fe01f8ae509422b8a46cce531cc21a9c732478192f22f32345c68b0f0123560a7839c9193131c7c848c78506178c0f590551b523a1405c80b71c92009403b80d3023a39a40bf8e20918701141bf8730918301dc1c448bf85da0dfc14445eb8d1e17aa45dc68910b122e6261846d082e420c45b884b0b36203424148b7882e3a2484148b580fe4132459c22d04660a222a1c54316d11bd654b8a9b0dea2fda458cfc10ab6159458248ad848a4692454c22f045609da453c6770d321ac2239c665105611cc41c489f8192460244dca2b145248ac5134809893a28a23fed18508fa1ff23eec9d1015e27d21cfc23b09721f941cf47d9961a0aec51347c980a606d426747c18b7a1be436f47598cfa176a391c2ed066119ee11483308b9f16dc186830323f6173a339c5870f81185e09c87dc844308849284093812602b20fbc1f70c2e1ce20edc3c32396091c177906f0cfa076c90746198dca1f0c391449f857647ca0aec15d129e127c49586ed0ab622fc40e881712062224339893f0c3224c42bf89248c33186488a894a8c33149c30c4673807200ec33488a88ce31bb42ad88b9201244522d1c0dd096d13a64d185aa898308ac1c4449f929e05744a285a3093d062e1e2818a893f227c49589350dda127c46d84c1121a20bc49283b509d2247a260c6ed077222ec3e4888920fd127e44f886f121a130449884c717d6474424f44c18dda1cec2dc8039007600dc38884c10fb2207440c881712061b2444482e305d619c447a88a706fe49ac44d893e8b4724ac2b2891e89d319bc45b83c79fb61d4a0aec94512aa05744a74201806a00ec2ac846d0cca310c45c415d82ba24ac01a8039007600dc43586490cfe19dc33d8201115a22d43788673210617fc4598843109640345f58815103e230445884e90b4505764958bf10dee00d401c889f1296247c33383c7126a3f7c3ac893f076a420c42687b702ba099411d890c878f199c01a803900761cfc2ac867308da425449f8809100e3dfc40b91a7117208ec37a890d078e236a27cc0f523d913a627884f909d122fe2ad88b8917700e401b83b920f922e62619244916f00d401d921291531bac2e7489d95960ee45384041827e010200ac015153d072600a81c88f5700543d54899802a46aa44bc01511fd225600a8cc682ab00540aa47b9802a1ee2370c0150dc1127e00a849e8dff005437f415d802a0572448c0152471221600a91d490ef0054929486f802a4932267c015099d217600a8910909f005481b4849802a46d2179c01505e520d600a902e905f00547f0480f802a3df23f3c01511c5154600a85508fc7005486b47e1802a41a23edc015187d1f4600a8c408f8b00546194383802a0e0a3d9c01510b91ec600a88c88f3b00544274787802a3e82018c0150061020e00a808286e31e1c1b88edd08fa3b5a1b8c48106e11e1e6ab8d5508f6354a3a5c58713ed1cf623e8d408e43052c399471f9362161c4c1470f9ad2096c74c47098d3249ba0c5c01511fe177a0c3c187033a062c70e47038102458c0eb8424850f052414346cb85de1f6a356c6dd1f55083601c820c8d5719ac93146958cda21221f2c3ed07c91a4611d87b287f30edc1fc46718ce221da345c75d122d19d637891d2874f19ac1d346738cd6473a321c6e3228518f6376882e8c6b01147c644038882100a081c2f90205182e022904a8bbf011481e4547808a44aa198c04506610cde02283368667011419944d7808a1c0a269c6cb0d9a1b3c04a4497808a47e223cc6ed0fcd11d60228f8a886f1cec31a441b8de625aa1edc3cf1c2d0ef6372911e874719949204231802a119c11888c8873701148ad435786ae3eda1cbc3971cf2068c6ce4397831e06346e5438f8afa15ec593436786ce0d8407e91dc871b39046ef81851d050cd672081911bbd0c3e0c08d8685cb0b942ab8553133d0b964c7856113610b86033801d07aa02b216dcd3d08fe38d214ac06900ce06ba144c04506690a1e64181ae850b0d541c5427f81a63e1a12ac0151b71) (ReplayFast.packedGroup 6 0x194c3228ec10d4605640c2c0df05be0b640b290e482b3438484b8fef0b5e14d2010c4a90eca00840be83a50ec219343a281590e4e0404328915f0c8a21ac1eb865304f63fd423386a3045a18ac0e9872d2542234c36e854902be00747608e85061e1ecc05d90bd04a20612187c57507190616266815d96fe06120acc7610c8a21ac01087650952457c7fa843b0e2e1a8c0be83a507ae09440ac85930a5e05742d784b70176035c4d08eff124e261c2668925061e087446f812f0256378a266ce7d1d0637ac27188f4861f11342238f3282b31a8c2598be08043236c23388e509521d84393911d02961d948af86510ca619147fa8ec10d4605940d6827d0fc60084315912d00d60564474874a82b305640ad8549099a0c3c1fb474b87961d2a010c6211dc200844a048db895245ac88e88f30eca1d8432686530c8a3b043a2816504fa260c51a852f11b62ad45bf48db971e1cc44a589190d76236a254c4a902e91fd635184b3148912a63b086511fea10ec25486cf0df249e420886f71762153c393872b0da2194c3b283d91d821a8c88e909d013e029406f82d905be01ac1148223002e06ec01880e707921fd451fc8e91dfa381c7a68f411e6e04c486347f591d222ec5c68a3f15c6420454347d9892a3762052cec1213a44747fa843b176a2e3c46c85930112260c052878f8332376a254c1750ec219343228ff508763b043b287450d46447484e8a350b2614bc0d689f713a61f643968983171e2364044894b173602965c78be308fe02943c787f500e622ec254494b8e5a409493c91710fbd1f663518ec1146a06b44e987610ca2153432689f70a5e427488e814b0ca619147fa843b0e621f8c5cd86a311d2252c3ec874b117609ec4b2822d1281252e4a58b91175a138c5b84a1d831238524ecc5e116d5274e298852f173d0c7e56c89d913a6420450e42bf857e39da179c31f045a433a102c2f3066d080e10288670405247e57d891f130e1a9c4a749f5857624fa3a5c74b13e92f8e06480cf018634ca0c2cddf030a39024a7c94f1cfd2f862b1898291b723a41e587dd11b5008e3959197012a13e4268838500461eca5ecc12f11bd27563b1886713a92f5e3538f3697a704a40988e288183032c0604bc79c86389c3538e3c978b1a9c7964bb78e6203d404a4bb591ca23cc2338a44975b36c472781911c452ea6035803c973f00f403582de9737376c73081911c792e466da8e250322394219ac3351cc524c606d803c86272bec46c817f12620c4c3538e42971f35646bc86a71ae92e066f98e0f0d4e381a5bfc8b1166a2c442ac8b509377258c4dd4b719722161c5bf4b6d828e3bfc2129025005a1f0418e8112948b15d44c1c9831e9926ee37b83d309f1260e77286a71ea50b8637b80db05c200f2495cee511c737cc2718ed88303003c0c08d91030a3852448c5631e9906060c0817f1b111ed606a803c8627260c729430f87062244398822706c904565228115061e1ed2148c313137501be4958aff09422c1a021c8dd040e01bc021829111c52bee7ca8e6e95f31b741b248bf87ee2ba445f82ed03aa234a575c45f24f23bfc81285db0f82268484d900a95d30f141fb88bf05da485a572ce570332370a148c2911d592b5e1798332824303c409045638ac62c1c60b8b008ac7158c5ae85651659158e2af856316692b1e03680690a692a7e35082df08b1249e024892691a7219c4694a9b88be47c203ec08100f92a5e03680690a712a2603d80770a71296e233862f00fb01f429c4a45822a384a520d0e1212e14e24d0d1d1134128d67bb927a93ef05044fb406f80de010a519c6470cae09f24fbc74522ed21b6324905888b3191495c40ed8dd221b4076443b88b210ea3e1c30b04190d2633086e50f860d2244dc89b146524d649a89ee92e72a2424e8a8c91f31a144b943dd87ba23e24eac6a11f3109a6139826893a3192492c49c99b5a39324e3ca29057627824e2ce5b0332371a4e1ce4b033236aa41dc6630cce20ea3fed1050ffa2dba0f7c1ef16a926ee58884a516b926ce13582d89363119c7fe4791a31a433c3c84927809a249a4cfc99f20c22d924d5c037007200d469c49a180524862039c44300e5086610c8217043e3a9a4cfc60916d9265e024899693330d3c1c547918b861b7a103ca7b094a29c2058c2070f2202c24cbc04d0096387a10cce9504323c0a029c0530446020a4c9c0d311e1263e0759160931b36dc72981911c4d26268488e52930f39bc6db81851c4d260e737817f1c4d061e0c38dcb1cf2061471949798c9609241219066928f00dc6bf48fb8d4623ec4a38b5a91eb36746a3808711e9236e6e98dc51bc2236c6d0497190ce42724b5c96b1e9e111c7a0496b88a2110c7a244bb81c21a8c25d495d8a8e4a824abd19b1dc925164a28d93017a350a05fc0bf12ae03240618d3092af351405e8d96817f031406680bf1a6d25560e6828892a315042b3494f9bb6061471e494da2be05da4a5cde5033235ea4a3c605183923ee47d860903dd1686876859f0b4239fa4a2c0c5017e34ca4a0c1ab035a020a032c6630dc60192484ce53032a389a189c9090626155c58248f59a8e37ac47a8e1c927f279c2c389e0927728bc2c38a288c2b185437590b092731f644ef4935857628e2498ce611cfe05fc71e492b894a127458d48dd8d46))))) (q (q (q (ReplayFast.packedGroup 6 0xf340ba81af22fa2dac081832d07ca27144748dcb040e00fc0f7874f0fb9040e325864507fa0fec158810306b207fa2e6c85f11c222822d1d085110d0f9645583e507c22b8229dc7430a5a221c27e91128a6b36bc73542dd85ba2934527855714950cae1ea90ba863b32c427e804506560f3c18e86df1a5222bc50244f992361c04250855316290b961728991136e156c4d6443ba04a461c28544118aea0d960378f4c86971a2c59b855316a50b7e79e8bd71db10b7616e85530ac2296216eca550ab62972152c83d0b990826918847f09023bc20ebc6450c960aba0c2c5f304120bc4198415d825e37e20accb090bfe2c2a075c1d70eb1003e0078e47032a387206dc0d71f75003e0c18a1c8003003c00086a306c9000600782dd0002051c137800f0002051c3518ff514b646dc0b0816f00461f0c029cd990a99008e7fc875a801f1a8c0008147224a003c011816700a502963ec8f3e80a73b0406d90e10a69008e3518001001e008c7608158804744943b0864d0ca2194c3228ec1028e1d1406f816f030a40742a6802300a5003e000800f02da430c89281670301003e000800f01e6051c7fa9125014a044c02287610ca619140b4827d1d823a1435180eb08c612dc03c806702ba2dac15285e103aa133c49d89f5130d0a9677f921f031626820aec0f3028e044c02287610ca619143a2816904fa21ac76087651fea1a8c39888c315d642ac7cf891902b6261c1a5892118921c041e5838d0bfe156c50440eb800244940a385af0a6a119c48f400f814a1d8432680010e8a05e43228ff50d46003c0a384670e4e2db429a84f90b5e0cac4ec84b6801f02943b080010ca21534322886b224a3b043fa85af1bda057400740a5800205843b08001224a19343288653028e1d142a6911d176a14bc0d68023014a1c9c11384f91f36257457c92a0814b1cc437c92790149008657d818311b1000616f80eb0d46008400082df01d605047fa87450a1a1a8c76087612186047c15b843b054a191407e80fb0eb61f0417c841089531e3c730441191b62bfa16fc0010d460b7c23185a285bf104425480eb20ae1d9483a917501fa1d84326895d0002430c7fa802d0872457c01283550676104435180d902e202b48d889b11dfe0b7a208c0eb028200047fa87450d461d84861811f22be10ec32286510c9a03f407d886b0a9a443c88287c1008a1cac93c87f50a5e168c2d7905702e20cec16fc8d91702260c17c878f05be3b9c79e8f0715ca138c87f42df8d4e27244e188e306122a2a15ac18d0312362206dc5311d82036c16c82df04e208bc02940eb9d820ad407586a302b10ad629d84630002104407582b5218914ee000841101d63fd435185af21ee430c48f44a98b5e0b72208c0010822118c253c6a30b4510467fa843b0002430c0758181123e05ac39685af1b0612a44a782f92502081c58d8309122103ae00080d90d4603ac208822f1d820b7a208c00101b23fd435180eb063649ec2d3816321861d2c48486a71bc2067c72140eb8d46052c00080d902e249ec0b180eb00a60d967608a4085f322ec35f40539d821d8429789d30ca6014c368836507624a82075c00101b2052c0b1927b0b26169c17c8ff50d46296c00090c31fea10ec5c089830e9603ac271853908be3cf43538ed881d72e043a588d901d6242420886a704363c1a208c037124e25ac5e9874b0a76129c3bf42f98002036493d85a70296058c3b28ec10ec223cc297871b213a19442a6871f07ee1f0c3f1822706ca1b7417c82f708211f0e5bf89828e3f000406c814b02c61d84328854d0ca63b0484e927b0a5e1c6c47985a702e20ec488086d10dba0bf439887e3082310445cd88bb0e3e00c4054880913191c7e4b2871f12ea159419a41d383a6178229dc8bb23de134606180cf1b6d13365bf8f52856b0ad406e85ae869724946cd43419c3a067c6ce410d9b6e068c7694021a0ae219c5204001821a000401086a305ba0b062d782a588c63fba101c3411d7a224a086c6a3004204342318a89096d043600080210b5e0ad40868f5f02e904367fa800100421a8c2d790f7123e457c0ba400180421a8c0a5853b0a72043422f80011482219c75e82a520ae0d2c3a54001804214ec3518ff514b62e040a58a890a72117c086807d000245ac05a897111b2009c82b918f01d6080c4cb890713062e0451f82c11256138c3538f3c8003008429d86a31fea296c828814b0a72117c0868593099a05ec8af8000899b008429d86a31fea296c8288b81029614e422f810d0b26059446c80eb0002427c3b28355147e0d2e47488bb15fd00064c18b81171e1d2c47488bb00022e2c5c386051e790b065c78b8112d60b0406380c91dbd0b0616088ef1c510c3e7828ea91c1a3b0c09887c28043008402287610c9a1d141878f69099a4a8432982ef076204041a585df070a1cb432288d3117e419c017815b09a1236e5928b1d162a40fc58b48d38e5a117c81292790632176a45fc76100420c3c76084cd070a191432986a304fa2a7c8708fef1eee037c2d7474b9c7a067c6ed462b9e1e11f46b344cd80420c3c254cf690c164a82187c7610c9a008402289f700423b041e28765061e0dfc1fb430f804201143988467078a0f3c02287610c9a191476087651fea257457488bf204a4532060c0c11289008625480210ec2) (q (ReplayFast.packedGroup 6 0x21fa409c22d066120266438c7d02fe31d23fec32104f51fd6653821d042a254c8668ca08fc708541078c8e8fb3235c5d189ea8d331a643ec45158a2a3d4230ec61d12091f7622c827710da3efc0f047d98d7243e435b41dd9f9e3d8c0ee802f083d0f5623e83d48fa7008400047b58e161ed23e1cb7915060db4558415d8f8604d40ae47c39ce604c46f4477b96b61dec53d47b58e0e2b123ccc93516e516162c2869e8f1f1f2c6308c7d1936347a052c78f01491616170858501351e3e24684931ba90836183820c8cbb410432e477b86da2aaa0f8c1f1180119fe302860914bd126e24d806f16b10b861708b228cbb091c33f845910da19723acc07911811d562ca8ef884cb070c33682648e971c045a644fb89e213ec71742a58cc20a92394ca7516660db4553471f9632127458246fb857628aa2c0c6fb0b0a16045e446fb97a2162c60546ef8d56161435fc581162d1aae8eb8b188d3f29e4554836d169d17ee343860516790dbe5548b2b06de2d3a131c263146d179e15d8a2c84c7226c51c42378cce0aec11b8262869318241a444a396020dbc5514489827e441a214c7b30e5d0dde4df8520847f1be439740658b721cec33186e30c0a1c1c22a80651116222480b882b1036493c2f386a924861c7410784290946122409c877b10720ddc3d6823d047e0dbc0f644f59e2613d471640ed85ce03b20fdc69f03f617ea345c6ed0dde29d213ac27515b10bee30489ec859b1a6c16691e0849b246c5ac40b1849a0bec0dd4047808e02c2334c6490ca21ac2315c62b1e3518a63678730840f081c769461d8422086c758449b80de2c8424d8b0c87eb267c5b183f516e5186e519890f04ed18565ba869316c517ce10d821d1dd117867028efb06123c622d1cb4315a20ee453b452b8a562cd22cfc8a904ee0c96192839288c3118412188e68b2f187430d808286670bb41994435a32200a421a41cb839606ea0e9c67d03a5158621284230102455a2aac4e31c11077e03d903480e7077c039408d811a022c41c4543808a44a229dc6ed0dd61bbc54a431384920c4a296cb55165a105c58345158a5a2ca428a8b408a6b0fec176837f242e41da296c5130a1e2cca295c9e307762b3a27cc38f070f1ca45af4219870e0862254c6e10e5d127e5ae8ad5077229ea23cc1c706de300a226c2f112a910465b98aaf06da29fa1f1c09b15a62aa40e38b4e87ab0c2c12d89d6870b1f2c240847b186d0d061a08bef0aaa2e621a0c5530abe2e9a14bc29716610ca623191ac862b119c23186b8862707cc158430f8f9611342208d0c85c32a941b68a7285ab1ba43738a9885a726444da841712d90b465988b63082e2c32167c2cf05a2020a15bc2d305aa020a0f7c1ef19860adc0108b58856f0adc95181ee856f07bc66180210ae22d32153c3d908f107be0f78b2d03de2cdc2bc8b1483df07bc5f892b70afa0a9c0f742a98c92194435b42a7876a2df42b086ed16262c9c337849b0ea6222c40586ab170a104c2a14219870a020a0f7c02116ee2d642bc8b2083bf2b6c1f18a3680e72bf41f08a6a8043008403981df054e16f42df86a31a3607bc47d911a83df346c3e584130b7a16fc351852b1a46235c0f742039e0604b471f40e5809e1ed2039c6a3004201cc1ea83290a561bdc072862905c20b641538ec10eaa0c4c409864911d22fac5d785891741039631480df1752405205fc2a9112501ce1538073098e008418a92b317d633b454d803f09fe0be405f816b11d20c4c5c140bf80de12a2039c2a700420c542ba83410e8a1a8c76082030eca425c4d990e105b20adc29e8251079202fc950838d09fe13e448a835f1426039437c9279043201cc18743418626217a194c62922ce404429e421984323bec6ec8d731d463d2c79a8e05008e02f4226813106160ca2189c59f0b2e166473f42a78d4643cc010429d853a0a9c32e428f8cc643c45b0428b8fa60a2c1478da8856b06840d18d88833b0ad40ce8193032e36220cecd91033a385215acdcb1c66064472e40978822349a01fc2b50681008601f80970282127c82991bd0a7a260c57d845f0b322d6c1e8802102d623a45c94097807e414c189849f012d0c4e24f803f0d463f7c917852d062605a45c08fdf24f2260c16f88e909c62c02296c16b062513e63a287fc893f00fc3518874882305542ba43678dba0d9a0c2d05503090f4e3348614879b0bd447e43af86aa24321acc667093d0d2e3318798865b16148eb432b8e5a45ba18ec527227d0a4609e901c81d71884075403388c600ca13ac6830df5010e769819b1ca500fe01f919300861cb45f04207978a3ca20ffc5751a4d0396395852d075e0d44443404390d619245f5803f0e5a464c4c1886b0c8a1d841a5885e807f00fc0b48cad007e05cc8c9803f0086039468d82911a4d039601f816f02d2003c01f831d00871d0c4dd403f807e05ac01f8171195a010c2ba8e830306398a021ccad007e05c48c9852d0e861bdc4b1886b1a5a3f7c195864504ea1d840c084fd0a7644142d18a13225a432419683e5138a14d427c8042807f00fc8c9809780de224201fc03f098e21ac3248548807f464c2088d2d10d6192c32286f72326258c3a1852d0a561d8401f8101079a05940af809701ca089c158810387fa0e5a01fc86b0c8a1d842fe867f1fbe204c29686a307a6) (ReplayFast.packedGroup 6 0x13ee56983bb13cd13de3ba8ae089eb39d40c48e2889c30c5434c4389967e160c2c68bd0870b0e241c2432d979a1aac5e6832d0d7d12a61dc8a7886df0dbc56944a383a20cc2244c6f90c2619f42fc447d8dc62cca23cc15107c2386a224cc6908ae303c68e928a8873160c2c38bbe8857054437682e707721d4c00c88830c8241ca214c7db05a5105620a8aca81db03b45b9441589462c3a1f5cacd093a2b6a1eac4fb09e9046608c8ab0875f430443043898b1e164458b438590a62d12004c00909110d6e004835a86c70024487433f8012150a14ec00905390cf60049176867300245db4269801209a2193c00912250c8e004895c863300241d7430f80122322133c00904cd010600480408127002404942e580122b0a16ac0090dfd08d6004823485a700242ef410180120402160c00906310a8e0049170812b002404a429580124412144c0090a8d09c6004910e84ab0024509420f801244320ffc00910f503d600480f483e300241b141ef80121b7a0e4c3e71565071e38385fa82bf206c33186ed0d06481c321868d2486181483d820f0096145c354833d02bd062e58e81db13c104260848b7282bf033c30b415d8c96194c358415583e22dca09dc0f9227e047a084cc19157e071c57840ed957611e457740e58b72181407640dd8ca211c442485f6813f179c4f240979fae48da048c6d10e65023e1f58a22803b154c00e40758e0a1ed2035c6e305a900ce19d88c6803f1bcc2e7401d8de222e200dc4630d81005637888b68013002436c80150036183454b401592c60072004c0150012007c32686550db2149c2a487610f01007e004801b882a0154028801a802b002414a801480371e8443a40098012225c00d801500d6052c00f80e108c6020c323833f0cae1b6c36680330e6208b4048401b802a01ac0a5801f01c2118c04180090c8e0cfc32b82190f3a006a035c01f002a1b34047872e803708ac44b801a803f03740048647067e225c00a80750296195c36d86cd0a5e06b401e801f00d60246198801b84f2006a00fc64d0c8e005403a852f029606b4366803d0d6e1d8400f852702aa1cb43d2858080eb0024323833f0b52025a004c0150012052c04280750b4e042203ac6cd01221cc404880150c8e1b34296886b02e2055403a80df045e10a40ff4091801200543e586db0e5a08c4035816f02e2055414480e5070a2dc42718c628013304400a80090d9a023e28f873280131b34399801502de023c00a86cd01be0524254883f217e164c004408f802a05bc04786cd0e6a14b400a809102ca027c32b864704f6193435a86cd0e6a1f2c68f8cd11a2e25bc63e8c6118722fb406387f5117a13844c7408f802a05bc09d808f0db610ac144413b811e00544de816f0122039404fc385013e2c02072c6570c8e09ec3e58cd119d6327c68b8c3907aa318204fc7c70f9502460b88014811f0e2400a85bf0b8622543fd88ed011e0bfc1919079064245543f1408f8466005444a86570c8e17c40b2816f02e209ec43583d7067213da035c64d0b7a191c2df86cd0d6e20e4398401b8ad633ea00ac6cd0c8e00543ab86550db2152400d401d82aa006e5bf8d26802b0054323886b00d6023c693401580d6006c0b481470d9a005429780e50cae007432a809f03923234323886b089101ae00d80850276006c00a864d0caa1b6432386cd0a6214bc00e817502ba0244358873101c608bc035832722da15240af415d80360b0400a401d8a5e14c436682711262007490840158036021400a813b958e0376323886b012d023e0b489c0802b191c435801502d232345bf8c87030631f201dcb97174a2ee200ac01b0a5e14c42c985bf0b82021421c87cb082616f436685af01221cc4296830f11da00546538d2718c6138c34b87cb0076023c5ec40918c9a006c3b0864710d6195436c854912ce164c396842b0122195436c854916fd02462da8c8719d6318464f815d011e00140d440858a4e07ba03ac6570c8e09ec3e584130b7a1f6200dcbd500ea02440a2801b24020dfc688813b0f9616b436c85bd157a0b4c0c592a109f1006e00d817901220c8c64685ad196201d4404857517e212ca00dc647012205cc19f807501ba32340a285ad0d9a1cbc4518abd04660954151801b082a269417288ea80eb024466981450b5a1f2c2de86470b7e170c2e086af02d203cc90082ff06fe45542d2833f02ce0b4c0aa80310aea021468b8c9f187233d465e847d00e91abe2d68647191a21ac0ff452d8f96104c36c86d30b7a1b3411583210f2102463c7852d0b5a2af43578abd0f1e16b4048817c8d5f1b3439786af0c8e21ac3e585bd02d60b4c0aa85751a3e3184270842b0cae191c13d8bed140d1e3e55e878e8d2f1a5c4bd8bf48f1f16b438b878f12c62702296c5a50a591f1e26e84e318bd02463e585bd05a6055438b864702d6024419f80e70aea20f468f452d8b5a1f2c2de852c8673195c36d83c506720eca035c7c700d521d63e585bd12d2262c20b89a8907b26bc630444996fe2022215c5bd0b8626f41e7842a87131f2c224844b1a2501ae1e2889900d601a41c447c78db622641d287c680131f2c690844b0e2e1f2c6908d1b18c6002461e47e38f96104c690899d1a36335c6318133019e1f8c4a344f78ff610fc38b87cb082634844ce8d0f18c613dc63b4839845a))) (q (q (ReplayFast.packedGroup 6 0x77e362853883b31a1c4f841b38e2617aa0d4c4c70e8e1f020cbc179127a05f20c6c2d912fa00120b9c40b208d059e09191d11fea4a8c21e80531686059c0008cc316e9059e2d6860302ca0f52091c1672546048c2d1858d1649059e0b3812382460ee4566817318b24a8c2c685a282e7048c1dc85911599059e4fd8c7e824729bc54181232242164453941238706048c53c412b83f6123c1fb4123a54629cc2c68a76821f39d40c18e54821b2d9453e836d1559042e3cc8004818b03e4824407f98920012020c6a3202900368b380851eed0016062800d000a39bc03f8041131a034c4ad407f800a39bc02080c5131a12bc6f980051cde01040628e53131a034c006927b1dca06bc77190ad00fe1e5c8d6878b23063b7a062c0051cde01040ec8e2680bb449428c8cb1008713f419f4041808637cc01b813d001a336c4c980571b6e0174478919d222e02ec06c80411dbe356476681310216394c6888ee506be466c30e8789018a24047718ee704aa459a085c13d001a264c47891171dbe36dc06c8d5902161e244ab410b808637cc66d805d001a46740208ecd026223c409e91171dbe02ec4c98057006e1e5448091090f46491c7738e9105fe24ac2ea915880bb00344c98db702163b4c09e8d1100b9042e769813d00a2003466d810b0c0606bc88b816302ca3b7c7728ed1021a043c95182e5024615ac1f2827708b221b423041238a8a126a087cee5001a15d47ef83910a8a18ec0ef9053050e1c9462d8340821b3dc4417857482173b4c02ec1971ca5010e02e8ecd19b603c402191470a3205b4193835f1ab23b8c7728eb10c3a04e4025810a818b02f401a80c4821700d409e800d11e2445c05d80d31dbe36dc062c8252335010e0b0804280bb058472980f1233e066c769400d82ce389c00680c51dc604cc6f980f102723b3402e919f0085031602e8043001a059c7138a0b018a44943868df302623b32062c00d02ce389c66d852709fa07bc0228cb11be604c41428ecc80bb003409381671c4e017473781611be634440988ecd06aa45ac086405d82560036062800d1dc6169c76f81671c4e017427f8edb091a110c0268ee50b26042c729816121d237cc01b916b09a204346fb835f0c3a048c8f7410b82ce389c0068ee300ba13fc76d84ef0b4e3b7c7728593033236dc00584ae80bb059c71386031ca6451c012819922f236da006c1671c4e00346f99125001a37cc062850d035213bc2c9805d0a3a112c0c6405d82c206a47728e530a82164c41187af0ace05b46ac848103190036062805d1dca137c28681671c4e01442c985a90f563b9c229810f09de232c2de8e531052208c07c8df70f5a1e4c7db83571da60cec7588213021600340f6910b0506036c6db410f9dce114c77281671c4e164c3018e53119613c476d845721a6451a02ecee509be3b3402e90ad1ca60314087830902ca3b42091c47f036501760628ecd0586356477284df0b261e6c3fb85231dce1e5c3d381671c4e04f406c805d024611944278227041608b47588e9100960c2c40091532146171476c82512375048e02e81671c4e04f476682c31ab23b9426f85930f361fdc2918ee70f2e00dc66d8edf089e16f427791470246430c02b90010c3a20441af839b03e1017676682c31ab2059c7138ee509be164c3cd87f70a463b9c3cb87a700ba16f427786031ca605cc76f90c309a105ce06c81671c4e04f4232884f044e08b47588e9102e606646db42c39dca137c2c9879b0fee148c3f887970f4e1e2c161835100ba02f42de8db709de10d42788eda86a33b9c2328ee50142059c7138593000a39bc09e80e1109e0d44113822d1ca63ac42a08e9112a2315c2b4830b1002120412f83d286a3119409e80e1109e089c1168eb11d220c2c851816507950b0e3cd87f70f2e1e2c2868ee502ce389c2c98edf0b66113c23f813d0b7a227c277898882cf03140b381d9a2d6067c6db41b382c635620d4cee51dc613740c6ced919b600147378161031a389c078851919620cfc0b784c90b52010c22e884f233e10840ec8722831b0014737816102cf065472940c59cde001600281891c4d00160028ee3030616740c78e531da603e48cf8ecd031a14640b3833b06be356430e80c505860bfc658418d9be63b8c2ce81a71dca16b426f8b2c80c3146419f8cb0800b063c76983510282336c0c681831b6e394c07c8d112122432c1af8327218635640628df30c3a3b346ac80371db601340958cd919aa06cc0d488df0f3e001422384411d223b9c0308ed886a3063c7698df70306394a095ccdb026e04d4095812f1dc63b347138df3060f1464078912506a2134c27e81ee836716647724173a17609440d9817321ce37ca0b9d0bb02e609447688307214512be8618d5882a70bf40a98fa68707161c53943798b062c0a055c5270b52149c29887370b8205242ec86cf06f212bc25883830f0e02ac22445c18a4e16b22dfc3b302ca44da29dc66f0a761d4a298c5310c46189429389410b5914c629385308b7b137c28e45b599ca152a2d2c467010608cc7b24581852a2dba2a9c8b50245151e29380008a87215419e453180a22332296cb030b162bfa08ac17902ee40e428c811481cb1c1c07244a385e2128a145c28b1da5145e2c08c1285470a8c1c540598a2e0164532860914cd145e531867f14c1) (ReplayFast.packedGroup 6 0x160428c802d01f601146fd803705220014067811f1e22100c3f781a3050e3bac0738062834700dc67e82710e5617cc77580638262018a08fc45f23ea1f0429e4047925a35a408f817b023e37ec07b811b09fe3c5427e813d19fa45ac6e2849503463c2c8cf835f06b60a447758ebb000a1874098828d008e10fc2238f270e4e14f208fccfd00b903de09e811f0c063964012917903323712073ceeb0422086c10f821701ee3aec7688f271d32039c78840f79dd6085c07b8e9883273a641b18cb08273166479240f79dd633f4108821b043e3aec76882671e4d03ce0ca8e5881cf06d41cd8cfd01e6039c77591b91e16040414a8e59032638c2079c39b045233f407880f301ee1e0c150829f0339039e1188f2102720da422580e7004a00b40da8413045237ec1ea928f22a2078413685c51ad207942408f2483cb43bc20e41c1826600dc2278430837f0f4c25e4069845201a2083c91d0389041627180a18a822caa04bc22300d1022e715819f1b7d022611e82c4803f0b4c19f83fa803b199404b9070802b1d5477d4003819a1234001401385f6201443283588023156c2154007966e004426984c3162611b42ac8fb90026091c1e4801d002a37d40a78fa705ea026c008801309a62c4c2ac84c3003a11b47dc8247079200546fa814f1f4e0bd40038fb916f9005620b8833002a202c90183a30cf2308200ec01100263ee458985590986134c00e82f51f4e053c6fa801517cd00760088fb917ce026c003c01100262c4c26984c30ab200546fa814f1f4e1bcc20b8007003a139428684eb079217f42e292610d2627f418684251e1900761e482471f72156420b866b08da130c2fe86f30b6e1cfc40e8819102e240c40592030ece222484190950c8a19e46fa81bd0142053c13b8fa710b6440417182f50d923ecc2fb801d0bfe1c4c564401da0e2307a009c01315c1005620b86f30b8a20cc41887731206205c446908309d60c3429d40138022001c26986f30a7e00542e38013110600745ce8fb9177a49b41dc8752803b004c4418819100e001c00a85c909a607042e3803905ce004412886f30b8a11b400e8b370986156484a867509a2139424180c9061a114c00f87791286315c051808b2381007e7dc89cc802b004c00884d3108600548418b36803b15741dc853a802b2e7400a8fb91779005617383b90e99004e589876724fa2cda008cb13166e130c269846d0cd6105c2ac801113e6070c54e8015109614344068507090500460088a1b0ada280a008c66b038600745af40079626160c39f84d300262cdc26183a70ab2269c379846d09b60324252844f1542210c3b38df51096207c33a84d1082e07940838089109a1f3440a849d0402198400f810518ae1e243c687850fe61fac93e81bf000e00442dd84ad085e469c92781e9048106fe0df86c3060a079a0dfc6f30b6e1b2438c83c112be0c440df876c820b2cdc1d38aa110861d9c6fa884b103e19d4082814f0142094c1da817a84a72cdc2ac84c309a62a84425881f134e004c00f88430e7e19d412986f30b6e106c38c86c884a7070c36181e786020ef200fc73f09860e9c2ac89a70de611b426d80c9094a113c55088430ece37d4425881f0cea134420b81070112127410085b70a4220a441088230fee1ffc4a180a30336065400f81e70d920ba4129842f080a26143b542539542210c330825283cf2a84290882910861984361841b03ce1c54129c683234e094c8fe41e786d6257c86a401f8ffe1f3c3308257003e0c0c18491a70e2a10bc1a2840500961dac0f3806283cb105c33081e5245a242c62b801f0f1213cc1bb42398792462a009cb371626130c26986f30b6e1cfc23684170ab219ac1d38aa1134e136c421884b089e166c3b3881f1bea19d42688089020e08e44dc8013104e160c0e2423989a6156426186f3134e11b426d84990a1a16a2009c0c9006a200c3c584ab014612442468859080a08e400944d38b0e2a4a268c4c30ab2105c33a813309c9133e0fa81ba856347640fc8d4d056112d635182d9000a1bec4f144b18dce1ba43728a94895f156c50a41cb83ea072a247c2451de511861a9872288af16245a64455808a0cf2220c52d162503d607a8112887b401c1438e6c8813090c20440a7814e115200dc01b0b4910a600d8428886b006c28f440b8036165a10cc01b04310b3e00d82ce856f006c15b43d580362b5a102c01b04090f4e00d89408797006c55b4231803608c201ec01b00790e4600d899486db006c3dc435780361b8216ac01b05a90d4600d88848683006c47f4327803621da185c01b10dd0be600d84ce8587006c42e4285803620d2140c01b21b5089e00d82808427006c40741fb80361f9a0f7c01b0d9507b600d855083bf006c3f0418180361f6a041c01b0fa101b600d87b280d3006c3d8406780361e72018c01b0061019600d808280ab12cc77e4051a2822e52027c68700c9006e0338933009e07b40f7801b00aa014428485a70301019e0ef858b1251006e0f7801b12b201a44918565125d006e0f6801b00ce01b42d681650a8a12da0f8c7c30e52156c34f4069809e01441c681df03da0154028911d0a1225da00dc06703e201a400d41df92c2330c0f6806700da12da034c06900da077a0f8c06700da2fc425b41ef83da019c03684b483db24a402a804f05f1)) (q (ReplayFast.packedGroup 6 0x4cc025805d0b9a018e293832c80bb04cc123888104ee018c0db83b102b6173402e85a880eb1624582406380ba012c03180750266056c2d585a110bd01d613b82472202472c1d887dd045a4982031c06323960584305406384ee06f4061888100c629d453e8a83090e29c2031c88104ee091c22c923b009615847da805d026606f4061832716fe018c03a85fd24c217dc1d881610bc204d4353837102b101d65bf917315ce2da2031cb7d0b122d4202ec04b00ba1cdc13b8881048e012c02e806300ea04cc0db83b1018f056c196407581c2091c39b88a9036e05241d580650632438a031c247247616b4259405d848e48ec2598277048e48ec2d68465045a06fa02dc52d06f22eaa025c06304ee06f4123923b01861164440805d00963ed402d86271e0e01d41d892051cca0bd43e1810d0d3e15048b9407582b61332025c2d304ee07448e5804b026604440b08157030209bc27c405d848e48ec22c888104ee1d242fe807500b617d47da81b5008a472c1698101081e017203ac247247622041fa404b80c6091c91d8459110209dc128860b1f6a016c313890700960cec1fa80051e0e35e47078139018e04c475987d706e9012e123923b110209dc22c80630c163ed402d8627026606f40618251027a051454080751502241c0028f071af23b14707809b0f86043420880c7009604c475986850dc60a940e08348828b04e4783413d84ee220422c82472476018c3058fb500b60fd209cc0030612383a031c247110209dc0db83b111521d24031814907260b0413b81d10266056c0ab81810659018e031817c8243000409b40e98c4e0fd45bf8e0b04063c8c71f8f03061203a409041379642161c5a6413585a21852099c4590ec104be197833705da463a049c093032d04863f683be81fb03f489d411f8156330c1c241079fe60cb207ec4df0f5103ee77f841f08ba16a207cc0f90b12163c50640f9942e160c50840f787264014115827880ff0b6403f40f387ae15ac00140f1853a0b62014c02922f1039e175823d0d1e07ac3bb88410faa215c0c8863281a72c0c2ac8be881a31b4439840cd8e821fe204fc09f167d032e806816681871d2432e40a1848a072a04ac4b10de9018e0a2859e80c30b4c191405d82ae00c2026ce0d06123c12023c231042616a2005c1471f11000e00580031c624a040ca916b1cb100de001802d006e0afc02380d102f9011e0018e311cee0afc0bf8f5f1cb100de001917d250100b60058161000603cc718400b800638c40c48e768007000c00585ad008e2cb40058e77027200b479080038006002c73b818322be3962016c00b0a1a16b428680030e4a00b40308dfa805b048483c8cb08007002c73b8cfd00ba00dc790859d00063c54280802d009a0f449478cb116b603c402280950e6501360058e77006e3c842ce805d165900b600191871e29000e0058e77006e3c8409b859d00ba13bc0168445038a20843ff8403085a3c4420080031e3a117420f400389de00b401b8f21088a002c73b813700ba16740e288210ffe10bc216840108063c444138803019a000c255860724363c9a01bc00b1cee013409c8036809b002c73b8cfd026a04bc77583071bf500de02e84ff1e2a13f401b8b2d07a22d6c026800b1cee33f4948818f03063c2c72c82550a0637dc8748f27000a3bac19d8447019635aa01bccfd006e00e40c98dfa80bb017400585ae80bb002c2d6800b19fa017405080f921d24a4460d80db17d646847ab402d805a002c2d68062805b00b406980c309fe3c5424a8dc5218646cc0bd40d38186018c0058f1d0b62123427f8f148187018c00585ad005a002c4a640a1801605da031c063001639dc09c800b1cee0e1c9488183108a3964433853280c7002c73b80631e42167494881830b2239647428ec116bd018e27f8f15091a125478e83291b89018626f8f24808f002c09c8e76805b002c73b813919fa44940168f1d008e371424a8f150a020182023c00b218646cc0bc402da24a13bc0058e77093203342468f1509fe3c842d88137089e041a005c00b1e4203dc0238f1d0b3600b40b08063091a124c78a8dc50a02034c84e8c0d0a9e146443385a910bd018e01681611cb2002c79080471e3a113c2cd816d1e4a35a423f80c912924602016c00b008e16a40058f211bf604cc0238f1d089e166c07b84ef038a208c4a1802d1cb2058c8b58d691b8a466c792402d829e37ec72c8f21005a3c92023c0f700163c8479280471cb205846fd816309be35a458084811e22117489a404781ee053c6568f250a82002c790802d1bf62cac792800b1e4233f426e8f1108ba4094030402d829e32b426f80a080173c9400586031cb2150409e9147224a00b407d80fd1bf6152c67e8b2b09c63c4422f91f50f8214e2005c0470b4e3c742c9813d09de149427f8f15088612340318067000a033c00580d905021e1c1198ebb1e4e1a9c2f284ab196e10ba031c0470b26169c78e84ef09fe3c5400580631e16058c0cd8e5880c73bac27f8f15008e14942778f250b4e3c742c9813d19fa01746fd81310016058c14080631cb1002e792800b1ad1018e105807919fa01746fd8037091a245c0058f111ad2018c06780c31da20aac6e24063888601343b787ff23123bfa023d11d01ee13fc78a8f1d091a110c023804d09fa13bc09e8cfd16de) (ReplayFast.packedGroup 6 0x219c00a919d1f7240548298b191f7244fc85c8aff1452278458a918719620aec2af8df0802b008c35180070966126c73f40138ae20bfc1c7802300e21c5c00a8fb90d46001c595801323522cec7bf836f0fa6219c3808188802b3ee400382f9002a00ac3e991ed22ce414c3e240158d46001c85c8cad02fa1d942598df7094a00520c4c007087a39c480f8ec882fb44fc85c8cad0eca461c6588b011bee3652038cfdf004605f40c4855f16122c0c0388afe83132c545948071165d05f6011838f00021c5c28a4023804603be2bd8b208047330c1c740138046004c071c0070b99004e5a48251169e03bc56980130d3e2aa438580e3038619b4003861923522caa009c25116922d3c4348867169a038c0098a2e81df001c0118251168e2d2412780ef02fa1a7c43380e30d221d3c674874a81c72d245a785fd215e18045a68b4b07be14dc453873901c6332a0becb49076e0b9c1fc841b057217f485783df169903be33685b7169e1ba449b83b704760b9c3a0839507c62d4c0c4870502fa27b4348841b0d2a210c426890304360dcc36487b710fa03bc1308cf90e3a146c3bf417d8bfa18040be40239f72279a003c0071f72066c0c98867201a060c01185871641064e011819303362dcc0d1864525060a5a0d1c761000d06461c58b010e5206420cdccc3000d02761c586a30c4e1ca45fe8f068047001c0c986a31fbe18ec7dc8ec105b2008c00283b512421e6404e84be832723cc00340fd9caa1504782405d81fa44ec2aa8f38800f01747ef863b000e162402e4007800e2da209ecfc9027a1f9208dc685075e1aa202ec05d020749545a9405d9fbe18ec7dc805d0cee4a7c7ac91d1258619440a280472366040c2d6803122be00fa018c4710cb61b440458529058607dc8e2928d0236133c01840478b5e16a415486690296011a0c8cd611e0a120477b405d80ba040e7ac816510e1017602e8f5881b708246af8ef480bb16bc4d185ad05f2223c7ef8fb90c761d0c08186f710d6149c19e86490c96152436e8191037616bc2d6803f00ba07cc06d41038b5e09bc5f5808b0cb6194460d82b10205064635d912d0c51062638283b705ce3d9c517418385b21d2c0024181995a026e04d823482fb437c5a54175a12244940ba417b8466463a07fc23309c20c6a062c2e5011502767ef86a3013a3b04131409d8c1240347dc8873127d026e36e82f701fe0d4200bc6a120d6005a045c08b24962fac9508cad183605ec85c85a707f60e5a045c08b08de02ac0be408b8116026c2d590e91959026e0628cac8117022c951924b07f5022e045809b24961df204dc7650135022e2d78beb195a474404e81610302022c85c852507a5022e656816122d62fac324924b05f20594226808b0eb6048a0c0d04f071608ac0b2820482fb32b406290e909d234420bdc0c521d216b2065c09f0009007600e80a716a20b9406540a78b0e2c9200ec01d0dda11f200ec01d10ce029c49d85cb0d120f8411e874102f605445a78a7916560a245bf8b05222a48b44458b49036205cc4f384fb0e9608dc245847282f71314433893b02f62d3c2c38b2282f70f8442385cb02f6279c53c828909922c1490e922d169105ee2e587410ab6130c31e8671222a057e431888902be19ca053c66310ce1d946568beb05ca048c1ec814f08d21a2c0538fe711061b1c17380cd143d00764338adf15b62b745128689159e00740bd8ad305ca048c565856507d60a3a0bdc6e310ce2894344855b1fb21814339401d95be05ec56c8605159a0074565417b90ce289415d89dd05722b7c2f1869d159a02bc3398ad3195a2fac1728e850c92196c56581230aca00746e085fd02d617dc3e4827a80a3198c0284177878a05840bb417985b20dc43a58583013d05de177834282cf194c32287fd04f905261e782d6828f0fb40e4408f811e28f20a2d12d1a9a1aca09ec1b1120616dc11d83b71ec227b44c082650d4a11dc25c41398c9e0aca09ac1ed1f4d04c60408079116601941c88812823304645a14121845e19ea080c37b06fa0192074c4190796411a069c3570d71034617c8027049247a40fc865117d60d9c2a440c394da02bc5f340a98b0e16245934063a1860ab2025c24702620ec4368804b23960bf417a92050186036482480a90472018c4cc81491f0e175c39791b1223a149c3b08517012323640ca8bc680c702a48d88131048e0ec417e82f52092472c90280630ec2161471481951ca9018e05491b10262091c1d8804b240a036436887610122018c39040a9848e04c41d882f52396012c07480d101a64474054804b0262091c1d882fd02021ae490282f50d5a048419640d38096036409891cb048e0ec490282f502da3ee407482fd01521ab409a81af209216a4861833503e2034c5958d950e0611741e940d38272160c06941398ab633ca09ac14b035602442ba87251e0a15c434f40a98262472c12383b105ea02a4074c149098102a612381310762012c05480d18122040406840a980960364123813107620bd4061874922020bf40548031081a09a43848fad0da2472c0b6840704e63ee48249205072a094409a918d037246742d4807d086603a209acaf70bda4792098c1630095044621c8b2a821b0b842c3869e8187030c0254101845a089a061c1632141012e924804a80bb16bc22d803e8097)))) (q (q (ReplayFast.packedGroup 6 0xff209fc13f044a46520a9c22b0649053632d92c082870594001413b8c2608fa09bc663078e0e8a098c5ef153604ea06ec65b005600bc7d785d301b904b6328865b0a1614142928c1503fa1352093ce41032a398a011c0130a26008a092c15b207504864ff858d141d03e60bb903a81eb330c00340c982ae10a2060cfd1009502961c18a7880d301a43b2409796ce391203fc6a3004501362c38aec807b058c0b28458802f005c22c401590ce0fc417a908f000e422c844816502ae056c16c80b9002a060c002824d0aae3a0c8468f2a800f1d142c9882d000e029403f8001012e0fc417a908b21121da43b1908f007a0ed40b5816910f2059434082210b6626ac24c80c1030e01342a140c185b203040118057030e01440ba82990bfa183c308812711be3a0204bc0a5012e04ac41682d9017f060c0028587138d025e052807f0002001c416812b02a6049404b882d079202fc052807f000216a205fd01b0095025e09e88b1071901fe00380a5105a04ac83a87610eca007404b869d0a1a149c03f84b50306008c2ad85870d1a2c7a052c12b026d01a62938096809b05d414c86f92131001e416800707e20bd402640078eca20b40348097014a16cc6f6801502a6049400340a580d220b484e8097213e001e0cd800709da06e204bc01d0b5901a641680690ec2007400a807f82a60f245b780bf007d01a6000819280c305dc1d6404da11e005201ec14d1d0a0eca01dc621039e176a016c1810115007e71d873d1c6d002e00581ad1eed002e0b6927b001601b4297814302de007c36786d50dba03d410c81310c51007e93d816f00160584036852f0286152c01686d10dae00f419c80f50c420bcc030833f003e0b4c30d8c9300fe03e2016d27b001605842a5816f0a5e169c016811f00d21d1400087651d821d843e0804d08b210940bc803a80d3152c196402da4f6002c0b0854b02de01b429785a702860484016806903ce145a034c0011d821c6c84e80a503c100b693d85a7001614bc0b7823100d2025c1429125005a35dc7208f4d1ea63aa47618f05019204b4228825f041904861ab80d31986057415b8121059e0ec40e483fd07ca3c220f3c9831a52083a005c16d02c2002c02981e58002330c1c4400b801649ec2d388e90881078e44e81ba83c32f442c18bc8829b092c815406588ce053403241dd8e6610d4397411985f2440c0e890dd066e0f6c2a6409f8b1e027a003c0070231030e00380c282ab001c0aa41cb800e31fa091c007024500ee003803a8393001c2b541c7800e127a035c00700d50716003831e8387001c16e41c1800e2dfa0dfc007107506f600389ce8377001c58841b9800e28ea0dbc007179506d60038a908363001c57a41a3800e2f7a0cdc007164906660038b7c8327001c5ba4191800e2ee20c7c007140106260038b3482fb001c5e1410d800e135a07ec2f705f103c678b8f1f08fe359205fd0c3017e116205ec00716b9029e0038b508147001c5bc40a185ee028200ec0a7003a3fd483a81ab0145029e76083f7003a42747fa876119864a8c2d48347014e0d5407890e101fa05840b18333017903f6003818881e300742d480e1198612da05ec45901c5029e2d480e1198605bc0b284b7000e16a422e805d16022cac0be855d014d02769518136809b1944322874501e2037c00b401d803a4a8c6618136803b007400392a3014e2d4200ec007017a149c29285a70ec2194c3228ec11986013400e83f6809b0ed433192a31fea1d14845809d029e43a40b08163075210ec1a1819111d20e2c582855b0c7a01347a6885110c62a044b981c7150d02761da83b10da21b7417783cd0546479404e80fd160a1a7c2b28f0481fb043407e40bd9d82427400180bd074a001c951818996fe05f673181991bbd02f666192a3026e3b041fb8007010a330c1f8801c814711242d44087810e02f416580a2828f156c346413d9bda42742d9412b82b6014a085c0070a5503ce00384f716f9038e00380f28197001c5a1409b8d360b3c1894093800e158a03fc07f0126354412c8d488127097c12e8e8a80ff3a5c767825b1ac50056003807e80270b640654007812623cc0498cc3000e1c940498013093612cc31d8a8114e229d453f855f000e46a40099275002a29f2049c013000e18ec53d8a730af2024a047c147011d024e0098a8480470b640854013802623cc009800701263f7c04d80e30a7e2fc4095802316b22c1c09e8b54825715f4049409b800e024c7dc857d13d1024e003838f16bd008e00388a48027001c0098b5b004615f45bd4023800e024c82980131666008c7dc89ef16b6026c3b18571169e223c17c91d115ba04ac1db85b502ca05847bf8421251d026e0038093004646747dc82ff01361bf494f862f03b9026e003809320a6008c8ce8fb9002627bc5ad82ff16ca078c31681c319860fd475385951d49024e009800716b6024c587855f1665024e0098b331fbe004c5878093111e2b748e88fb913de2d942118a9d082e210c73d8f75031e449a049c00700262d6c2b88b4e80271c5c00380130e4901c62c0809b22e9008e00391e6802b001c7bf87d31e8d004e00981a700e2008c351838f0e2e0bfc0038743002a12cc7dc8beb0b42192432887d322ce024a00ac57109b1004e1c7807100461a8c38b82ff000e004c2b8857b05c2) (q (ReplayFast.packedGroup 6 0x11840c24049832615946e884170b1a2f7201cc58d171100de01481931c0600a401a8c0b1d82294c5e480af05f2009c05c8dde806b00a42c18b3e8023054400883b905ce18e431b83a10fd247aa014c09d03262ddc01a8a7f00522d349258cad15b6421c46a8b0c805302740144035813a2ddc5ac80c508ad00a62c48b7680430fcc7f8401f8792030200bd0c3002e035422c401d9caa39d40bf8e288037049400f400d803a1d92004c00d035a00a400d800902960084142822f0a4a14bc0059005025e07440424021806e00340148003006a006c00485a7029600841958039009214bc63840398d72048c0e583e5040e162405384a915e1008601b800d035a00d4014801b0012169c0a5802107ca012c1e98787046625fc8e6820700720be428b404b8102149423383150232081c28b4021801a169c004814b035a03a401b802900360b3486c803900160124040852f08be04640978021027e145c10381a1178d008601082ac809306b41e9878700c622a201cc009029600340d680e921b2169c2938525018a040401c403780920024014800d006a006c1fe803704860fec1aa83530006169c0a581e30396048c37785270a4a10ec07b88e90c8a4a92024c0090052003401a801b006e0fec0d6814b06f6040408c8525065900de006803500360fec1a981ad00120a14292852f18e2473404240358052006c004800d0096037c14285250a5e31c406391ca805300342d380290a5e019c293872b003600241e9817102ca08ac07589d10a9a3dac474805a805300240a58029079e4012014c009029600dc00483cf044a01e400d8035001a169c35c800900ae0f240b880290c96196412181ff07ca0ff41038f291e5635bc145847f148500a6004800d003600d4112838b079205c405082f902de169c0b2805700f2020402486b9076a07ec32f867d005244f41f283fd1e5a0a2c02c402980c20f6401485a7084223a435c807b012a2eec0c889cb17650186157909c80af01e404080570011012601a80090092020403c82250bee015e322865302e207ea024c009029600de1e78392806b002400685a708ce08c43968233065605ec11380650642059c4cd86310cfa09ec32c9220803700342d38ff5006a006c118872d01fd00d60048035045e08ac8d88760806b00343b2801d001600240d683d300da31c409781d105f2079200dc009001a00d406f8285045e006a01ac00d0b4e00d435c8007006e0e049504037801a02043b2801d029614e201ac00d001206b41e9801b879e01b46384009801a00241158049001208ac006814b0726413c19083d30a4a006c01a91a10f7e0c5401b8004806b0034004822b02960e4c19081530036000c1e9845f0a4a169c085803502c6018402b8d2908aa049a030cde718ca065422a8de280af138c6838e5f08aa0654387403588be23a4581858f01e5006e006800904560f4c22f814b035a0e4c19081530036413c2d388671fea1efc27087610c8a419c01380ad02d1002600685a70012149401a8067035a0f4c08082330d7201843b280e324960bd42df824b00ad018600e80e324960fbc02bc18d0b12060a01ac00d0a4a019c29385a70296022c904817b071600d401c801d01f20fea01cc76500c2324c1038f2b01da05542ad81088013015c004814b0071002602b800900e600340a5852f035a1e1c2d3872d00ce1ae400380b1010901ee5c082df1306041446c4073a5420fea02bc057001600241a7814b00f60fbc039807d072501ce039800c80f7002c004834f00f6021c1fe407b801a41d443380e300e70cdc23a81ad0265002600480730f7e1d94068832c80e700343b280090b4e01cc119837b0d72001407182f50b7e092c01b40738eca002402b800b02960e4c097807300f605c40998087a3b2021617c832c80e70f4c0064057801a0e04024c52f07a50026006814b0012037c117806d23ed002602b8283001a002c2d3814b00e63a746ff80090073294429c4009800a085401c8f29019e340c395872d0012081c7968e3308a2012409482c880e71d940838c9280af1efc00687650b4e001401b86b9023e05ea01bc09f031900d635c80d302f5003688c800d146900860eb897900c609f4833802722f100360a4814b203a1ae406c917b035e46748be80bb010a0114002805700420a0c654813913aa003401b815d192616047948f2d1ade38cc228821d006a09741038aaf022e0b1a010c14b203a00140428045035e45ec0a486b901b200843b28073079e0c5c11a80e080e7052c80e917d22f600dc043807302da023a043c0051e5a35bc6e5821d04ba021a010c0050042081c5c7803722ce09741bf81ef19260f743b4845913b502160a581af22f6407406c82870eb21cac042816d01c6055c22c876882db0d0489b4157806e072c2be81c68293052c39691bc824b0b6c240847b1a7d036606c8125006e02147bb8f86824b049493d815d190504ce080837b02920f3c231845f062a05a2092c14b241206ba06cc14b01b206ba070c74b031a15bc12640d981b2037c070815702ba4824396812525420c2c7cb86b9076a04cc002816b849a15c43a54169800a23a449c412587f604942e6415d86fe414a0abc15724f6037c002415785720ed413f927b01b2320c3ac872b069e0d4c0ab908b146a08d42e64157876a072422c913d0ec2) (ReplayFast.packedGroup 6 0x7c086864902ca058c06e8025026217740e783d3002e0e4c2928067251e008c58040098026000c006800505f2009c8bc802b0356451c00485a9002e00a41fe8020801347440098003000a0be4013911d0012002c023854d02ca0182009c003001a001417c802722f247440d583271fe6056c185854b0a9a1b3c3288649008e03ec00b8029229a0ffc02a81f50161000e006800324960e12001c0050036003417c802722f247440d68747003a12ec004802d07f60ff48ec81f9000603148ef81cd03aa010c00591111572004c1ea8165012100b6002800905f2009c8bc802b004241248a380fd06c214940fa83d2803b001417c802722f200ac0d685a9005a00848a3801d227d00b6002800d05f2009c8bc83fb07fa47640fc800323be0734016804102c201da001c12301c6000c135816500ed00b617c8005001a0fec1fe81f923b216a4013917923be07340ea804124fe053402e854d0216050a006c00505f20054095800d00a600040358ff90b5205840b1800302460bc431a848f03aa042c93f805c8037001400d801500d2000455a81dd0b51006e00282f9005606b400d9147007a149c18e801d0b51008e315803501e1006e17c801b24920014011812305e2009c8bc91d1005a01c41ea84a3066205840ea8535033900b600d9249000a008c09182f9004e45e42d3907907f60082011c0030037001417c802722f200ac0b28171195a152c2a691470d9e1924024807100462314220801b033e065469788f71b19008e0d6803b07a601b430f926680430ad46e5819f1c65007e0168beb05f2131c045846f00b5001601f802d23a22fac17c85af0b5a149c294810d000a00c40e7801e800b00fc2d6852917d60be4045802d0a4e031408684c7025a03742d78463183612642348cad029e00ac07e924b25461d1c2538023218a23e40108397032e00141ec835f00ca0ed40a681bf00fe00e456c81c5073e0aec31f8a68807318140288de10072030a01fc2f9004e00fc05a80d70b5d00fe039803e80ef05342a6407385f200ac8ba85ac80e300242d4406b80a605942d6404f801e00bc02785870b0606da027c0a7005f003c026802f009e01ac038800110ce04f459c8b2b0a2237740578a2e80d7001c1b7404f963200be02686e30cc6001c0de85870eca0f640a88feb162a054433184af0ab619c4261863d02bd003e0268745009e054403987651d821d8400685ad07b21a74007850d008601ac01786631fd6161c5458147151900be2c3817d034606d4261802e80e7013c2b88724809f029c58c804d009e01c62bd8724809f13bc3a285931d821d84006869d0b5a003c02180711442295c46888cf0772013a038c663255229e2007c03f1d0a003a026c00701463b040268b4f0b0e2f0452486ed08f22e2a026c04d15e5019e6ca80db1601012e1dc804a80c30f54030404382820114021833c80cb0d7c03888ad0219018e2c480a680870114021858080a31a0c302805080c3048c001405f800e005202dc12d0219016633181d910c61dc42b68a191655015e35084088073046c33186670b22063a003c6a3000d00a601c802880ab05140144047808e00a2018c031005100f6055802880671a8c1f54025881600a2011c6a31fdd008635180b2803f0db4014401d8d463eb200bc2c300510056661802880271a8c3134007800e20b400a8013145e15c45184015905a056c00a813505b100560098007002e28c400a815b0aee2f3c5164017802a056c0104015905a004c00381c3002a004c00380291d06408446e8f4c802b004c00381c3002e0f2400a81a7022a28bc0dc8a27029e27e451540178026001c0e1802902d628c400b905b1db9005e00384b28027001c00992b1002615ec2bb8b168027004c3b287610c8a0fc41ec8029002e0af4019802503d6008c3bb81b3238e17f421383cd003e02bc58e87df0352076c00e401f80520a4c00f87ba806715ec552402585761d943b0864507e2008c3bb91c70bfa0094057818b0fbe2c72012c0330e6215ec37c8b1c8047214400fc7710af6066c50c8b14802f004c3b287610ca619147fa83f107b20a0c0148b1b16ae2aac05781eb003e1ef412683c9002e017c259806f1b49007e2fe914f0bb61f7c0ea80c91f35007614182d9017e00a2009c0130046001c00e8283005200043b09075004a007c00785530b4100962998e85007e3f4401e40138026001c00e907507161dec02b84f50a66043a011c013000e00a400e8001050601fc14d80050576093425f801500460e2c78089da8027001c00e8283004a00a4009829b000a09342b989c6804b0bbc003801d050640a41e191cb0a660264060803e803b03d400e815b179d007600a8283003a011416982ef078a132c04183ab0132077c24b8177007d00761418015071601543bd8057163602bc6de80b701723a1403b8025023a007202bc283213a36f40578b1a80ab00541c580290ae22c6434f84a100a900d610f80348097048c05240498b4e077201cc081013500de1f380e6806b114c1ae402f8e820392014cb3101de00bc5bb858f00522cfa017cb59006a001c01785e915e100be01b802f1d821634523402f805e053c0298035169900be01a8b4d050600dc5ac876507b200a40c982f9156a00bc0138ff5017203ec01c839d158204840e98049015e2a3c8e683cf03a2))) (q (q (ReplayFast.packedGroup 4 0xd32007ce45034a1d443458b2f0832042a006c21d093a11ac00286631016121468c846b0d0e198c39d84b9086e0234044400b8006024c8c98364800b00140cc800b017a000c031400b800a15f40cc40058eba001c0cc800d017a00348c9800d000a002c0008f490196143c0c4400d8016000c0658583014d002e005800300d2066c00785870361002e05e857b033500260dd800b159600344ef8b0100221bb40048b07012615c47778b0515460b942bb8b0280132c040058acb001a277c11d83bb00122c4c0018765054e2c12006c00d0023002c5658a711602004458280030ebe2c1a006c0091626002c0228013002e1b7400d801d00122c4c006800b005e2b2a00dc045001a002c00980170dba006c55183cf00122c4c83b81d105f22c142b88b070a8e41e200dc0091626002c19d841500362c1400ec30f160615dc0018b06802f00340048b1300162b2c1448aa3002e1a8434e8a271616056401b401b80122c4c2c18b0300d215c4583401780121d84589401380122c4c3a28acb083205cc2fe8289082a2a8c2448b0b006e015c513400d80120054589400b8012017c58940098012000c03a40098eba0e3c583400580de0052001c747000a0be40d681ab23a2009c015801b0006004c00484ef0116031426382d517d632b419d81230226) (ReplayFast.packedGroup 3 0xbc00981c100121bb400c8b190e3e2d2c235813b1692105c2e881370bfa43d42544019800a003c00580070022000400b802f0012198c23681510032012c83c92a0802f003c003800b15a6161c56640138022002c004800500262ce45ed8b2880271a0c2dc800f0eca0f6400480050cc61c4400b80130afe2c5200bc00b0b1a2c62009c6ed08da05447e58019073220da008c00f001607040038009000a01a43b0804d009e1a740198274801f02a40058102801b11ac34380050cc61cec5968b37000e2b3c006809706961af4375868b10c221640668b2f047628ac02b89e2801b2b3c00286630bfa003c445882b001a)) (q (ReplayFast.packedGroup 2 0x1e0008b26800b4adc000c01500160034595800500022d1c50c888b1056202c4418009094a003c0038ad30382198c39d91931632345434380591ee60d2c95584e7011a0fa2006c00d001200145ed8016801b00048c9800b0382003c3a2875d0012003458a40018022002c088800f000a002c0088001002e) (ReplayFast.packedGroup 1 0xa002400380030b0e0002004c005000648fa000c00116a50016000838f0009))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24783 : (runProg 6 (evenMask 217) (s24783,get4 s24783 0) p24783).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3931 := (m.poolC true [38] [1, 2] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h47 h64 h78 h79 h96 h102 h103 h106 h110 h123 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s24783 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3645,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z964,(R Z5146 u103 103),Z964,Z964⟩,⟨Z1659,(R Z5784 u106 106),Z1659,Z1659⟩,⟨Z2668,Z7146,Z2668,Z2668⟩⟩,⟨⟨(R u68 Z173 68),Z3868,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1128,(R (R Z5349 u32 32) u96 96),Z1128,Z1128⟩,⟨Z1942,Z6298,Z1942,Z1942⟩,⟨Z2806,(R (R Z7482 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z431 65),(R Z4330 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1291,(R (R (R (R Z5588 u32 32) u96 96) u102 102) u106 106),Z1291,Z1291⟩,⟨Z2230,Z6594,Z2230,Z2230⟩,⟨(R u121 Z2981 121),(R (R Z7726 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4546 u103 103),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1429,(R (R Z5654 u102 102) u103 103),Z1429,Z1429⟩,⟨(R u47 Z2413 47),Z6902,(R u47 Z2413 47),(R u47 Z2413 47)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3725,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z999 68),Z5200,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1762 u106 106),Z5871,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2707,(R (R Z7226 u64 64) u128 128),Z2707,Z2707⟩⟩,⟨⟨Z228,(R Z3931 u103 103),Z228,Z228⟩,⟨Z1161,(R (R Z5418 u32 32) u96 96),Z1161,Z1161⟩,⟨Z2038,Z6394,Z2038,Z2038⟩,⟨(R u117 Z2847 117),(R (R Z7545 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z543,(R (R (R Z4422 u32 32) u96 96) u102 102),Z543,Z543⟩,⟨Z1325,(R (R (R Z5604 u32 32) u96 96) u103 103),Z1325,Z1325⟩,⟨Z2267,(R (R Z6686 u64 64) u128 128),Z2267,Z2267⟩,⟨(R Z3075 u64 64),(R (R Z7762 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u47 (R u15 Z724 15) 47),(R Z4586 u106 106),(R u47 (R u15 Z724 15) 47),(R u47 (R u15 Z724 15) 47)⟩,⟨Z1472,(R Z5680 u102 102),Z1472,Z1472⟩,⟨Z2467,(R (R Z6958 u64 64) u128 128),Z2467,Z2467⟩,Z3471⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3763,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1044,(R Z5251 u102 102),Z1044,Z1044⟩,⟨(R u4 Z1822 4),Z6036,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2735 53),(R (R (R Z7289 u64 64) u110 110) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4185,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1195,Z5498,Z1195,Z1195⟩,⟨(R u57 Z2086 57),(R (R Z6446 u64 64) u128 128),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2921 57),(R (R Z7604 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4446 u32 32) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1349,(R (R Z5622 u32 32) u96 96),Z1349,Z1349⟩,⟨(R u47 Z2299 47),(R Z6760 u110 110),(R u47 Z2299 47),(R u47 Z2299 47)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7822 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z879,Z4708,Z879,Z879⟩,⟨(R (R Z1524 u14 14) u32 32),(R (R Z5714 u103 103) u106 106),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6997 u110 110),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3543⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3826,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1098,Z5299,Z1098,Z1098⟩,⟨(R u68 Z1860 68),(R Z6154 u110 110),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2754 53),(R (R Z7387 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4274 u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1234 u96 96),(R (R Z5520 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2151,Z6501,Z2151,Z2151⟩,⟨Z2946,(R Z7678 u110 110),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4468 u32 32) u96 96),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1389 u123 123),(R (R Z5638 u32 32) u96 96),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2360,(R (R Z6838 u64 64) u128 128),Z2360,Z2360⟩,(R (R (R Z3258 u111 111) u123 123) u128 128)⟩,⟨⟨Z914,(R (R (R Z5116 u32 32) u96 96) u103 103),Z914,Z914⟩,⟨(R u15 Z1567 15),(R Z5746 u103 103),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2611,(R (R Z7036 u64 64) u128 128),Z2611,Z2611⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3674,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z969,(R Z5152 u106 106),Z969,Z969⟩,⟨(R u65 Z1692 65),Z5789,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2677,(R (R Z7166 u64 64) u128 128),Z2677,Z2677⟩⟩,⟨⟨(R u1 Z180 1),Z3876,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1132,(R Z5358 u102 102),Z1132,Z1132⟩,⟨Z1978,Z6342,Z1978,Z1978⟩,⟨(R u53 Z2810 53),(R (R Z7500 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z461 u14 14),Z4364,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1300,(R (R (R Z5592 u32 32) u96 96) u102 102),Z1300,Z1300⟩,⟨(R (R Z2240 u111 111) u123 123),Z6634,(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨(R u57 Z3002 57),(R Z7737 u110 110),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u47 (R u15 Z712 15) 47),(R Z4554 u106 106),(R u47 (R u15 Z712 15) 47),(R u47 (R u15 Z712 15) 47)⟩,⟨(R Z1441 u96 96),(R (R Z5659 u102 102) u103 103),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u47 (R u15 Z2417 15) 47),(R (R Z6916 u64 64) u128 128),(R u47 (R u15 Z2417 15) 47),(R u47 (R u15 Z2417 15) 47)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3730,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1008 68),(R (R (R Z5236 u32 32) u96 96) u103 103),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1771,Z5974,Z1771,Z1771⟩,⟨Z2714,(R (R Z7247 u64 64) u128 128),Z2714,Z2714⟩⟩,⟨⟨(R u78 Z262 78),(R (R Z4138 u32 32) u96 96),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1165,(R (R Z5435 u32 32) u96 96),Z1165,Z1165⟩,⟨Z2052,Z6406,Z2052,Z2052⟩,⟨(R Z2880 u64 64),(R (R (R Z7563 u64 64) u110 110) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4428 u32 32) u96 96) u103 103),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1330,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1330,Z1330⟩,⟨Z2275,(R (R (R Z6700 u64 64) u110 110) u128 128),Z2275,Z2275⟩,⟨Z3093,(R (R Z7786 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4600,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1485,(R Z5685 u102 102),Z1485,Z1485⟩,⟨(R (R (R Z2501 u110 110) u111 111) u128 128),(R (R Z6970 u64 64) u128 128),(R (R (R Z2501 u110 110) u111 111) u128 128),(R (R (R Z2501 u110 110) u111 111) u128 128)⟩,Z3495⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3780,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1062 117),(R Z5265 u103 103),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1831 4),Z6076,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2740 117),(R (R Z7331 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4204 u32 32) u96 96),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1207 u32 32),Z5505,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 Z2123 121),Z6463,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2929 57),Z7638,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4452 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1364,(R (R Z5626 u32 32) u96 96),Z1364,Z1364⟩,⟨(R (R Z2342 u110 110) u111 111),Z6797,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7836 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z888,Z4727,Z888,Z888⟩,⟨(R u78 Z1534 78),(R Z5721 u103 103),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2576,(R Z7005 u110 110),Z2576,Z2576⟩,Z3566⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3830,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1108,Z5306,Z1108,Z1108⟩,⟨Z1871,Z6184,Z1871,Z1871⟩,⟨(R u53 Z2758 53),(R (R Z7422 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u1 Z389 1),Z4298,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1244 57),(R Z5531 u102 102),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2160,(R Z6517 u110 110),Z2160,Z2160⟩,⟨(R u57 Z2950 57),Z7695,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4480 u102 102),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1394,(R (R Z5642 u32 32) u96 96),Z1394,Z1394⟩,⟨(R Z2371 u14 14),(R (R Z6847 u64 64) u128 128),(R Z2371 u14 14),(R Z2371 u14 14)⟩,(R (R Z3263 u111 111) u123 123)⟩,⟨⟨Z924,(R (R Z5120 u32 32) u96 96),Z924,Z924⟩,⟨Z1571,(R Z5759 u106 106),Z1571,Z1571⟩,⟨Z2635,(R Z7078 u110 110),Z2635,Z2635⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3690,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z978 4),Z5164,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1706,Z5801,Z1706,Z1706⟩,⟨Z2684,Z7173,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z206 65),Z3880,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1146,(R Z5371 u103 103),Z1146,Z1146⟩,⟨(R u47 Z1985 47),Z6354,(R u47 Z1985 47),(R u47 Z1985 47)⟩,⟨(R u53 Z2820 53),(R (R Z7511 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4372 u32 32) u96 96),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1310,(R (R (R Z5596 u32 32) u96 96) u102 102),Z1310,Z1310⟩,⟨Z2245,(R (R Z6652 u64 64) u128 128),Z2245,Z2245⟩,⟨(R u57 Z3013 57),(R (R Z7747 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4564 u106 106),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R Z1445 u96 96),(R (R Z5664 u102 102) u106 106),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R u47 (R u15 Z2421 15) 47),(R (R Z6931 u64 64) u128 128),(R u47 (R u15 Z2421 15) 47),(R u47 (R u15 Z2421 15) 47)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3737,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1015 68),(R (R Z5240 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1799,Z5994,Z1799,Z1799⟩,⟨Z2718,(R (R Z7256 u64 64) u128 128),Z2718,Z2718⟩⟩,⟨⟨Z304,Z4153,Z304,Z304⟩,⟨Z1178,(R (R Z5441 u32 32) u96 96),Z1178,Z1178⟩,⟨Z2076,Z6416,Z2076,Z2076⟩,⟨(R Z2906 u128 128),(R (R Z7577 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4433 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1336,(R (R (R Z5613 u32 32) u96 96) u106 106),Z1336,Z1336⟩,⟨Z2287,Z6716,Z2287,Z2287⟩,⟨(R (R Z3100 u123 123) u128 128),Z7801,(R (R Z3100 u123 123) u128 128),(R (R Z3100 u123 123) u128 128)⟩⟩,⟨⟨Z811,Z4644,Z811,Z811⟩,⟨Z1498,(R Z5696 u102 102),Z1498,Z1498⟩,⟨(R (R Z2505 u111 111) u128 128),Z6974,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,Z3527⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3786,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1076,(R Z5276 u106 106),Z1076,Z1076⟩,⟨(R u4 Z1837 4),Z6114,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2744 117),(R Z7339 u110 110),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4223,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1218,(R (R Z5512 u32 32) u96 96),Z1218,Z1218⟩,⟨(R Z2131 u106 106),(R Z6478 u110 110),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2934 121),(R (R Z7651 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z4458 u32 32) u96 96),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1370,(R (R Z5630 u32 32) u96 96),Z1370,Z1370⟩,⟨(R Z2347 u111 111),Z6820,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R Z3182 u64 64),(R (R (R Z7845 u64 64) u110 110) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z895,(R Z5061 u102 102),Z895,Z895⟩,⟨Z1544,(R Z5728 u103 103),Z1544,Z1544⟩,⟨Z2600,(R Z7012 u110 110),Z2600,Z2600⟩,Z3575⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3854,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1116,(R (R (R Z5340 u32 32) u96 96) u102 102),Z1116,Z1116⟩,⟨(R u117 Z1917 117),Z6208,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2762 53),Z7439,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z415 65),Z4312,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1270 121),Z5562,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u47 Z2194 47),Z6542,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u57 Z2954 57),Z7706,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4510 u102 102),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1404,(R (R Z5646 u32 32) u96 96),Z1404,Z1404⟩,⟨(R u47 (R u15 Z2405 15) 47),(R (R Z6862 u64 64) u128 128),(R u47 (R u15 Z2405 15) 47),(R u47 (R u15 Z2405 15) 47)⟩,Z3331⟩,⟨⟨Z941,(R (R Z5125 u32 32) u96 96),Z941,Z941⟩,⟨Z1592,(R Z5766 u106 106),Z1592,Z1592⟩,⟨Z2649,(R Z7114 u110 110),Z2649,Z2649⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3707,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z986 4),Z5176,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1734,Z5834,Z1734,Z1734⟩,⟨Z2703,(R Z7198 u110 110),Z2703,Z2703⟩⟩,⟨⟨(R u65 Z213 65),Z3884,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1154,(R Z5380 u106 106),Z1154,Z1154⟩,⟨Z2030,Z6366,Z2030,Z2030⟩,⟨(R u117 Z2834 117),(R (R Z7530 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u15 Z512 15),Z4398,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1316,(R (R (R Z5600 u32 32) u96 96) u103 103),Z1316,Z1316⟩,⟨Z2258,(R (R Z6669 u64 64) u128 128),Z2258,Z2258⟩,⟨Z3062,(R Z7755 u110 110),Z3062,Z3062⟩⟩,⟨⟨(R u47 (R u15 Z720 15) 47),(R Z4574 u106 106),(R u47 (R u15 Z720 15) 47),(R u47 (R u15 Z720 15) 47)⟩,⟨Z1452,(R (R Z5669 u102 102) u106 106),Z1452,Z1452⟩,⟨(R u47 Z2458 47),(R Z6942 u110 110),(R u47 Z2458 47),(R u47 Z2458 47)⟩,Z3418⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3743,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1030 53),(R (R Z5244 u32 32) u96 96),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1815,(R Z6014 u110 110),Z1815,Z1815⟩,⟨(R u53 Z2725 53),(R (R Z7271 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z4173,(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨Z1182,(R Z5463 u103 103),Z1182,Z1182⟩,⟨(R (R Z2080 u102 102) u103 103),Z6425,(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,⟨(R Z2910 u128 128),(R (R Z7587 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4440 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1340,(R (R Z5617 u32 32) u96 96),Z1340,Z1340⟩,⟨(R Z2292 u106 106),Z6734,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3105,(R (R Z7811 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z851 65),Z4671,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1507,(R Z5703 u102 102),Z1507,Z1507⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6983,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3536⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3801,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1087,Z5290,Z1087,Z1087⟩,⟨(R u68 Z1853 68),Z6134,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2750 117),(R (R Z7361 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4254,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1230 u96 96),(R (R Z5516 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2141,(R (R Z6491 u64 64) u128 128),Z2141,Z2141⟩,⟨(R u121 Z2942 121),(R (R Z7666 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4464 u32 32) u96 96),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1378,(R (R Z5634 u32 32) u96 96),Z1378,Z1378⟩,⟨Z2353,(R (R Z6828 u64 64) u128 128),Z2353,Z2353⟩,(R (R Z3207 u110 110) u128 128)⟩,⟨⟨Z905,Z5083,Z905,Z905⟩,⟨Z1553,(R Z5737 u103 103),Z1553,Z1553⟩,⟨Z2607,(R Z7023 u110 110),Z2607,Z2607⟩,Z3583⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3860,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1124,(R (R Z5344 u32 32) u96 96),Z1124,Z1124⟩,⟨Z1933,(R (R Z6232 u64 64) u128 128),Z1933,Z1933⟩,⟨(R u117 Z2783 117),(R (R Z7460 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4320 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1277 121),Z5576,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u47 Z2200 47),Z6564,(R u47 Z2200 47),(R u47 Z2200 47)⟩,⟨(R u121 Z2974 121),Z7718,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z4524 u103 103),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R Z1420 u32 32),(R (R Z5650 u32 32) u96 96),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u47 Z2409 47),(R (R Z6883 u64 64) u128 128),(R u47 Z2409 47),(R u47 Z2409 47)⟩,Z3351⟩,⟨⟨Z954,(R Z5132 u102 102),Z954,Z954⟩,⟨(R Z1601 u96 96),(R Z5778 u106 106),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R Z2663 u123 123),(R Z7124 u110 110),(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3647,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z966,(R Z5147 u103 103),Z966,Z966⟩,⟨(R u1 Z1663 1),(R Z5785 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2669,(R (R Z7151 u64 64) u128 128),Z2669,Z2669⟩⟩,⟨⟨(R u68 Z174 68),Z3873,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1129,(R (R Z5350 u32 32) u96 96),Z1129,Z1129⟩,⟨Z1945,Z6318,Z1945,Z1945⟩,⟨(R u53 Z2807 53),(R (R (R Z7485 u64 64) u110 110) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z436,Z4340,Z436,Z436⟩,⟨Z1294,(R (R (R Z5589 u32 32) u96 96) u102 102),Z1294,Z1294⟩,⟨(R (R Z2236 u111 111) u123 123),(R (R Z6600 u64 64) u128 128),(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨(R Z2998 u106 106),(R Z7728 u110 110),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u47 (R u15 Z709 15) 47),(R Z4548 u103 103),(R u47 (R u15 Z709 15) 47),(R u47 (R u15 Z709 15) 47)⟩,⟨Z1430,(R (R Z5656 u102 102) u103 103),Z1430,Z1430⟩,⟨(R u47 (R u15 Z2414 15) 47),Z6906,(R u47 (R u15 Z2414 15) 47),(R u47 (R u15 Z2414 15) 47)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3726,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1002 68),(R (R Z5209 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5954,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2709,Z7230,Z2709,Z2709⟩⟩,⟨⟨(R Z249 u14 14),(R Z3935 u106 106),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1162,(R (R (R Z5431 u32 32) u96 96) u102 102),Z1162,Z1162⟩,⟨Z2040,(R (R Z6398 u64 64) u128 128),Z2040,Z2040⟩,⟨Z2859,(R Z7553 u110 110),Z2859,Z2859⟩⟩,⟨⟨(R Z544 u79 79),(R (R (R Z4424 u32 32) u96 96) u102 102),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1326,(R (R (R Z5605 u32 32) u96 96) u103 103),Z1326,Z1326⟩,⟨Z2268,(R (R Z6688 u64 64) u128 128),Z2268,Z2268⟩,⟨Z3076,(R Z7764 u110 110),Z3076,Z3076⟩⟩,⟨⟨(R u47 (R u15 Z725 15) 47),Z4592,(R u47 (R u15 Z725 15) 47),(R u47 (R u15 Z725 15) 47)⟩,⟨Z1473,(R Z5681 u102 102),Z1473,Z1473⟩,⟨Z2469,Z6963,Z2469,Z2469⟩,Z3488⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3775,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1053 117),(R Z5254 u102 102),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1825 4),Z6052,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2736 53),(R (R Z7292 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4186,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1198,Z5501,Z1198,Z1198⟩,⟨(R u57 Z2089 57),(R (R Z6448 u64 64) u128 128),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2922 57),(R (R (R Z7629 u64 64) u110 110) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4448 u32 32) u96 96),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1358,(R (R Z5623 u32 32) u96 96),Z1358,Z1358⟩,⟨(R u47 Z2306 47),Z6781,(R u47 Z2306 47),(R u47 Z2306 47)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R (R Z7829 u64 64) u110 110) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z882,Z4713,Z882,Z882⟩,⟨Z1531,(R (R Z5715 u103 103) u106 106),Z1531,Z1531⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6999,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3546⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3827,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1100,Z5300,Z1100,Z1100⟩,⟨(R u68 Z1862 68),(R (R Z6166 u64 64) u128 128),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2755 53),(R (R (R Z7394 u64 64) u110 110) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4275 u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1235,(R (R Z5521 u102 102) u103 103),Z1235,Z1235⟩,⟨Z2154,Z6502,Z2154,Z2154⟩,⟨(R u57 Z2947 57),(R (R Z7681 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4470 u102 102) u103 103),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1390 u123 123),(R (R Z5639 u32 32) u96 96),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2362,Z6839,Z2362,Z2362⟩,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z916,(R (R (R Z5117 u32 32) u96 96) u106 106),Z916,Z916⟩,⟨Z1568,(R Z5748 u103 103),Z1568,Z1568⟩,⟨Z2613,(R (R Z7052 u64 64) u128 128),Z2613,Z2613⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3675,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z970,(R Z5155 u106 106),Z970,Z970⟩,⟨(R u65 Z1694 65),Z5792,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2680,(R Z7168 u110 110),Z2680,Z2680⟩⟩,⟨⟨(R u1 Z181 1),Z3877,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1134,(R (R Z5363 u103 103) u106 106),Z1134,Z1134⟩,⟨(R u47 Z1979 47),(R (R Z6346 u64 64) u128 128),(R u47 Z1979 47),(R u47 Z1979 47)⟩,⟨(R u53 Z2817 53),Z7503,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z462 u14 14),Z4368,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1302,(R (R (R Z5593 u32 32) u96 96) u102 102),Z1302,Z1302⟩,⟨(R (R Z2241 u111 111) u123 123),(R Z6638 u110 110),(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨(R u57 Z3003 57),(R (R Z7740 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4556 u106 106),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R Z1442 u96 96),(R (R Z5660 u102 102) u103 103),(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨(R u47 Z2418 47),Z6917,(R u47 Z2418 47),(R u47 Z2418 47)⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3732,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1010 68),(R (R (R Z5237 u32 32) u96 96) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1782,Z5978,Z1782,Z1782⟩,⟨Z2715,Z7248,Z2715,Z2715⟩⟩,⟨⟨(R u78 Z268 78),(R (R Z4140 u32 32) u96 96),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1172,(R (R Z5436 u32 32) u96 96),Z1172,Z1172⟩,⟨Z2055,Z6410,Z2055,Z2055⟩,⟨(R Z2881 u64 64),Z7567,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4429 u32 32) u96 96) u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1331,(R (R (R Z5609 u32 32) u96 96) u106 106),Z1331,Z1331⟩,⟨Z2276,(R (R Z6710 u64 64) u128 128),Z2276,Z2276⟩,⟨Z3094,(R (R (R Z7793 u64 64) u110 110) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R u78 Z797 78),Z4620,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1495,(R Z5686 u102 102),Z1495,Z1495⟩,⟨(R (R Z2502 u110 110) u111 111),Z6971,(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,Z3498⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3782,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1064 117),(R Z5269 u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1833 4),Z6077,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2741 117),Z7332,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4212 u103 103),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1208 u32 32),(R (R (R Z5509 u32 32) u96 96) u102 102),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 Z2125 121),Z6468,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2931 121),Z7641,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4453 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1365,(R (R Z5627 u32 32) u96 96),Z1365,Z1365⟩,⟨(R (R Z2344 u110 110) u111 111),Z6800,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨(R Z3179 u64 64),(R Z7838 u110 110),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z891,Z4730,Z891,Z891⟩,⟨Z1535,(R Z5723 u103 103),Z1535,Z1535⟩,⟨Z2581,(R (R Z7008 u64 64) u128 128),Z2581,Z2581⟩,Z3568⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3833,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1113,Z5309,Z1113,Z1113⟩,⟨(R u53 Z1874 53),Z6188,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2759 53),Z7425,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u1 Z392 1),Z4303,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),(R Z5535 u103 103),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2161,(R Z6518 u110 110),Z2161,Z2161⟩,⟨(R u57 Z2951 57),(R (R Z7696 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4482 u102 102),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1396,(R (R Z5643 u32 32) u96 96),Z1396,Z1396⟩,⟨(R u47 Z2402 47),Z6848,(R u47 Z2402 47),(R u47 Z2402 47)⟩,Z3317⟩,⟨⟨Z935,(R (R Z5121 u32 32) u96 96),Z935,Z935⟩,⟨(R u15 Z1572 15),(R Z5761 u106 106),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2639,(R (R Z7081 u64 64) u128 128),Z2639,Z2639⟩,Z3599⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3691,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z980 4),Z5165,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1712,Z5813,Z1712,Z1712⟩,⟨Z2694,(R Z7184 u110 110),Z2694,Z2694⟩⟩,⟨⟨(R u65 Z207 65),Z3881,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1150,(R Z5372 u103 103),Z1150,Z1150⟩,⟨(R u47 Z1986 47),Z6358,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u53 Z2821 53),Z7514,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4374 u102 102),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1311,(R (R (R Z5597 u32 32) u96 96) u102 102),Z1311,Z1311⟩,⟨Z2248,Z6654,Z2248,Z2248⟩,⟨(R u57 Z3014 57),Z7749,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z717 15),(R Z4566 u106 106),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R Z1446 u96 96),(R (R Z5665 u102 102) u106 106),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2454,Z6934,Z2454,Z2454⟩,Z3413⟩⟩,⟨⟨⟨Z35,Z3738,Z35,Z35⟩,⟨(R u68 Z1016 68),(R (R Z5241 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1805,Z6000,Z1805,Z1805⟩,⟨(R u53 Z2721 53),(R (R Z7264 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z328 u79 79),Z4157,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1179,(R (R Z5442 u32 32) u96 96),Z1179,Z1179⟩,⟨(R (R Z2077 u102 102) u103 103),Z6418,(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨(R Z2907 u128 128),Z7579,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4436 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1337,(R (R (R Z5614 u32 32) u96 96) u106 106),Z1337,Z1337⟩,⟨(R Z2289 u106 106),Z6719,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R (R Z3101 u123 123) u128 128),(R (R Z7802 u64 64) u128 128),(R (R Z3101 u123 123) u128 128),(R (R Z3101 u123 123) u128 128)⟩⟩,⟨⟨(R u1 Z814 1),Z4648,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1499,(R Z5698 u102 102),Z1499,Z1499⟩,⟨(R (R Z2506 u110 110) u128 128),Z6976,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3530⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3787,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1079,Z5281,Z1079,Z1079⟩,⟨(R u4 Z1838 4),Z6118,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2745 117),(R (R Z7342 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z365 68),Z4243,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1221,(R (R Z5513 u32 32) u96 96),Z1221,Z1221⟩,⟨Z2137,Z6486,Z2137,Z2137⟩,⟨(R u121 Z2939 121),(R (R Z7659 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4459 u32 32) u96 96),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1372,(R (R Z5631 u32 32) u96 96),Z1372,Z1372⟩,⟨Z2349,Z6821,Z2349,Z2349⟩,⟨Z3183,(R (R (R Z7851 u64 64) u110 110) u128 128),Z3183,Z3183⟩⟩,⟨⟨Z897,Z5068,Z897,Z897⟩,⟨(R u78 Z1545 78),(R Z5730 u103 103),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2601,(R (R Z7015 u64 64) u128 128),Z2601,Z2601⟩,Z3577⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3856,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1121,(R (R (R Z5341 u32 32) u96 96) u103 103),Z1121,Z1121⟩,⟨Z1928,Z6214,Z1928,Z1928⟩,⟨(R u53 Z2763 53),(R Z7440 u110 110),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z418 65),Z4314,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1271 121),Z5563,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u47 Z2195 47),Z6544,(R u47 Z2195 47),(R u47 Z2195 47)⟩,⟨(R u57 Z2955 57),Z7707,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4512 u102 102),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1410,(R (R Z5647 u32 32) u96 96),Z1410,Z1410⟩,⟨(R u47 Z2406 47),(R Z6870 u110 110),(R u47 Z2406 47),(R u47 Z2406 47)⟩,Z3337⟩,⟨⟨Z944,(R (R Z5126 u32 32) u96 96),Z944,Z944⟩,⟨Z1594,(R Z5772 u106 106),Z1594,Z1594⟩,⟨Z2658,(R (R Z7117 u64 64) u128 128),Z2658,Z2658⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3710,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z987 4),Z5177,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1736,Z5837,Z1736,Z1736⟩,⟨Z2704,Z7200,Z2704,Z2704⟩⟩,⟨⟨(R u65 Z214 65),Z3886,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1155,Z5405,Z1155,Z1155⟩,⟨Z2032,Z6372,Z2032,Z2032⟩,⟨(R u117 Z2836 117),(R Z7535 u110 110),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z535,Z4406,Z535,Z535⟩,⟨Z1317,(R (R (R Z5601 u32 32) u96 96) u103 103),Z1317,Z1317⟩,⟨Z2259,(R (R Z6670 u64 64) u128 128),Z2259,Z2259⟩,⟨Z3072,Z7757,Z3072,Z3072⟩⟩,⟨⟨(R u47 (R u15 Z721 15) 47),(R Z4579 u106 106),(R u47 (R u15 Z721 15) 47),(R u47 (R u15 Z721 15) 47)⟩,⟨Z1469,(R (R Z5670 u102 102) u106 106),Z1469,Z1469⟩,⟨(R u47 Z2459 47),Z6944,(R u47 Z2459 47),(R u47 Z2459 47)⟩,Z3420⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3746,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1032 53),(R (R Z5245 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1816 u103 103),Z6022,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2726 53),(R Z7279 u110 110),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z334,Z4174,Z334,Z334⟩,⟨Z1186,(R Z5469 u106 106),Z1186,Z1186⟩,⟨(R Z2081 u103 103),Z6430,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R Z2911 u128 128),(R (R Z7596 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4442 u32 32) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1341,(R (R Z5618 u32 32) u96 96),Z1341,Z1341⟩,⟨Z2293,Z6742,Z2293,Z2293⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R (R Z7814 u64 64) u110 110) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z859,Z4674,Z859,Z859⟩,⟨Z1509,(R Z5704 u102 102),Z1509,Z1509⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6986,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3538⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3803,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1088,Z5294,Z1088,Z1088⟩,⟨(R u68 Z1854 68),Z6140,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2751 117),Z7364,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4261 u32 32) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1231,(R (R Z5517 u32 32) u96 96),Z1231,Z1231⟩,⟨Z2145,(R (R Z6492 u64 64) u128 128),Z2145,Z2145⟩,⟨(R u121 Z2943 121),(R (R Z7672 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4465 u32 32) u96 96),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1379,(R (R Z5635 u32 32) u96 96),Z1379,Z1379⟩,⟨Z2354,Z6831,Z2354,Z2354⟩,(R (R Z3208 u110 110) u128 128)⟩,⟨⟨Z908,(R (R Z5089 u32 32) u96 96),Z908,Z908⟩,⟨Z1564,(R Z5738 u103 103),Z1564,Z1564⟩,⟨Z2608,(R (R Z7026 u64 64) u128 128),Z2608,Z2608⟩,Z3585⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3861,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1125,(R (R Z5345 u32 32) u96 96),Z1125,Z1125⟩,⟨Z1935,Z6254,Z1935,Z1935⟩,⟨(R u117 Z2784 117),(R Z7464 u110 110),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4322 u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1279 121),Z5582,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u47 Z2207 47),(R (R Z6566 u64 64) u128 128),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u121 Z2976 121),(R Z7719 u110 110),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z4535 u103 103),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1422,(R (R Z5651 u32 32) u96 96),Z1422,Z1422⟩,⟨(R u47 (R u15 Z2410 15) 47),Z6889,(R u47 (R u15 Z2410 15) 47),(R u47 (R u15 Z2410 15) 47)⟩,Z3352⟩,⟨⟨Z956,(R Z5136 u102 102),Z956,Z956⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z5779 u106 106),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R Z2665 u123 123),(R (R Z7136 u64 64) u128 128),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3651,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z967,(R Z5149 u106 106),Z967,Z967⟩,⟨Z1680,(R Z5787 u106 106),Z1680,Z1680⟩,⟨Z2671,(R Z7159 u110 110),Z2671,Z2671⟩⟩,⟨⟨Z175,Z3874,Z175,Z175⟩,⟨Z1130,(R (R Z5351 u32 32) u96 96),Z1130,Z1130⟩,⟨Z1948,Z6322,Z1948,Z1948⟩,⟨(R u53 Z2808 53),(R (R Z7488 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z440,Z4346,Z440,Z440⟩,⟨Z1296,(R (R (R Z5590 u32 32) u96 96) u102 102),Z1296,Z1296⟩,⟨(R (R Z2238 u111 111) u123 123),(R (R Z6626 u64 64) u128 128),(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨(R u57 Z3000 57),(R (R (R Z7729 u64 64) u110 110) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4551 u103 103),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1435,(R (R Z5657 u102 102) u103 103),Z1435,Z1435⟩,⟨(R u47 Z2415 47),Z6910,(R u47 Z2415 47),(R u47 Z2415 47)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3727,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1004 68),(R (R Z5222 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R Z1764 u102 102) u106 106),Z5962,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2710,(R Z7234 u110 110),Z2710,Z2710⟩⟩,⟨⟨(R Z250 u14 14),Z4126,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1163,(R (R (R Z5432 u32 32) u96 96) u103 103),Z1163,Z1163⟩,⟨Z2044,(R (R Z6400 u64 64) u128 128),Z2044,Z2044⟩,⟨Z2866,Z7559,Z2866,Z2866⟩⟩,⟨⟨(R Z545 u79 79),(R (R (R Z4425 u32 32) u96 96) u103 103),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1328,(R (R (R Z5606 u32 32) u96 96) u103 103),Z1328,Z1328⟩,⟨Z2273,(R Z6694 u110 110),Z2273,Z2273⟩,⟨(R Z3078 u64 64),(R (R (R Z7765 u64 64) u110 110) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u15 Z726 15),Z4596,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1476,(R Z5683 u102 102),Z1476,Z1476⟩,⟨Z2472,Z6965,Z2472,Z2472⟩,Z3489⟩⟩,⟨⟨⟨Z88,Z3776,Z88,Z88⟩,⟨(R u117 Z1056 117),(R Z5261 u103 103),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1827 4),Z6054,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2737 117),(R Z7303 u110 110),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4196,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1203 u32 32),Z5502,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u57 Z2095 57),Z6454,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2926 57),(R (R Z7632 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4449 u32 32) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1362,(R (R Z5624 u32 32) u96 96),Z1362,Z1362⟩,⟨(R u47 Z2308 47),Z6787,(R u47 Z2308 47),(R u47 Z2308 47)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7832 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z885,Z4714,Z885,Z885⟩,⟨(R u78 Z1532 78),(R Z5717 u103 103),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2560,(R (R Z7000 u64 64) u128 128),Z2560,Z2560⟩,Z3550⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3828,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1101,Z5303,Z1101,Z1101⟩,⟨(R u68 Z1863 68),(R (R Z6168 u64 64) u128 128),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2756 53),(R (R Z7397 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z384,Z4290,Z384,Z384⟩,⟨(R u57 Z1239 57),(R Z5525 u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2157,Z6508,Z2157,Z2157⟩,⟨(R u57 Z2948 57),(R (R (R Z7684 u64 64) u110 110) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z4472 u102 102) u103 103),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R Z1391 u123 123),(R (R Z5640 u32 32) u96 96),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2365,Z6843,Z2365,Z2365⟩,(R (R (R Z3260 u111 111) u123 123) u128 128)⟩,⟨⟨Z917,(R (R Z5118 u32 32) u96 96),Z917,Z917⟩,⟨(R u15 Z1569 15),(R Z5749 u103 103),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2623,Z7056,Z2623,Z2623⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3677,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z973 4),Z5157,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u65 Z1698 65),Z5794,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2681,(R (R (R Z7169 u64 64) u110 110) u128 128),Z2681,Z2681⟩⟩,⟨⟨(R u1 Z182 1),Z3878,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1135,(R Z5368 u103 103),Z1135,Z1135⟩,⟨(R u47 Z1982 47),(R (R Z6348 u64 64) u128 128),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u53 Z2818 53),Z7506,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z464,(R (R Z4369 u32 32) u96 96),Z464,Z464⟩,⟨Z1305,(R (R (R Z5594 u32 32) u96 96) u102 102),Z1305,Z1305⟩,⟨Z2242,Z6646,Z2242,Z2242⟩,⟨(R u57 Z3010 57),(R Z7744 u110 110),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u47 (R u15 Z714 15) 47),(R Z4558 u106 106),(R u47 (R u15 Z714 15) 47),(R u47 (R u15 Z714 15) 47)⟩,⟨(R Z1443 u96 96),(R (R Z5661 u102 102) u103 103),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u47 (R u15 Z2419 15) 47),Z6926,(R u47 (R u15 Z2419 15) 47),(R u47 (R u15 Z2419 15) 47)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3733,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1012 68),(R (R Z5238 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1787,Z5982,Z1787,Z1787⟩,⟨Z2716,Z7250,Z2716,Z2716⟩⟩,⟨⟨(R Z277 u102 102),(R Z4141 u102 102),(R Z277 u102 102),(R Z277 u102 102)⟩,⟨Z1176,(R (R Z5437 u32 32) u96 96),Z1176,Z1176⟩,⟨Z2056,Z6412,Z2056,Z2056⟩,⟨(R Z2883 u64 64),(R Z7574 u110 110),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1334,(R (R (R Z5610 u32 32) u96 96) u106 106),Z1334,Z1334⟩,⟨Z2278,(R (R Z6712 u64 64) u128 128),Z2278,Z2278⟩,⟨Z3098,(R (R Z7796 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R u78 Z799 78),Z4624,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1496,(R Z5691 u102 102),Z1496,Z1496⟩,⟨(R (R (R Z2503 u110 110) u111 111) u128 128),Z6972,(R (R (R Z2503 u110 110) u111 111) u128 128),(R (R (R Z2503 u110 110) u111 111) u128 128)⟩,Z3505⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3783,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1067 117),(R Z5270 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1834 4),(R (R Z6098 u64 64) u128 128),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2742 117),Z7333,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z352 4),Z4220,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1212,(R (R (R Z5510 u32 32) u96 96) u103 103),Z1212,Z1212⟩,⟨(R u121 Z2126 121),Z6469,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2932 121),(R (R Z7642 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4454 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1367,(R (R Z5628 u32 32) u96 96),Z1367,Z1367⟩,⟨(R (R Z2345 u110 110) u111 111),(R (R Z6805 u64 64) u128 128),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨(R Z3180 u64 64),(R (R (R Z7839 u64 64) u110 110) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z892,Z4731,Z892,Z892⟩,⟨(R u78 Z1536 78),(R Z5724 u103 103),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2582,Z7009,Z2582,Z2582⟩,Z3570⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3835,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1114,Z5312,Z1114,Z1114⟩,⟨(R u53 Z1879 53),Z6194,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2760 53),Z7429,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z395 1),Z4309,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 Z1265 121),(R Z5539 u103 103),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2162,(R (R Z6532 u64 64) u128 128),Z2162,Z2162⟩,⟨(R u57 Z2952 57),(R Z7701 u110 110),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4488 u102 102),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1398,(R (R Z5644 u32 32) u96 96),Z1398,Z1398⟩,⟨(R u47 Z2403 47),Z6850,(R u47 Z2403 47),(R u47 Z2403 47)⟩,Z3321⟩,⟨⟨Z938,(R (R Z5123 u32 32) u96 96),Z938,Z938⟩,⟨(R u15 Z1573 15),(R Z5762 u106 106),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2645,Z7098,Z2645,Z2645⟩,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3692,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z982 4),Z5170,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1726,Z5821,Z1726,Z1726⟩,⟨Z2697,(R (R Z7187 u64 64) u128 128),Z2697,Z2697⟩⟩,⟨⟨(R u65 Z208 65),Z3882,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1151,(R Z5376 u106 106),Z1151,Z1151⟩,⟨(R u47 Z1995 47),Z6362,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u53 Z2822 53),(R Z7518 u110 110),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z493,(R Z4378 u103 103),Z493,Z493⟩,⟨Z1313,(R (R (R (R Z5598 u32 32) u96 96) u103 103) u106 106),Z1313,Z1313⟩,⟨Z2254,(R Z6657 u110 110),Z2254,Z2254⟩,⟨Z3024,(R (R Z7753 u64 64) u128 128),Z3024,Z3024⟩⟩,⟨⟨(R u47 (R u15 Z718 15) 47),(R Z4567 u106 106),(R u47 (R u15 Z718 15) 47),(R u47 (R u15 Z718 15) 47)⟩,⟨Z1447,(R (R Z5666 u102 102) u106 106),Z1447,Z1447⟩,⟨(R u47 Z2455 47),Z6935,(R u47 Z2455 47),(R u47 Z2455 47)⟩,Z3415⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3739,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1023,(R (R Z5242 u32 32) u96 96),Z1023,Z1023⟩,⟨(R Z1813 u103 103),Z6002,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2722 53),Z7266,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4165,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1180,(R Z5448 u102 102),Z1180,Z1180⟩,⟨(R (R Z2078 u102 102) u103 103),Z6422,(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨Z2908,Z7580,Z2908,Z2908⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4437 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1338,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1338,Z1338⟩,⟨(R Z2290 u106 106),Z6724,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3102 u123 123),(R Z7804 u110 110),(R Z3102 u123 123),(R Z3102 u123 123)⟩⟩,⟨⟨(R u65 Z840 65),Z4652,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1500,(R Z5700 u102 102),Z1500,Z1500⟩,⟨Z2507,(R Z6978 u110 110),Z2507,Z2507⟩,Z3531⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3789,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1082,Z5285,Z1082,Z1082⟩,⟨(R u68 Z1848 68),Z6126,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2747 117),(R (R Z7352 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4250,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1224,(R (R Z5514 u32 32) u96 96),Z1224,Z1224⟩,⟨Z2138,(R (R Z6489 u64 64) u128 128),Z2138,Z2138⟩,⟨(R u121 Z2940 121),Z7661,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4461 u32 32) u96 96),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1373,(R (R Z5632 u32 32) u96 96),Z1373,Z1373⟩,⟨Z2350,Z6823,Z2350,Z2350⟩,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨Z899,(R (R Z5075 u32 32) u96 96),Z899,Z899⟩,⟨(R u78 Z1546 78),(R Z5731 u103 103),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2602,(R Z7018 u110 110),Z2602,Z2602⟩,Z3579⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3858,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1122,(R (R (R Z5342 u32 32) u96 96) u106 106),Z1122,Z1122⟩,⟨Z1929,(R Z6218 u110 110),Z1929,Z1929⟩,⟨(R u117 Z2780 117),(R (R Z7443 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4317 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1274 121),Z5564,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u47 Z2196 47),(R Z6554 u110 110),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u57 Z2956 57),(R Z7708 u110 110),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R Z4516 u103 103) u106 106),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R Z1415 u32 32),(R (R Z5648 u32 32) u96 96),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u47 Z2407 47),(R (R Z6873 u64 64) u128 128),(R u47 Z2407 47),(R u47 Z2407 47)⟩,Z3339⟩,⟨⟨Z945,(R (R Z5127 u102 102) u103 103),Z945,Z945⟩,⟨Z1597,(R Z5774 u106 106),Z1597,Z1597⟩,⟨(R Z2660 u123 123),Z7120,(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3621⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3712,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z989 4),Z5185,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1738,Z5838,Z1738,Z1738⟩,⟨Z2705,(R (R Z7201 u64 64) u128 128),Z2705,Z2705⟩⟩,⟨⟨(R u65 Z219 65),Z3915,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1157,Z5407,Z1157,Z1157⟩,⟨Z2033,Z6377,Z2033,Z2033⟩,⟨(R u117 Z2843 117),(R (R Z7538 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z540 u79 79),Z4416,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1320,(R (R (R Z5602 u32 32) u96 96) u103 103),Z1320,Z1320⟩,⟨Z2264,(R (R Z6672 u64 64) u128 128),Z2264,Z2264⟩,⟨(R Z3073 u64 64),(R (R Z7758 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u15 Z722 15),(R Z4583 u106 106),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1470,(R (R Z5671 u102 102) u106 106),Z1470,Z1470⟩,⟨(R u47 Z2461 47),(R (R Z6945 u64 64) u128 128),(R u47 Z2461 47),(R u47 Z2461 47)⟩,Z3464⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3749,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z5246 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1817 u103 103),(R (R Z6026 u64 64) u128 128),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2729 53),(R (R Z7282 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4175,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1189,(R Z5472 u106 106),Z1189,Z1189⟩,⟨(R Z2082 u102 102),(R Z6434 u110 110),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u57 Z2916 57),Z7597,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4444 u32 32) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1343,(R (R Z5619 u32 32) u96 96),Z1343,Z1343⟩,⟨(R Z2294 u106 106),Z6756,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7817 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z864,Z4683,Z864,Z864⟩,⟨Z1518,(R Z5707 u102 102),Z1518,Z1518⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6991 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3539⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3806,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1090,Z5296,Z1090,Z1090⟩,⟨(R u68 Z1857 68),Z6145,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2752 117),(R (R Z7369 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4262 u32 32) u96 96),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1232 u96 96),(R (R Z5518 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2147,Z6494,Z2147,Z2147⟩,⟨(R u121 Z2944 121),(R Z7674 u110 110),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z645,(R (R Z4466 u32 32) u96 96),Z645,Z645⟩,⟨Z1381,(R (R Z5636 u32 32) u96 96),Z1381,Z1381⟩,⟨Z2356,Z6833,Z2356,Z2356⟩,Z3211⟩,⟨⟨Z911,(R (R Z5102 u32 32) u96 96),Z911,Z911⟩,⟨(R u15 Z1565 15),(R Z5739 u103 103),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2609,(R (R Z7030 u64 64) u128 128),Z2609,Z2609⟩,Z3586⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3862,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1126,(R (R Z5346 u32 32) u96 96),Z1126,Z1126⟩,⟨Z1937,(R Z6278 u110 110),Z1937,Z1937⟩,⟨(R u117 Z2786 117),(R (R Z7467 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4326 u103 103),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1280 121),Z5583,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2219,(R (R Z6568 u64 64) u128 128),Z2219,Z2219⟩,⟨(R u121 Z2977 121),(R (R Z7722 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z4539 u103 103),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1423,(R (R Z5652 u32 32) u96 96),Z1423,Z1423⟩,⟨(R u47 (R u15 Z2411 15) 47),Z6895,(R u47 (R u15 Z2411 15) 47),(R u47 (R u15 Z2411 15) 47)⟩,Z3353⟩,⟨⟨Z958,(R Z5137 u102 102),Z958,Z958⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5780 u106 106),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2666,(R Z7141 u110 110),Z2666,Z2666⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3671,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z968,(R Z5150 u106 106),Z968,Z968⟩,⟨(R u65 Z1689 65),(R Z5788 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2673,(R (R Z7162 u64 64) u128 128),Z2673,Z2673⟩⟩,⟨⟨(R u1 Z176 1),Z3875,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1131,(R (R Z5352 u102 102) u103 103),Z1131,Z1131⟩,⟨Z1949,(R Z6334 u110 110),Z1949,Z1949⟩,⟨(R u53 Z2809 53),Z7492,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z450,Z4354,Z450,Z450⟩,⟨Z1299,(R (R (R Z5591 u32 32) u96 96) u102 102),Z1299,Z1299⟩,⟨(R Z2239 u123 123),(R (R Z6628 u64 64) u128 128),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u57 Z3001 57),(R (R Z7732 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u15 Z711 15),(R Z4552 u103 103),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1436,(R (R Z5658 u102 102) u103 103),Z1436,Z1436⟩,⟨(R u47 (R u15 Z2416 15) 47),(R Z6913 u110 110),(R u47 (R u15 Z2416 15) 47),(R u47 (R u15 Z2416 15) 47)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3729,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1006 68),(R (R (R Z5235 u32 32) u96 96) u102 102),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1765,Z5966,Z1765,Z1765⟩,⟨Z2713,(R (R Z7237 u64 64) u128 128),Z2713,Z2713⟩⟩,⟨⟨(R Z253 u14 14),(R (R Z4137 u32 32) u96 96),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1164,(R (R (R Z5433 u32 32) u96 96) u106 106),Z1164,Z1164⟩,⟨Z2046,Z6402,Z2046,Z2046⟩,⟨Z2878,(R Z7562 u110 110),Z2878,Z2878⟩⟩,⟨⟨Z546,(R (R (R Z4426 u32 32) u96 96) u103 103),Z546,Z546⟩,⟨Z1329,(R (R (R Z5607 u32 32) u96 96) u103 103),Z1329,Z1329⟩,⟨Z2274,(R (R (R Z6698 u64 64) u110 110) u128 128),Z2274,Z2274⟩,⟨Z3092,(R (R Z7768 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨Z758,Z4599,Z758,Z758⟩,⟨Z1479,(R Z5684 u102 102),Z1479,Z1479⟩,⟨Z2498,(R Z6967 u110 110),Z2498,Z2498⟩,Z3493⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3778,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1058 117),(R Z5264 u103 103),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1828 4),Z6062,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2738 117),(R (R Z7306 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4202 u32 32) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1205,Z5504,Z1205,Z1205⟩,⟨(R u121 Z2121 121),Z6462,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2927 57),Z7635,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4450 u32 32) u96 96),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1363,(R (R Z5625 u32 32) u96 96),Z1363,Z1363⟩,⟨Z2320,(R (R Z6792 u64 64) u128 128),Z2320,Z2320⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7833 u110 110),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z887,Z4718,Z887,Z887⟩,⟨Z1533,(R Z5718 u103 103),Z1533,Z1533⟩,⟨Z2573,Z7003,Z2573,Z2573⟩,Z3563⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3829,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1103,Z5304,Z1103,Z1103⟩,⟨(R u68 Z1864 68),Z6182,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2757 53),Z7415,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z387,Z4291,Z387,Z387⟩,⟨(R u57 Z1242 57),(R Z5526 u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2159,Z6509,Z2159,Z2159⟩,⟨(R u57 Z2949 57),(R (R Z7687 u64 64) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4474 u102 102) u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1393 u123 123),(R (R Z5641 u32 32) u96 96),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R Z2370 u14 14),Z6846,(R Z2370 u14 14),(R Z2370 u14 14)⟩,(R (R Z3261 u111 111) u128 128)⟩,⟨⟨Z919,(R (R Z5119 u32 32) u96 96),Z919,Z919⟩,⟨(R u15 Z1570 15),(R Z5752 u103 103),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2634,(R (R Z7067 u64 64) u128 128),Z2634,Z2634⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3684,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z976 4),Z5161,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u65 Z1700 65),Z5795,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2683,(R (R Z7172 u64 64) u128 128),Z2683,Z2683⟩⟩,⟨⟨(R u65 Z202 65),Z3879,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1137,(R Z5369 u103 103),Z1137,Z1137⟩,⟨Z1984,Z6350,Z1984,Z1984⟩,⟨(R u53 Z2819 53),Z7510,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z4370 u32 32) u96 96),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1308,(R (R (R Z5595 u32 32) u96 96) u102 102),Z1308,Z1308⟩,⟨Z2243,(R (R Z6650 u64 64) u128 128),Z2243,Z2243⟩,⟨(R u57 Z3012 57),Z7746,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u47 (R u15 Z715 15) 47),(R Z4560 u106 106),(R u47 (R u15 Z715 15) 47),(R u47 (R u15 Z715 15) 47)⟩,⟨Z1444,(R (R Z5662 u102 102) u103 103),Z1444,Z1444⟩,⟨(R u47 (R u15 Z2420 15) 47),(R Z6928 u110 110),(R u47 (R u15 Z2420 15) 47),(R u47 (R u15 Z2420 15) 47)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3735,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1013 68),(R (R Z5239 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1790,Z5990,Z1790,Z1790⟩,⟨Z2717,Z7252,Z2717,Z2717⟩⟩,⟨⟨(R u15 Z301 15),(R Z4150 u106 106),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1177,(R (R Z5439 u32 32) u96 96),Z1177,Z1177⟩,⟨Z2073,Z6414,Z2073,Z2073⟩,⟨Z2904,Z7576,Z2904,Z2904⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1335,(R (R (R Z5611 u32 32) u96 96) u106 106),Z1335,Z1335⟩,⟨Z2285,Z6715,Z2285,Z2285⟩,⟨(R (R Z3099 u123 123) u128 128),Z7797,(R (R Z3099 u123 123) u128 128),(R (R Z3099 u123 123) u128 128)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4642,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1497,(R Z5692 u102 102),Z1497,Z1497⟩,⟨(R (R (R Z2504 u110 110) u111 111) u128 128),Z6973,(R (R (R Z2504 u110 110) u111 111) u128 128),(R (R (R Z2504 u110 110) u111 111) u128 128)⟩,Z3517⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3784,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1069 117),(R Z5275 u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1836 4),(R (R Z6100 u64 64) u128 128),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2743 117),Z7335,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4221,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1215,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1215,Z1215⟩,⟨(R u121 Z2128 121),Z6471,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2933 121),Z7643,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z599,(R (R Z4457 u32 32) u96 96),Z599,Z599⟩,⟨Z1368,(R (R Z5629 u32 32) u96 96),Z1368,Z1368⟩,⟨(R Z2346 u110 110),Z6812,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R Z3181 u64 64),(R (R Z7842 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z894,Z4732,Z894,Z894⟩,⟨(R u78 Z1543 78),(R Z5725 u103 103),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2585,Z7010,Z2585,Z2585⟩,Z3572⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3837,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1115,(R (R Z5327 u32 32) u96 96),Z1115,Z1115⟩,⟨(R u117 Z1914 117),Z6206,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2761 53),(R (R Z7433 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z396 1),Z4310,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1268 121),(R Z5547 u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2189,Z6534,Z2189,Z2189⟩,⟨(R u57 Z2953 57),(R (R Z7704 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4490 u102 102),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1403,(R (R Z5645 u32 32) u96 96),Z1403,Z1403⟩,⟨(R u47 Z2404 47),(R (R Z6855 u64 64) u128 128),(R u47 Z2404 47),(R u47 Z2404 47)⟩,Z3323⟩,⟨⟨Z940,(R (R Z5124 u32 32) u96 96),Z940,Z940⟩,⟨Z1590,(R Z5765 u106 106),Z1590,Z1590⟩,⟨Z2646,Z7112,Z2646,Z2646⟩,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3696,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z984 4),Z5171,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1729,Z5822,Z1729,Z1729⟩,⟨Z2699,Z7191,Z2699,Z2699⟩⟩,⟨⟨(R u65 Z212 65),Z3883,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1153,(R Z5379 u106 106),Z1153,Z1153⟩,⟨Z2000,Z6364,Z2000,Z2000⟩,⟨(R u117 Z2833 117),Z7522,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u15 Z499 15),(R Z4382 u106 106),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1315,(R (R (R Z5599 u32 32) u96 96) u103 103),Z1315,Z1315⟩,⟨Z2256,(R Z6658 u110 110),Z2256,Z2256⟩,⟨Z3052,Z7754,Z3052,Z3052⟩⟩,⟨⟨(R u15 Z719 15),(R Z4570 u106 106),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1450,(R (R Z5668 u102 102) u106 106),Z1450,Z1450⟩,⟨(R u47 Z2456 47),Z6940,(R u47 Z2456 47),(R u47 Z2456 47)⟩,Z3417⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3741,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1027 53),(R (R Z5243 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1814 u103 103),Z6006,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2724 53),(R Z7268 u110 110),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z4166,(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨Z1181,(R Z5453 u102 102),Z1181,Z1181⟩,⟨(R (R Z2079 u102 102) u103 103),Z6424,(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨(R Z2909 u128 128),Z7586,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4439 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1339,(R (R (R Z5616 u32 32) u96 96) u106 106),Z1339,Z1339⟩,⟨(R Z2291 u106 106),Z6725,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R (R Z3103 u123 123) u128 128),(R (R Z7807 u64 64) u128 128),(R (R Z3103 u123 123) u128 128),(R (R Z3103 u123 123) u128 128)⟩⟩,⟨⟨(R u65 Z845 65),Z4668,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1505,(R Z5701 u102 102),Z1505,Z1505⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6981 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3534⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3792,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1084,Z5287,Z1084,Z1084⟩,⟨(R u68 Z1851 68),Z6130,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2748 117),Z7360,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4252,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1229 u96 96),(R (R Z5515 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2140,(R (R Z6490 u64 64) u128 128),Z2140,Z2140⟩,⟨(R u121 Z2941 121),(R Z7663 u110 110),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4462 u32 32) u96 96),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1375,(R (R Z5633 u32 32) u96 96),Z1375,Z1375⟩,⟨Z2351,(R Z6825 u110 110),Z2351,Z2351⟩,(R Z3206 u128 128)⟩,⟨⟨Z903,(R Z5076 u102 102),Z903,Z903⟩,⟨(R Z1548 u96 96),(R Z5736 u103 103),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2606,(R (R Z7021 u64 64) u128 128),Z2606,Z2606⟩,Z3582⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3859,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1123,(R (R Z5343 u32 32) u96 96),Z1123,Z1123⟩,⟨Z1931,(R (R Z6230 u64 64) u128 128),Z1931,Z1931⟩,⟨(R u117 Z2781 117),(R (R Z7452 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4318 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1276 121),Z5572,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2198,Z6562,Z2198,Z2198⟩,⟨(R u121 Z2973 121),(R (R Z7711 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z4520 u103 103),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R Z1419 u32 32),(R (R Z5649 u32 32) u96 96),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u47 (R u15 Z2408 15) 47),(R (R (R Z6880 u64 64) u110 110) u128 128),(R u47 (R u15 Z2408 15) 47),(R u47 (R u15 Z2408 15) 47)⟩,Z3341⟩,⟨⟨Z952,(R Z5130 u102 102),Z952,Z952⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z5776 u106 106),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R Z2661 u123 123),Z7123,(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3629⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3713,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z990 4),(R (R Z5195 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5868,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2706,Z7220,Z2706,Z2706⟩⟩,⟨⟨Z225,(R (R Z3922 u32 32) u96 96),Z225,Z225⟩,⟨Z1160,Z5411,Z1160,Z1160⟩,⟨Z2036,(R Z6386 u110 110),Z2036,Z2036⟩,⟨(R u117 Z2845 117),Z7540,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z541 u79 79),(R (R (R Z4421 u32 32) u96 96) u102 102),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1322,(R (R (R Z5603 u32 32) u96 96) u103 103),Z1322,Z1322⟩,⟨Z2266,(R Z6674 u110 110),Z2266,Z2266⟩,⟨(R Z3074 u64 64),(R Z7759 u110 110),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u47 (R u15 Z723 15) 47),(R Z4584 u106 106),(R u47 (R u15 Z723 15) 47),(R u47 (R u15 Z723 15) 47)⟩,⟨Z1471,(R Z5679 u102 102),Z1471,Z1471⟩,⟨(R u47 Z2463 47),Z6953,(R u47 Z2463 47),(R u47 Z2463 47)⟩,Z3470⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3756,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1041 53),(R (R Z5247 u102 102) u103 103),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1818,(R (R Z6028 u64 64) u128 128),Z1818,Z1818⟩,⟨(R u53 Z2732 53),(R Z7288 u110 110),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4182,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1192,Z5484,Z1192,Z1192⟩,⟨Z2083,Z6442,Z2083,Z2083⟩,⟨(R u57 Z2920 57),(R Z7601 u110 110),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4445 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1346,(R (R Z5621 u32 32) u96 96),Z1346,Z1346⟩,⟨Z2295,Z6758,Z2295,Z2295⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7819 u110 110),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z873,Z4704,Z873,Z873⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R Z5708 u103 103) u106 106),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6992,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3540⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3823,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1093,Z5298,Z1093,Z1093⟩,⟨(R u68 Z1859 68),Z6150,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2753,(R (R Z7376 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4264 u32 32) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1233 u96 96),(R (R Z5519 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2149,Z6498,Z2149,Z2149⟩,⟨(R (R u121 Z2945 121) u123 123),(R (R Z7677 u64 64) u128 128),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4467 u32 32) u96 96),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1384,(R (R Z5637 u32 32) u96 96),Z1384,Z1384⟩,⟨Z2359,(R Z6835 u110 110),Z2359,Z2359⟩,(R Z3233 u64 64)⟩,⟨⟨Z913,(R (R (R Z5115 u32 32) u96 96) u102 102),Z913,Z913⟩,⟨Z1566,(R Z5745 u103 103),Z1566,Z1566⟩,⟨Z2610,(R (R (R Z7033 u64 64) u110 110) u128 128),Z2610,Z2610⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3866,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1127,(R (R Z5348 u32 32) u96 96),Z1127,Z1127⟩,⟨Z1939,Z6294,Z1939,Z1939⟩,⟨(R u117 Z2788 117),(R (R Z7478 u64 64) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4328 u103 103),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1288,(R (R (R (R Z5587 u32 32) u96 96) u102 102) u103 103),Z1288,Z1288⟩,⟨Z2224,Z6577,Z2224,Z2224⟩,⟨(R u121 Z2979 121),(R Z7723 u110 110),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4543 u103 103),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1424,(R (R (R Z5653 u102 102) u103 103) u106 106),Z1424,Z1424⟩,⟨(R u47 Z2412 47),(R (R Z6900 u64 64) u128 128),(R u47 Z2412 47),(R u47 Z2412 47)⟩,Z3355⟩,⟨⟨Z961,(R Z5144 u103 103),Z961,Z961⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z5782 u106 106),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2667,(R (R Z7144 u64 64) u128 128),Z2667,Z2667⟩,Z3642⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24783 ok24783)
