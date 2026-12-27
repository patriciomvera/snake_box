import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def s28921 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3359083) (lf 155653) (lf 155653)) (node (lf 7046832169) (lf 9371909858729212428340) (lf 7046832169) (lf 7046832169)) (node (lf 14027432081) (lf 16846127166) (lf 14027432081) (lf 14027432081)) (node (lf 2056363) (lf 8559982887014198624278) (lf 2056363) (lf 2056363))) (node (node (lf 1646737) (lf 1144009971924451374) (lf 1646737) (lf 1646737)) (node (lf 3959840803) (lf 138552156323916) (lf 3959840803) (lf 3959840803)) (node (lf 119311441748167) (lf 693631311650439180) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056437) (lf 999883785980215322) (lf 2056437) (lf 2056437))) (node (node (lf 3556941843) (lf 1026938371845161046) (lf 3556941843) (lf 3556941843)) (node (lf 8338874188302428700867) (lf 1022439170599796748) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709890928845) (lf 7674512145478718750734) (lf 123709890928845) (lf 123709890928845)) (node (lf 17114783983) (lf 1044949469739221024) (lf 17114783983) (lf 17114783983))) (node (node (lf 6375563287) (lf 9371756731943835041836) (lf 6375563287) (lf 6375563287)) (node (lf 14698504387) (lf 1022424877887946778) (lf 14698504387) (lf 14698504387)) (node (lf 9003074085041039229124) (lf 6125012668180596998164) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3309873))) (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (node (lf 11745452195) (lf 1008908577555300406) (lf 11745452195) (lf 11745452195)) (node (lf 6107586579) (lf 124809335406672) (lf 6107586579) (lf 6107586579)) (node (lf 16175177933) (lf 8191093041535610290198) (lf 16175177933) (lf 16175177933))) (node (node (lf 13624369291) (lf 125353251864630) (lf 13624369291) (lf 13624369291)) (node (lf 34638441930791) (lf 9371972927815693402198) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076798002144061571222) (lf 972854491231813644) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389566565) (lf 90163174998048) (lf 8389566565) (lf 8389566565))) (node (node (lf 117657878806662) (lf 1035951068658057312) (lf 117657878806662) (lf 117657878806662)) (node (lf 8412634141899923931268) (lf 124809334865934) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8523604059) (lf 8559964868217642598414) (lf 8523604059) (lf 8523604059)) (node (lf 3326211) (lf 999889283538468900) (lf 3326211) (lf 3326211))) (node (node (lf 2617548835) (lf 125355869110316) (lf 2617548835) (lf 2617548835)) (node (lf 130306155323589) (lf 16844783648) (lf 130306155323589) (lf 130306155323589)) (node (lf 131407143297191) (lf 936830091722489876) (lf 131407143297191) (lf 131407143297191)) (lf 3162431))) (node (node (node (lf 1613957) (lf 783720902088310828) (lf 1613957) (lf 1613957)) (node (lf 15906218125) (lf 15301640246) (lf 15906218125) (lf 15906218125)) (node (lf 121510599237843) (lf 6051171644292049518604) (lf 121510599237843) (lf 121510599237843)) (node (lf 16175194343) (lf 999881586957074454) (lf 16175194343) (lf 16175194343))) (node (node (lf 11745239183) (lf 954875280114745420) (lf 11745239183) (lf 11745239183)) (node (lf 94905178124557991190806554) (lf 125359358771296) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123709622509721) (lf 936825693676109836) (lf 123709622509721) (lf 123709622509721)) (node (lf 8523800631) (lf 108856349163552) (lf 8523800631) (lf 8523800631))) (node (node (lf 1269787) (lf 15301910628) (lf 1269787) (lf 1269787)) (node (lf 5436416071) (lf 124809334915092) (lf 5436416071) (lf 5436416071)) (node (lf 1585320401457315872) (lf 120955808776206) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3326221) (lf 114354578505784) (lf 3326221) (lf 3326221))) (node (node (lf 99517413499043) (lf 8264979110216524578862) (lf 99517413499043) (lf 99517413499043)) (node (lf 14966989003) (lf 1022408385884373028) (lf 14966989003) (lf 14966989003)) (node (lf 128108608659657) (lf 999880487445331988) (lf 128108608659657) (lf 128108608659657)) (lf 3244369))) (node (node (node (lf 598021) (lf 918829990421299246) (lf 598021) (lf 598021)) (node (lf 130853629116558) (lf 9371954898024021098554) (lf 130853629116558) (lf 130853629116558)) (node (lf 9003002018649834406084) (lf 7674512144379207122956) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13577312605488510795824) (lf 84665616826394) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14026940557) (lf 1144026464464650316) (lf 14026940557) (lf 14026940557)) (node (lf 34638576148527) (lf 139654083887216) (lf 34638576148527) (lf 34638576148527)) (node (lf 122610379350171) (lf 8191237151226128269324) (lf 122610379350171) (lf 122610379350171)) (node (lf 2072701) (lf 14764458016) (lf 2072701) (lf 2072701))) (node (node (lf 2214764557) (lf 1135039056553410672) (lf 2214764557) (lf 2214764557)) (node (lf 14564335817) (lf 1022431474689376278) (lf 14564335817) (lf 14564335817)) (node (lf 1892579) (lf 990910674807488526) (lf 1892579) (lf 1892579)) (node (lf 3227941) (lf 7969885260326791331908) (lf 3227941) (lf 3227941))) (node (node (lf 127004935774371) (lf 9371972905825460846638) (lf 127004935774371) (lf 127004935774371)) (node (lf 1071971074081079438) (lf 1044959919260631078) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 811083) (lf 8560226080294565445652) (lf 811083) (lf 811083)) (lf 3490139)))) (node (node (node (node (lf 286727) (lf 3375473) (lf 286727) (lf 286727)) (node (lf 15637749925) (lf 125356405981236) (lf 15637749925) (lf 15637749925)) (node (lf 15101206673) (lf 1022425980218163268) (lf 15101206673) (lf 15101206673)) (node (lf 7584194661) (lf 82467130441750) (lf 7584194661) (lf 7584194661))) (node (node (lf 7379454317793767374980) (lf 1008905279020367879) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12148170899) (lf 123159530176596) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415303) (lf 7674539165976971395084) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056439) (lf 972862187813453850) (lf 2056439) (lf 2056439))) (node (node (lf 810731505810817156) (lf 14362386518) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 55531042086981) (lf 1130485979371716622) (lf 55531042086981) (lf 55531042086981)) (node (lf 1135030266232520908) (lf 5682272792713718054926) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 17114833137) (lf 122060555403296) (lf 17114833137) (lf 17114833137))) (node (node (lf 4228046863) (lf 1144008871808253996) (lf 4228046863) (lf 4228046863)) (node (lf 44535388872717) (lf 1022435873004388378) (lf 44535388872717) (lf 44535388872717)) (node (lf 9003074083391570215076) (lf 7305604288900155785236) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3408183))) (node (node (node (lf 1597579) (lf 3416479) (lf 1597579) (lf 1597579)) (node (lf 12550758539) (lf 13690830902) (lf 12550758539) (lf 12550758539)) (node (lf 14295916691) (lf 1044959922079203408) (lf 14295916691) (lf 14295916691)) (node (lf 15906676909) (lf 7674593214670058078230) (lf 15906676909) (lf 15906676909))) (node (node (lf 5167751181) (lf 139646432886791) (lf 5167751181) (lf 5167751181)) (node (lf 34638307581975) (lf 138552827412566) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777753) (lf 738667307924226060) (lf 1777753) (lf 1777753)) (node (lf 7852564533) (lf 891802890870751264) (lf 7852564533) (lf 7852564533))) (node (node (lf 3825410071) (lf 15033171975) (lf 3825410071) (lf 3825410071)) (node (lf 1630279) (lf 124804502126612) (lf 1630279) (lf 1630279)) (node (lf 15101321431) (lf 7969687072256372719630) (lf 15101321431) (lf 15101321431)) (node (lf 3514795) (lf 936839987327336486) (lf 3514795) (lf 3514795))) (node (node (lf 12013838499) (lf 139649520484396) (lf 12013838499) (lf 12013838499)) (node (lf 130306155323533) (lf 138001863180320) (lf 130306155323533) (lf 130306155323533)) (node (lf 8781695141208057757862) (lf 1044916484389994516) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3227973))) (node (node (node (lf 319495) (lf 918828887084204039) (lf 319495) (lf 319495)) (node (lf 34637904994343) (lf 16912449590) (lf 34637904994343) (lf 34637904994343)) (node (lf 121510330785941) (lf 639588117061419020) (lf 121510330785941) (lf 121510330785941)) (node (lf 1958119) (lf 7674737329858134196246) (lf 1958119) (lf 1958119))) (node (node (lf 1140973581) (lf 963882479503720524) (lf 1140973581) (lf 1140973581)) (node (lf 1126002723126591642) (lf 138553498501216) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1008925627905638552) (lf 1044912086343614476) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 17114783975) (lf 122052099309600) (lf 17114783975) (lf 17114783975))) (node (node (lf 6107389979) (lf 1144039658604183652) (lf 6107389979) (lf 6107389979)) (node (lf 5973286981) (lf 1044959918052671508) (lf 5973286981) (lf 5973286981)) (node (lf 15101321437) (lf 7305658328797149446158) (lf 15101321437) (lf 15101321437)) (node (lf 3195157) (lf 122060555403320) (lf 3195157) (lf 3195157))) (node (node (lf 6641602578041397330052) (lf 9298077843139431333934) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14027382927) (lf 1022424878559035428) (lf 14027382927) (lf 14027382927)) (node (lf 1080992019110461640) (lf 999880487445397524) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3424597))) (node (node (node (lf 79791760605869320014184452) (lf 963865986829303854) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 62125695672337) (lf 9372026955618059157562) (lf 62125695672337) (lf 62125695672337)) (node (lf 9003002017000365523092) (lf 8559955859918876213260) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507057856721) (lf 891797393312579610) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1812127763) (lf 1026937272199315540) (lf 1812127763) (lf 1812127763)) (node (lf 69823216705583) (lf 1022401787203895308) (lf 69823216705583) (lf 69823216705583)) (node (lf 122610245001371) (lf 8191291194421656813580) (lf 122610245001371) (lf 122610245001371)) (node (lf 208915598884972) (lf 936856480001851424) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 2214813719) (lf 16912449543) (lf 2214813719) (lf 2214813719)) (node (lf 5167996995) (lf 138003474464790) (lf 5167996995) (lf 5167996995)) (node (lf 57731139018789) (lf 8560289127390813863950) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211559) (lf 8560226106682844512324) (lf 3211559) (lf 3211559))) (node (node (lf 1035920284480454790) (lf 138550143057966) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1712209) (lf 124808529051696) (lf 1712209) (lf 1712209)) (node (lf 1958125) (lf 1044956069761974292) (lf 1958125) (lf 1958125)) (lf 3408225)))) (node (node (node (node (lf 548883) (lf 3482023) (lf 548883) (lf 548883)) (node (lf 3020251171) (lf 131953475846196) (lf 3020251171) (lf 3020251171)) (node (lf 132505178579089) (lf 1022439174357893188) (lf 132505178579089) (lf 132505178579089)) (node (lf 8389501029) (lf 936831191234117654) (lf 8389501029) (lf 8389501029))) (node (node (lf 9597722763) (lf 12080021509) (lf 9597722763) (lf 9597722763)) (node (lf 1482805) (lf 138552693194836) (lf 1482805) (lf 1482805)) (node (lf 122609976631447) (lf 8559982881516640485388) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056419) (lf 8191246166121964421146) (lf 2056419) (lf 2056419))) (node (node (lf 954862087250813060) (lf 1008926172358901850) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 97926681115943860034904068) (lf 137998239006734) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 53332690034775) (lf 675618013189423118) (lf 53332690034775) (lf 53332690034775)) (node (lf 2089185) (lf 747687702258040868) (lf 2089185) (lf 2089185))) (node (node (lf 10551960966120767406094) (lf 9298077842039919706156) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 12249124496039062568972) (lf 1022439171539320858) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 108203214782563847118798886) (lf 8191048004439824875540) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3277113))) (node (node (node (lf 7158066364012550996100) (lf 3539325) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068532859376786292772) (lf 1135023662652096566) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14698569923) (lf 1130525566756962392) (lf 14698569923) (lf 14698569923)) (node (lf 9298240007367613317292) (lf 999881586956959766) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 774698310208405636) (lf 981886979388424199) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11511025036863824265240) (lf 9298167939321234718810) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 12691792317210438565912) (lf 7305649320498383061004) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 16980549813) (lf 91262686642208) (lf 16980549813) (lf 16980549813))) (node (node (lf 5972893717) (lf 1144037459580928096) (lf 5972893717) (lf 5972893717)) (node (lf 14430052551) (lf 124804502257684) (lf 14430052551) (lf 14430052551)) (node (lf 17114587351) (lf 747675606019473422) (lf 17114587351) (lf 17114587351)) (node (lf 3227913) (lf 999920074696146982) (lf 3227913) (lf 3227913))) (node (node (lf 8338730055520019054755) (lf 9371756733043346669614) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 130306960629901) (lf 138002668584992) (lf 130306960629901) (lf 130306960629901)) (node (lf 57731273498697) (lf 7674584206371291693076) (lf 57731273498697) (lf 57731273498697)) (lf 3227975))) (node (node (node (lf 1368199) (lf 1026915279751708679) (lf 1368199) (lf 1368199)) (node (lf 91277957943850287122169894) (lf 116560715481146) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 121510599237781) (lf 8559928838321111941132) (lf 121510599237781) (lf 121510599237781)) (node (lf 1958063) (lf 990906277297782806) (lf 1958063) (lf 1958063))) (node (node (lf 2214731789) (lf 1035940073541779532) (lf 2214731789) (lf 2214731789)) (node (lf 12550840493) (lf 131956697071716) (lf 12550840493) (lf 12550840493)) (node (lf 1794139) (lf 882782497342472204) (lf 1794139) (lf 1794139)) (node (lf 1024123) (lf 118753161838624) (lf 1024123) (lf 1024123))) (node (node (lf 119857170497674) (lf 15435874311) (lf 119857170497674) (lf 119857170497674)) (node (lf 7047159881) (lf 137998775877654) (lf 7047159881) (lf 7047159881)) (node (lf 123709890961617) (lf 78069486780430) (lf 123709890961617) (lf 123709890961617)) (node (lf 3277079) (lf 972891874627551294) (lf 3277079) (lf 3277079))) (node (node (lf 1368103) (lf 117659421818926) (lf 1368103) (lf 1368103)) (node (lf 14966939847) (lf 1022439172210409508) (lf 14966939847) (lf 14966939847)) (node (lf 1080992019110232232) (lf 120956211675156) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3227993))) (node (node (node (lf 1384583) (lf 1080959577006932014) (lf 1384583) (lf 1384583)) (node (lf 11216124826914795094032) (lf 9371909871923351961676) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 52232775720983) (lf 6124994649384040972300) (lf 52232775720983) (lf 52232775720983)) (node (lf 974965) (lf 999883785980084250) (lf 974965) (lf 974965))) (node (node (lf 14161191059) (lf 14227767301) (lf 14161191059) (lf 14161191059)) (node (lf 8523341879) (lf 124803965452300) (lf 8523341879) (lf 8523341879)) (node (lf 9224362949183415074970) (lf 1044956069225103372) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2072813) (lf 1044942872669356064) (lf 2072813) (lf 2072813))) (node (node (lf 2214780943) (lf 17046683655) (lf 2214780943) (lf 2214780943)) (node (lf 6107521035) (lf 84669039378458) (lf 6107521035) (lf 6107521035)) (node (lf 134706081112293) (lf 675621312126959636) (lf 134706081112293) (lf 134706081112293)) (node (lf 3457325) (lf 990910678565584966) (lf 3457325) (lf 3457325))) (node (node (lf 2751782949) (lf 1008905279020384308) (lf 2751782949) (lf 2751782949)) (node (lf 12396644407632368042000) (lf 124807723647032) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1941675) (lf 693636809208578070) (lf 1941675) (lf 1941675)) (lf 3391845)))) (node (node (node (node (lf 1335429) (lf 3473779) (lf 1335429) (lf 1335429)) (node (lf 11745468587) (lf 918836583665713206) (lf 11745468587) (lf 11745468587)) (node (lf 5839167571) (lf 1022439174492110918) (lf 5839167571) (lf 5839167571)) (node (lf 8389500973) (lf 1044917583901622294) (lf 8389500973) (lf 8389500973))) (node (node (lf 10403045515) (lf 1144013269854748679) (lf 10403045515) (lf 10403045515)) (node (lf 12148170901) (lf 9371927891819419615318) (lf 12148170901) (lf 12148170901)) (node (lf 135804653068439) (lf 76969974956044) (lf 135804653068439) (lf 135804653068439)) (node (lf 1859763) (lf 8191327230915257237530) (lf 1859763) (lf 1859763))) (node (node (lf 118207768879251) (lf 14630821978) (lf 118207768879251) (lf 118207768879251)) (node (lf 117111747322053) (lf 124804099719182) (lf 117111747322053) (lf 117111747322053)) (node (lf 6510338135) (lf 7674521152677973508110) (lf 6510338135) (lf 6510338135)) (node (lf 1974497) (lf 90164114685988) (lf 1974497) (lf 1974497))) (node (node (lf 270361) (lf 9371909854331165917228) (lf 270361) (lf 270361)) (node (lf 121509793849541) (lf 124805710135328) (lf 121509793849541) (lf 121509793849541)) (node (lf 131407277777063) (lf 81367618813972) (lf 131407277777063) (lf 131407277777063)) (lf 3440955))) (node (node (node (lf 565253) (lf 3441023) (lf 565253) (lf 565253)) (node (lf 11611234445) (lf 14630469686) (lf 11611234445) (lf 11611234445)) (node (lf 48933972254741) (lf 127558584336488) (lf 48933972254741) (lf 48933972254741)) (node (lf 7584210991) (lf 999881586957025302) (lf 7584210991) (lf 7584210991))) (node (node (lf 1171471) (lf 1080966174210916410) (lf 1171471) (lf 1171471)) (node (lf 11585104751532957909034) (lf 131956025983066) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 123709622509781) (lf 747674508118507532) (lf 123709622509781) (lf 123709622509781)) (node (lf 1135041811574325428) (lf 1044926379994693664) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 10268893333) (lf 1080989263820882020) (lf 10268893333) (lf 10268893333)) (node (lf 15503909063) (lf 1022425976996937748) (lf 15503909063) (lf 15503909063)) (node (lf 53332690018337) (lf 882783596853854222) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178765) (lf 122052099424304) (lf 3178765) (lf 3178765))) (node (node (lf 88255274378863047984037892) (lf 981880382318624814) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8707854109071898132620) (lf 16846127136) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129454227497) (lf 81368021598228) (lf 62129454227497) (lf 62129454227497)) (lf 3440973))) (node (node (node (lf 598023) (lf 1144008872278605868) (lf 598023) (lf 598023)) (node (lf 96218677297294) (lf 8265123232001670463546) (lf 96218677297294) (lf 96218677297294)) (node (lf 134705007206597) (lf 666609713886167052) (lf 134705007206597) (lf 134705007206597)) (node (lf 62129722499121) (lf 999920073622405142) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5436088337) (lf 13690830853) (lf 5436088337) (lf 5436088337)) (node (lf 2072757) (lf 131956831289446) (lf 2072757) (lf 2072757)) (node (lf 12765696388194831515674) (lf 999876089398935564) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2072827) (lf 107756703432736) (lf 2072827) (lf 2072827))) (node (node (lf 981886983751221386) (lf 16107044869) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 15638012103) (lf 124804636540950) (lf 15638012103) (lf 15638012103)) (node (lf 1013431976714764496) (lf 972855590743687182) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3490079) (lf 999917870841004094) (lf 3490079) (lf 3490079))) (node (node (lf 88859811084653856798556166) (lf 119858445107246) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16040648847) (lf 124805710331942) (lf 16040648847) (lf 16040648847)) (node (lf 893003) (lf 990900779605344276) (lf 893003) (lf 893003)) (lf 3359067))) (node (node (node (lf 1384581) (lf 11678048302) (lf 1384581) (lf 1384581)) (node (lf 3959857203) (lf 8855464088253328293964) (lf 3959857203) (lf 3959857203)) (node (lf 52232641372183) (lf 8191029985643268849676) (lf 52232641372183) (lf 52232641372183)) (node (lf 974899) (lf 84666556481562) (lf 974899) (lf 974899))) (node (node (lf 12013756563) (lf 981902372551442439) (lf 12013756563) (lf 12013756563)) (node (lf 13356277955) (lf 1022431474018287628) (lf 13356277955) (lf 13356277955)) (node (lf 139103322218715) (lf 6124985643284297842702) (lf 139103322218715) (lf 139103322218715)) (node (lf 14093884496544902529086) (lf 1044943972181000224) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 6375612431) (lf 95669054717996) (lf 6375612431) (lf 6375612431)) (node (lf 13758980235) (lf 124804904910874) (lf 13758980235) (lf 13758980235)) (node (lf 134705812644005) (lf 990874391325884436) (lf 134705812644005) (lf 134705812644005)) (node (lf 3178801) (lf 1044956073788506192) (lf 3178801) (lf 3178801))) (node (node (lf 3288670245) (lf 102266661453876) (lf 3288670245) (lf 3288670245)) (node (lf 101553901350691461164236816) (lf 15235514424) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1958059) (lf 7674539171474529533974) (lf 1958059) (lf 1958059)) (lf 3359079))))) (node (node (node (node (node (lf 286725) (lf 3457387) (lf 286725) (lf 286725)) (node (lf 7046897705) (lf 119858847760436) (lf 7046897705) (lf 7046897705)) (node (lf 15101206729) (lf 124809468690494) (lf 15101206729) (lf 15101206729)) (node (lf 1663147) (lf 738672804677025814) (lf 1663147) (lf 1663147))) (node (node (lf 1384601) (lf 98964972421172) (lf 1384601) (lf 1384601)) (node (lf 3959840787) (lf 139651667968076) (lf 3959840787) (lf 3959840787)) (node (lf 122610110881991) (lf 693631312187310092) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007267) (lf 84666556547098) (lf 2007267) (lf 2007267))) (node (node (lf 5704687637) (lf 1035945571099918422) (lf 5704687637) (lf 5704687637)) (node (lf 1613893) (lf 1044959917515800588) (lf 1613893) (lf 1613893)) (node (lf 139103322218709) (lf 990873291411587086) (lf 139103322218709) (lf 139103322218709)) (node (lf 17114783967) (lf 120960775290912) (lf 17114783967) (lf 17114783967))) (node (node (lf 4228079631) (lf 963864884029079596) (lf 4228079631) (lf 4228079631)) (node (lf 14698504331) (lf 1022425977399590938) (lf 14698504331) (lf 14698504331)) (node (lf 9003074085041039229092) (lf 693635709696950292) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3326257))) (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (node (lf 12550791339) (lf 1026922976333217846) (lf 12550791339) (lf 12550791339)) (node (lf 14430150867) (lf 138003474939984) (lf 14430150867) (lf 14430150867)) (node (lf 16175177901) (lf 747680005676646422) (lf 16175177901) (lf 16175177901))) (node (node (lf 7453250302387237781643) (lf 131950321729590) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 34638441930775) (lf 126458199326806) (lf 34638441930775) (lf 34638441930775)) (node (lf 9076770979996205891734) (lf 120955674558476) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8389566549) (lf 90163711868960) (lf 8389566549) (lf 8389566549))) (node (node (lf 1253401) (lf 1080987064931844192) (lf 1253401) (lf 1253401)) (node (lf 8412670170696942895236) (lf 138003474399246) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8523604055) (lf 693632410088325134) (lf 8523604055) (lf 8523604055)) (node (lf 3416479) (lf 1044956070835716132) (lf 3416479) (lf 3416479))) (node (node (lf 3422871587) (lf 131952938975276) (lf 3422871587) (lf 3422871587)) (node (lf 114912724033677) (lf 15234220064) (lf 114912724033677) (lf 114912724033677)) (node (lf 135805189808295) (lf 972858889278324756) (lf 135805189808295) (lf 135805189808295)) (lf 3350935))) (node (node (node (lf 1105927) (lf 94566925910060) (lf 1105927) (lf 1105927)) (node (lf 1062944631225090188) (lf 15435874358) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311307530437) (lf 6124958620587021942796) (lf 119311307530437) (lf 119311307530437)) (node (lf 1974511) (lf 1044917583901868054) (lf 1974511) (lf 1974511))) (node (node (lf 11745222795) (lf 954875276826345479) (lf 11745222795) (lf 11745222795)) (node (lf 12550824107) (lf 9371972933313251541088) (lf 12550824107) (lf 12550824107)) (node (lf 123709622493337) (lf 972854491231944716) (lf 123709622493337) (lf 123709622493337)) (node (lf 7986798679) (lf 114354578391072) (lf 7986798679) (lf 7986798679))) (node (node (lf 483355) (lf 15301640199) (lf 483355) (lf 483355)) (node (lf 5973286983) (lf 138003474448404) (lf 5973286983) (lf 5973286983)) (node (lf 1585320401457250336) (lf 999877188910317582) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3162383) (lf 122052099424312) (lf 3162383) (lf 3162383))) (node (node (lf 125906229436579) (lf 8855274920576303972398) (lf 125906229436579) (lf 125906229436579)) (node (lf 14027415695) (lf 124805575999524) (lf 14027415695) (lf 14027415695)) (node (lf 128108608659625) (lf 1044916484390125588) (lf 128108608659625) (lf 128108608659625)) (lf 3260753))) (node (node (node (lf 598033) (lf 954858787440328750) (lf 598033) (lf 598033)) (node (lf 1071952929991475342) (lf 125356808634426) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8117540287063797563540) (lf 7969660049559096819724) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16175194345) (lf 84666153697306) (lf 16175194345) (lf 16175194345))) (node (node (lf 114358941237388) (lf 1144026463994478599) (lf 114358941237388) (lf 114358941237388)) (node (lf 4228341815) (lf 139654889193596) (lf 4228341815) (lf 4228341815)) (node (lf 121510733439131) (lf 990900779068473356) (lf 121510733439131) (lf 121510733439131)) (node (lf 1711436586065756268) (lf 122052099424288) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 156132798840852) (lf 1144046255673950320) (lf 156132798840852) (lf 156132798840852)) (node (lf 15638077641) (lf 972859989528608790) (lf 15638077641) (lf 15638077641)) (node (lf 1859779) (lf 8191327224318187470862) (lf 1859779) (lf 1859779)) (node (lf 3309861) (lf 990900782826569796) (lf 3309861) (lf 3309861))) (node (node (lf 127005338427555) (lf 9371981913024715604014) (lf 127005338427555) (lf 127005338427555)) (node (lf 1071978771065159822) (lf 15234170928) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 811051) (lf 990910675210141716) (lf 811051) (lf 811051)) (lf 3539291)))) (node (node (node (node (lf 548871) (lf 3408241) (lf 548871) (lf 548871)) (node (lf 127554691580068) (lf 9371972909123995729972) (lf 127554691580068) (lf 127554691580068)) (node (lf 16174948497) (lf 1022431477776384068) (lf 16174948497) (lf 16174948497)) (node (lf 8389533805) (lf 82467533094934) (lf 8389533805) (lf 8389533805))) (node (node (lf 1138699) (lf 1008905281637974068) (lf 1138699) (lf 1138699)) (node (lf 12550824099) (lf 125358553464916) (lf 12550824099) (lf 12550824099)) (node (lf 119311441649815) (lf 7969687071156861091852) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023651) (lf 120956614328346) (lf 2023651) (lf 2023651))) (node (node (lf 954846693886673028) (lf 14362402902) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 97926090784102505085681668) (lf 1022401787338113038) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1135028616763703500) (lf 675618011578810382) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 17114833121) (lf 127558113624096) (lf 17114833121) (lf 17114833121))) (node (node (lf 6375530511) (lf 102266124582956) (lf 6375530511) (lf 6375530511)) (node (lf 12249124497688531386436) (lf 1130522264061280282) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1892455) (lf 7674539170375017906196) (lf 1892455) (lf 1892455)) (lf 3424567))) (node (node (node (lf 1335443) (lf 3441021) (lf 1335443) (lf 1335443)) (node (lf 6862972516324592599178) (lf 1135019264605519926) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698602707) (lf 124809335472216) (lf 14698602707) (lf 14698602707)) (node (lf 16980484301) (lf 8191102048734865047574) (lf 16980484301) (lf 16980484301))) (node (node (lf 81000834017446539126980612) (lf 139647037456438) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 93696104730989123407757334) (lf 139652339056726) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332287348821) (lf 738667308461096972) (lf 53332287348821) (lf 53332287348821)) (node (lf 7852433461) (lf 936838887815544864) (lf 7852433461) (lf 7852433461))) (node (node (lf 5972893719) (lf 15033491552) (lf 5972893719) (lf 5972893719)) (node (lf 12027664485213765386246) (lf 137998641659924) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 14967070935) (lf 990876589946519566) (lf 14967070935) (lf 14967070935)) (node (lf 3383707) (lf 1044926379994841126) (lf 3383707) (lf 3383707))) (node (node (lf 11476983971) (lf 7896017207143898185774) (lf 11476983971) (lf 11476983971)) (node (lf 130306960629957) (lf 124807857881120) (lf 130306960629957) (lf 130306960629957)) (node (lf 9076870067985174806694) (lf 738671705970737172) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3342661))) (node (node (node (lf 581639) (lf 1008900880973791239) (lf 581639) (lf 581639)) (node (lf 26941189316623) (lf 17046683702) (lf 26941189316623) (lf 26941189316623)) (node (lf 117112149942421) (lf 7674485122781442850828) (lf 117112149942421) (lf 117112149942421)) (node (lf 16040911023) (lf 990900779739562006) (lf 16040911023) (lf 16040911023))) (node (node (lf 2214731791) (lf 981896877879017548) (lf 2214731791) (lf 2214731791)) (node (lf 1532085) (lf 139653010145376) (lf 1532085) (lf 1532085)) (node (lf 977398781112287384) (lf 76969975152652) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 17114783959) (lf 127550328537120) (lf 17114783959) (lf 17114783959))) (node (node (lf 120409073868947) (lf 1144039658738401380) (lf 120409073868947) (lf 120409073868947)) (node (lf 7047028805) (lf 1022401787874983958) (lf 7047028805) (lf 7047028805)) (node (lf 123710025179345) (lf 78069486714894) (lf 123710025179345) (lf 123710025179345)) (node (lf 3277077) (lf 127558113624120) (lf 3277077) (lf 3277077))) (node (node (lf 8412490009117514285188) (lf 7896161322331974303790) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 16040845521) (lf 1022425978070679588) (lf 16040845521) (lf 16040845521)) (node (lf 1080992019110461608) (lf 882786895388983316) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3490133))) (node (node (node (lf 1106053) (lf 981880385204600878) (lf 1106053) (lf 1106053)) (node (lf 11215841098488869093392) (lf 138550948364346) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9003002018649834291348) (lf 5682272791614206427148) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16175177937) (lf 936833390257373210) (lf 16175177937) (lf 16175177937))) (node (node (lf 10134659219) (lf 1035944471588290644) (lf 10134659219) (lf 10134659219)) (node (lf 8523341883) (lf 124803965255692) (lf 8523341883) (lf 8523341883)) (node (lf 9224371956933029675210) (lf 990910674673270796) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1711436586065756268) (lf 972885277557686304) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 2214813711) (lf 16912539772) (lf 2214813711) (lf 2214813711)) (node (lf 6107537483) (lf 1022439171270885398) (lf 6107537483) (lf 6107537483)) (node (lf 107598678076773038304280644) (lf 5682272796012252938260) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227943) (lf 8560262135479863541828) (lf 3227943) (lf 3227943))) (node (node (lf 1035923583082487942) (lf 139649654702126) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 62128917192781) (lf 15235514416) (lf 62128917192781) (lf 62128917192781)) (node (lf 1941731) (lf 8560289130689348747284) (lf 1941731) (lf 1941731)) (lf 3490145)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359091) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3959791659) (lf 9372026952319524274228) (lf 3959791659) (lf 3959791659)) (node (lf 132506252353681) (lf 1044959921273897028) (lf 132506252353681) (lf 132506252353681)) (node (lf 7315693645) (lf 972859988789952534) (lf 7315693645) (lf 7315693645))) (node (node (lf 10403029131) (lf 12080685108) (lf 10403029131) (lf 10403029131)) (node (lf 31339638464533) (lf 139652204838996) (lf 31339638464533) (lf 31339638464533)) (node (lf 118211661586583) (lf 747674506507845644) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056403) (lf 990906277566218266) (lf 2056403) (lf 2056403))) (node (node (lf 1237015) (lf 1080983764853276679) (lf 1237015) (lf 1237015)) (node (lf 117111747289283) (lf 1022407284896333838) (lf 117111747289283) (lf 117111747289283)) (node (lf 69825498701915) (lf 675618013592076302) (lf 69825498701915) (lf 69825498701915)) (node (lf 16980517089) (lf 90163711967268) (lf 16980517089) (lf 16980517089))) (node (node (lf 10551960982613844508694) (lf 116559775957036) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 12249124497688531337228) (lf 1130525562596212762) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 108203214782563297027211302) (lf 8559982885914686996500) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3309881))) (node (node (node (lf 106501) (lf 3359103) (lf 106501) (lf 106501)) (node (lf 11068532859376786292748) (lf 981902372551442486) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14698569875) (lf 1044959922616074328) (lf 14698569875) (lf 14698569875)) (node (lf 1957999) (lf 82467533291542) (lf 1957999) (lf 1957999))) (node (node (lf 918813498284261508) (lf 1008908580172857402) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1405154423445192728) (lf 9371954915616207143002) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 12691760790363645214744) (lf 7969732107153134878732) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 16443547861) (lf 91263223513120) (lf 16443547861) (lf 16443547861))) (node (node (lf 3825475609) (lf 1144037459110920199) (lf 3825475609) (lf 3825475609)) (node (lf 14430036163) (lf 124804502323220) (lf 14430036163) (lf 14430036163)) (node (lf 1144037465621479638) (lf 78068547059726) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3260681) (lf 14764408880) (lf 3260681) (lf 3260681))) (node (node (lf 1351717) (lf 837765192095285294) (lf 1351717) (lf 1351717)) (node (lf 8707854109071898132676) (lf 124809065988128) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129454243913) (lf 990882087907393556) (lf 62129454243913) (lf 62129454243913)) (lf 3260743))) (node (node (node (lf 1630343) (lf 1080958476085460999) (lf 1630343) (lf 1630343)) (node (lf 91277957943850287122137102) (lf 8043744288718243676218) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 134704738771141) (lf 666609712812425228) (lf 134704738771141) (lf 134704738771141)) (node (lf 1974385) (lf 8191291199919214952470) (lf 1974385) (lf 1974385))) (node (node (lf 3288473613) (lf 1080976069681348684) (lf 3288473613) (lf 3288473613)) (node (lf 16980074677) (lf 9372026978707803340900) (lf 16980074677) (lf 16980074677)) (node (lf 12765696389844703002698) (lf 936825693676224524) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1040507) (lf 14764408864) (lf 1040507) (lf 1040507))) (node (node (lf 119859250946194) (lf 15436144742) (lf 119859250946194) (lf 119859250946194)) (node (lf 13490512069) (lf 1022407285433204758) (lf 13490512069) (lf 13490512069)) (node (lf 15101305049) (lf 891790796243009550) (lf 15101305049) (lf 15101305049)) (node (lf 3326231) (lf 120960238354494) (lf 3326231) (lf 3326231))) (node (node (lf 30239724216359) (lf 9298122879135705120814) (lf 30239724216359) (lf 30239724216359)) (node (lf 13624729743) (lf 1044959919126413348) (lf 13624729743) (lf 13624729743)) (node (lf 1080992018976014504) (lf 999880487445446676) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3277145))) (node (node (node (lf 1646727) (lf 1080959577141149742) (lf 1646727) (lf 1646727)) (node (lf 11216124826914660876304) (lf 119860458373196) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 48934106488855) (lf 675616914080448524) (lf 48934106488855) (lf 48934106488855)) (node (lf 958547) (lf 1044919782924877850) (lf 958547) (lf 958547))) (node (node (lf 10403111059) (lf 14228168788) (lf 10403111059) (lf 10403111059)) (node (lf 8523341871) (lf 124803965501452) (lf 8523341871) (lf 8523341871)) (node (lf 9224371956382669815962) (lf 5534689832924518449166) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2072797) (lf 936857579513495584) (lf 2072797) (lf 2072797))) (node (node (lf 4228128791) (lf 17046757502) (lf 4228128791) (lf 4228128791)) (node (lf 1679563) (lf 124804904779802) (lf 1679563) (lf 1679563)) (node (lf 130307766132933) (lf 7305586274501646270484) (lf 130307766132933) (lf 130307766132933)) (node (lf 3522861) (lf 990910679236673616) (lf 3522861) (lf 3522861))) (node (node (lf 3288670247) (lf 12080037940) (lf 3288670247) (lf 3288670247)) (node (lf 12396716465226405969936) (lf 124807857881144) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1958115) (lf 693636809745448982) (lf 1958115) (lf 1958115)) (lf 3424613)))) (node (node (node (node (lf 1597573) (lf 3506547) (lf 1597573) (lf 1597573)) (node (lf 11611234467) (lf 954865381221548086) (lf 11611234467) (lf 11611234467)) (node (lf 6107603027) (lf 1044959921408114758) (lf 6107603027) (lf 6107603027)) (node (lf 7315497005) (lf 6125057705276382412822) (lf 7315497005) (lf 7315497005))) (node (node (lf 11476787339) (lf 102263507337270) (lf 11476787339) (lf 11476787339)) (node (lf 12148056213) (lf 123159664394326) (lf 12148056213) (lf 12148056213)) (node (lf 135804116066455) (lf 882782497342226444) (lf 135804116066455) (lf 135804116066455)) (node (lf 1728691) (lf 999920073890840602) (lf 1728691) (lf 1728691))) (node (node (lf 83573018345606) (lf 1144034160575987719) (lf 83573018345606) (lf 83573018345606)) (node (lf 125907840344261) (lf 1022424877082640398) (lf 125907840344261) (lf 125907840344261)) (node (lf 8523620447) (lf 7969669057857863204878) (lf 8523620447) (lf 8523620447)) (node (lf 139654890127584) (lf 936838887815708708) (lf 139654890127584) (lf 139654890127584))) (node (node (lf 270353) (lf 119858310889516) (lf 270353) (lf 270353)) (node (lf 112713566560397) (lf 15234105376) (lf 112713566560397) (lf 112713566560397)) (node (lf 135805324288199) (lf 81368021467156) (lf 135805324288199) (lf 135805324288199)) (lf 3473723))) (node (node (node (lf 1155205) (lf 3473791) (lf 1155205) (lf 1155205)) (node (lf 11611185293) (lf 1144034160575987766) (lf 11611185293) (lf 11611185293)) (node (lf 12544308436063486623812) (lf 1044959923018727518) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8523735143) (lf 936831191234363414) (lf 8523735143) (lf 8523735143))) (node (node (lf 9961448974183116652550) (lf 12483338298) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11585104751532957909018) (lf 138553095848026) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 119311441764553) (lf 990883186882166796) (lf 119311441764553) (lf 119311441764553)) (node (lf 2023543) (lf 3758489632) (lf 2023543) (lf 2023543))) (node (node (lf 14563877015) (lf 1080989262411497479) (lf 14563877015) (lf 14563877015)) (node (lf 8486466154191170060422) (lf 1022431474555158548) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 53332689952801) (lf 891790796242812942) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195149) (lf 120960238354480) (lf 3195149) (lf 3195149))) (node (node (lf 88255274414891845003001860) (lf 1008901980485500974) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8707854107422429315212) (lf 124809468690464) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13282160193960348811304) (lf 882786895388868628) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3457357))) (node (node (node (lf 139269) (lf 810743599364210734) (lf 139269) (lf 139269)) (node (lf 130853629149350) (lf 119859250413626) (lf 130853629149350) (lf 130853629149350)) (node (lf 121510330671253) (lf 666609714423037964) (lf 121510330671253) (lf 121510330671253)) (node (lf 62129454063665) (lf 8560289131788860375062) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5436219409) (lf 13691297868) (lf 5436219409) (lf 5436219409)) (node (lf 2072749) (lf 138553901154406) (lf 2072749) (lf 2072749)) (node (lf 104576584825607806998102042) (lf 1044912086343729164) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2089211) (lf 108856349278240) (lf 2089211) (lf 2089211))) (node (node (lf 2214813717) (lf 16107217008) (lf 2214813717) (lf 2214813717)) (node (lf 14027399365) (lf 124804636590102) (lf 14027399365) (lf 14027399365)) (node (lf 827491) (lf 120955809021966) (lf 827491) (lf 827491)) (node (lf 3522847) (lf 1044953867785797694) (lf 3522847) (lf 3522847))) (node (node (lf 88859811120682653817520134) (lf 123156980039726) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16040845455) (lf 1022424878693253158) (lf 16040845455) (lf 16040845455)) (node (lf 892971) (lf 8191246162823429537812) (lf 892971) (lf 892971)) (lf 3391835))) (node (node (node (lf 1646725) (lf 1144009971319816197) (lf 1646725) (lf 1646725)) (node (lf 3959873587) (lf 125358016593996) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151126) (lf 8559964867118130970636) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 679987) (lf 936833390257504282) (lf 679987) (lf 679987))) (node (node (lf 14161240211) (lf 981902375571374166) (lf 14161240211) (lf 14161240211)) (node (lf 13624713411) (lf 1022435872064864268) (lf 13624713411) (lf 13624713411)) (node (lf 121510733455565) (lf 666610813934665742) (lf 121510733455565) (lf 121510733455565)) (node (lf 14093884496544902398014) (lf 972891874627551264) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 6375858209) (lf 9297942734051098345516) (lf 6375858209) (lf 6375858209)) (node (lf 1663171) (lf 124804904976410) (lf 1663171) (lf 1663171)) (node (lf 128108474179749) (lf 8191029990041315360788) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211569) (lf 999920078051590232) (lf 3211569) (lf 3211569))) (node (node (lf 3825541157) (lf 112162266251316) (lf 3825541157) (lf 3825541157)) (node (lf 14027432137) (lf 127558583386168) (lf 14027432137) (lf 14027432137)) (node (lf 1859787) (lf 7969687076654419230742) (lf 1859787) (lf 1859787)) (lf 3424615))))) (node (node (node (node (node (lf 548869) (lf 3539307) (lf 548869) (lf 548869)) (node (lf 11342766245) (lf 123157382692916) (lf 11342766245) (lf 11342766245)) (node (lf 16174948553) (lf 138003608223806) (lf 16174948553) (lf 16174948553)) (node (lf 9224444023323630321834) (lf 747680004065984534) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1646745) (lf 918833288956182580) (lf 1646745) (lf 1646745)) (node (lf 12550840499) (lf 117661971955796) (lf 12550840499) (lf 12550840499)) (node (lf 135804653084887) (lf 693631312589963276) (lf 135804653084887) (lf 135804653084887)) (node (lf 2007251) (lf 120956614279194) (lf 2007251) (lf 2007251))) (node (node (lf 83418980840614172431630340) (lf 1080981567373705302) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 55530236715075) (lf 1022398488803180558) (lf 55530236715075) (lf 55530236715075)) (node (lf 139103053717709) (lf 8191020979543525720078) (lf 139103053717709) (lf 139103053717709)) (node (lf 17114718431) (lf 999917870841004064) (lf 17114718431) (lf 17114718431))) (node (node (lf 6375563279) (lf 11543167020) (lf 6375563279) (lf 6375563279)) (node (lf 1679437) (lf 1022431474957811738) (lf 1679437) (lf 1679437)) (node (lf 8707908163813707907236) (lf 693635710233821204) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3375413))) (node (node (node (lf 1204363) (lf 3375485) (lf 1204363) (lf 1204363)) (node (lf 11745452171) (lf 12482723894) (lf 11745452171) (lf 11745452171)) (node (lf 14698586323) (lf 1022439175163199568) (lf 14698586323) (lf 14698586323)) (node (lf 16980484325) (lf 7231871356900223533078) (lf 16980484325) (lf 16980484325))) (node (node (lf 1155085) (lf 1089590) (lf 1155085) (lf 1155085)) (node (lf 31339772698647) (lf 131955757547606) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061472918) (lf 999876089398689804) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389566517) (lf 90164114522144) (lf 8389566517) (lf 8389566517))) (node (node (lf 1677910037) (lf 15033171973) (lf 1677910037) (lf 1677910037)) (node (lf 8412670172895966150788) (lf 1130525561790906382) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123710025195735) (lf 6125012664882062114830) (lf 123710025195735) (lf 123710025195735)) (node (lf 3449251) (lf 91263223595046) (lf 3449251) (lf 3449251))) (node (node (lf 11208532131) (lf 9372026947921477763116) (lf 11208532131) (lf 11208532131)) (node (lf 130306960662733) (lf 16844832800) (lf 130306960662733) (lf 130306960662733)) (node (lf 9076870068535266394310) (lf 120956211429396) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3547567))) (node (node (node (lf 122887) (lf 837764097616855084) (lf 122887) (lf 122887)) (node (lf 1433647) (lf 16107044918) (lf 1433647) (lf 1433647)) (node (lf 119311307530389) (lf 639588116121894924) (lf 119311307530389) (lf 119311307530389)) (node (lf 16175194287) (lf 7674728322658879438870) (lf 16175194287) (lf 16175194287))) (node (node (lf 783705509597364358) (lf 954875280248963148) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12550824091) (lf 126458870415456) (lf 12550824091) (lf 12550824091)) (node (lf 1008925627905638600) (lf 120955674689548) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 7986798647) (lf 118753161773088) (lf 7986798647) (lf 7986798647))) (node (node (lf 745499) (lf 15301927012) (lf 745499) (lf 745499)) (node (lf 7047028807) (lf 1022439171136667668) (lf 7047028807) (lf 7047028807)) (node (lf 123710025212121) (lf 1044913185855111182) (lf 123710025212121) (lf 123710025212121)) (node (lf 3244303) (lf 120960238354488) (lf 3244303) (lf 3244303))) (node (node (lf 99517413531813) (lf 102266258800686) (lf 99517413531813) (lf 99517413531813)) (node (lf 14966988999) (lf 124805576065060) (lf 14966988999) (lf 14966988999)) (node (lf 132506789404873) (lf 972858889278521364) (lf 132506789404873) (lf 132506789404873)) (lf 3293521))) (node (node (node (lf 598041) (lf 963865986695086126) (lf 598041) (lf 598041)) (node (lf 62125695688749) (lf 126456320278586) (lf 62125695688749) (lf 62125695688749)) (node (lf 9003002018649834406036) (lf 990873291277369356) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16175194321) (lf 84666556350490) (lf 16175194321) (lf 16175194321))) (node (node (lf 1204243) (lf 963886877550231636) (lf 1204243) (lf 1204243)) (node (lf 69823216705591) (lf 1022398488668962828) (lf 69823216705591) (lf 69823216705591)) (node (lf 121510733373595) (lf 8191246158425383026700) (lf 121510733373595) (lf 121510733373595)) (node (lf 1711436586065756268) (lf 127550328651808) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 156132798840844) (lf 16912449541) (lf 156132798840844) (lf 156132798840844)) (node (lf 15638143177) (lf 1022435872735952918) (lf 15638143177) (lf 15638143177)) (node (lf 1859747) (lf 999920073085534222) (lf 1859747) (lf 1859747)) (node (lf 3326245) (lf 8560181070686570725444) (lf 3326245) (lf 3326245))) (node (node (lf 783718705347707014) (lf 131953073193006) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1071978771065127054) (lf 15234220080) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 614443) (lf 8191327227616722354196) (lf 614443) (lf 614443)) (lf 3318163)))) (node (node (node (node (lf 286731) (lf 3441009) (lf 286731) (lf 286731)) (node (lf 1400875) (lf 126455917625396) (lf 1400875) (lf 1400875)) (node (lf 132506252353741) (lf 1022435875822960708) (lf 132506252353741) (lf 132506252353741)) (node (lf 7584194637) (lf 882787994900365334) (lf 7584194637) (lf 7584194637))) (node (node (lf 1006739467) (lf 1026919680013271092) (lf 1006739467) (lf 1006739467)) (node (lf 12550824083) (lf 126458065109076) (lf 12550824083) (lf 12550824083)) (node (lf 135804250415255) (lf 990876589812301836) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023635) (lf 999883785980330010) (lf 2023635) (lf 2023635))) (node (node (lf 7822230218758660702340) (lf 1135024762902249558) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 97926681079912863791333380) (lf 1130488178395004942) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1135030266232471756) (lf 6124994650483552600078) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 2089213) (lf 1044957166320730144) (lf 2089213) (lf 2089213))) (node (node (lf 6375858199) (lf 9371783753541599313964) (lf 6375858199) (lf 6375858199)) (node (lf 12248998395249496195084) (lf 124809334964250) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 57731273252903) (lf 7969687075554907602964) (lf 57731273252903) (lf 57731273252903)) (lf 3178809))) (node (node (node (lf 1597587) (lf 3473789) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 1144026463994478646) (lf 1417261) (lf 1417261)) (node (lf 14430134467) (lf 999917871176597592) (lf 14430134467) (lf 14430134467)) (node (lf 16980484269) (lf 82467130572822) (lf 16980484269) (lf 16980484269))) (node (node (lf 112711552835723) (lf 918836587491065914) (lf 112711552835723) (lf 112711552835723)) (node (lf 93696104730988573316399126) (lf 9372081014206750490710) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12691792317210438565960) (lf 738667308863750156) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 16980549861) (lf 120957285204000) (lf 16980549861) (lf 16980549861))) (node (node (lf 2214797333) (lf 1135030259721961479) (lf 2214797333) (lf 2214797333)) (node (lf 12027736542807803314182) (lf 1022407285298987028) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 140202699612375) (lf 8191048001141289992206) (lf 140202699612375) (lf 140202699612375)) (node (lf 3178761) (lf 936839987327385638) (lf 3178761) (lf 3178761))) (node (node (lf 12013854883) (lf 98967723868206) (lf 12013854883) (lf 12013854883)) (node (lf 121509793800333) (lf 138001997414432) (lf 121509793800333) (lf 121509793800333)) (node (lf 1908841) (lf 738671706507608084) (lf 1908841) (lf 1908841)) (lf 3162439))) (node (node (node (lf 1171591) (lf 1008900883591462956) (lf 1171591) (lf 1171591)) (node (lf 34637904994319) (lf 112162668904506) (lf 34637904994319) (lf 34637904994319)) (node (lf 121510599237829) (lf 990869992742436876) (lf 121510599237829) (lf 121510599237829)) (node (lf 2089199) (lf 8191246163922941165590) (lf 2089199) (lf 2089199))) (node (node (lf 3288473615) (lf 1008918475777507404) (lf 3288473615) (lf 3288473615)) (node (lf 1532077) (lf 9372081019704308629600) (lf 1532077) (lf 1532077)) (node (lf 1008925627905540248) (lf 120955674755084) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16577781975) (lf 4161208352) (lf 16577781975) (lf 16577781975))) (node (node (lf 120409073868939) (lf 15435874309) (lf 120409073868939) (lf 120409073868939)) (node (lf 5973352521) (lf 1130488178931875862) (lf 5973352521) (lf 5973352521)) (node (lf 15101321433) (lf 936826793187737614) (lf 15101321433) (lf 15101321433)) (node (lf 3293461) (lf 1044957166320730168) (lf 3293461) (lf 3293461))) (node (node (lf 8412526037914533249156) (lf 116559910174766) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14966988943) (lf 1022431475628900388) (lf 14966988943) (lf 14966988943)) (node (lf 8855486620552901755048) (lf 936830091722735636) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3424599))) (node (node (node (lf 1187975) (lf 1008901983103090734) (lf 1187975) (lf 1187975)) (node (lf 11216124826914795126824) (lf 139650460008506) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1761367) (lf 675616912067182604) (lf 1761367) (lf 1761367)) (node (lf 16175145169) (lf 972862187813208090) (lf 16175145169) (lf 16175145169))) (node (node (lf 10403094675) (lf 1080980467727859796) (lf 10403094675) (lf 10403094675)) (node (lf 4228309039) (lf 1022407284762116108) (lf 4228309039) (lf 4228309039)) (node (lf 9224371956933029675162) (lf 8191327223218675843084) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 208915598835820) (lf 120959432949792) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 4228128795) (lf 17046683653) (lf 4228128795) (lf 4228128795)) (node (lf 5167996939) (lf 1130525562327777302) (lf 5167996939) (lf 5167996939)) (node (lf 107598678076773038304280612) (lf 675621310113693716) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309863) (lf 990906280519008326) (lf 3309863) (lf 3309863))) (node (node (lf 1035923583015338118) (lf 9372080992216517935150) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 62127843418129) (lf 124809468690480) (lf 62127843418129) (lf 62127843418129)) (node (lf 2056429) (lf 693636808134836246) (lf 2056429) (lf 2056429)) (lf 3514795)))) (node (node (node (node (lf 1138821) (lf 3391859) (lf 1138821) (lf 1138821)) (node (lf 3020251147) (lf 138550545711156) (lf 3020251147) (lf 3020251147)) (node (lf 8855446076609772716176) (lf 1022435875957178438) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 7315693613) (lf 120956345647126) (lf 7315693613) (lf 7315693613))) (node (node (lf 11476770955) (lf 12080021511) (lf 11476770955) (lf 11476770955)) (node (lf 11363716796102272647188) (lf 8265123247394833252438) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 135804653068487) (lf 76969035431948) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056371) (lf 8191291202118238208026) (lf 2056371) (lf 2056371))) (node (node (lf 5838921751) (lf 1080983766396960858) (lf 5838921751) (lf 5838921751)) (node (lf 125907840311491) (lf 1022408384407977998) (lf 125907840311491) (lf 125907840311491)) (node (lf 6510338139) (lf 7231799294908138962958) (lf 6510338139) (lf 6510338139)) (node (lf 2072817) (lf 120957285302308) (lf 2072817) (lf 2072817))) (node (node (lf 10551960982613844475918) (lf 117659287601196) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 121510062301387) (lf 1044959918455324698) (lf 121510062301387) (lf 121510062301387)) (node (lf 135805726957799) (lf 747678904554356756) (lf 135805726957799) (lf 135805726957799)) (lf 3359035))) (node (node (node (lf 172037) (lf 3383707) (lf 172037) (lf 172037)) (node (lf 11068532857727317475340) (lf 14362001462) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1744981) (lf 124809469722718) (lf 1744981) (lf 1744981)) (node (lf 7584211047) (lf 936831191234314262) (lf 7584211047) (lf 7584211047))) (node (node (lf 918828891447050372) (lf 1026922978548154426) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1405154423310975000) (lf 125358956118106) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 12691792317210438467608) (lf 990882087370522636) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16443547829) (lf 91263626166304) (lf 16443547829) (lf 16443547829))) (node (node (lf 5972959257) (lf 1144037459715145824) (lf 5972959257) (lf 5972959257)) (node (lf 15503777987) (lf 124804502372372) (lf 15503777987) (lf 15503777987)) (node (lf 1843297) (lf 78069083930638) (lf 1843297) (lf 1843297)) (node (lf 3293449) (lf 127550328602672) (lf 3293449) (lf 3293449))) (node (node (lf 55528894341157) (lf 918829986595913774) (lf 55528894341157) (lf 55528894341157)) (node (lf 8117504253868195217548) (lf 138003205521440) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129454243881) (lf 747678906165018644) (lf 62129454243881) (lf 62129454243881)) (lf 3342663))) (node (node (node (lf 139271) (lf 11543814188) (lf 139271) (lf 139271)) (node (lf 91277957943849737030778894) (lf 117660227125306) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 119311307415701) (lf 6051198665889813790732) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129856716849) (lf 8191327228716233981974) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5435957261) (lf 1080976068271767559) (lf 5435957261) (lf 5435957261)) (node (lf 16980074669) (lf 138553766936676) (lf 16980074669) (lf 16980074669)) (node (lf 12765696389844703002650) (lf 972854491232059404) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1007707) (lf 122052099375136) (lf 1007707) (lf 1007707))) (node (node (lf 119859250946186) (lf 1135033558995271782) (lf 119859250946186) (lf 119859250946186)) (node (lf 14027399367) (lf 1022408384944848918) (lf 14027399367) (lf 14027399367)) (node (lf 15101305041) (lf 999877188910514190) (lf 15101305041) (lf 15101305041)) (node (lf 3490077) (lf 999913472794427454) (lf 3490077) (lf 3490077))) (node (node (lf 56628540203047) (lf 9371909855430677545006) (lf 56628540203047) (lf 56628540203047)) (node (lf 14966939791) (lf 124805710217254) (lf 14966939791) (lf 14966939791)) (node (lf 909421) (lf 1044916484390240276) (lf 909421) (lf 909421)) (lf 3293529))) (node (node (node (lf 1187973) (lf 11677319173) (lf 1187973) (lf 1187973)) (node (lf 1466419) (lf 123158993305676) (lf 1466419) (lf 1466419)) (node (lf 52232641470535) (lf 7674521151578461880332) (lf 52232641470535) (lf 52232641470535)) (node (lf 958515) (lf 747682204699901978) (lf 958515) (lf 958515))) (node (node (lf 12013723795) (lf 14227767303) (lf 12013723795) (lf 12013723795)) (node (lf 11732696719070832541742) (lf 1022424876948422668) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 123709890978005) (lf 666610812324053006) (lf 123709890978005) (lf 123709890978005)) (node (lf 2089087) (lf 120959567183904) (lf 2089087) (lf 2089087))) (node (node (lf 6375612439) (lf 1144052852743716988) (lf 6375612439) (lf 6375612439)) (node (lf 13758980291) (lf 137999044313114) (lf 13758980291) (lf 13758980291)) (node (lf 130307766132901) (lf 7674521155976508391444) (lf 130307766132901) (lf 130307766132901)) (node (lf 3440943) (lf 8560262142076933308496) (lf 3440943) (lf 3440943))) (node (node (lf 3825541159) (lf 1135006070465806388) (lf 3825541159) (lf 3825541159)) (node (lf 12396716473473078755344) (lf 124808529051704) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 2056431) (lf 693636810148102166) (lf 2056431) (lf 2056431)) (lf 3457381)))) (node (node (node (node (lf 1138823) (lf 3252619) (lf 1138823) (lf 1138823)) (node (lf 12550774955) (lf 963872580610506806) (lf 12550774955) (lf 12550774955)) (node (lf 6107619411) (lf 1022435876628267088) (lf 6107619411) (lf 6107619411)) (node (lf 16175177957) (lf 738672805482364950) (lf 16175177957) (lf 16175177957))) (node (node (lf 13624270987) (lf 119855693643830) (lf 13624270987) (lf 13624270987)) (node (lf 134702322458773) (lf 9371954913417183887446) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002144061571270) (lf 891789696731185164) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9224480056518695862450) (lf 1044956070164627482) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 963853893275631750) (lf 1026943867054456839) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 125908377247941) (lf 1022431474152505358) (lf 125908377247941) (lf 125908377247941)) (node (lf 69825364451415) (lf 990874390923231246) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162371) (lf 120957285367844) (lf 3162371) (lf 3162371))) (node (node (lf 794657) (lf 123156845821996) (lf 794657) (lf 794657)) (node (lf 121509793849485) (lf 16844718112) (lf 121509793849485) (lf 121509793849485)) (node (lf 135805324288167) (lf 882786895388737556) (lf 135805324288167) (lf 135805324288167)) (lf 3506491))) (node (node (node (lf 1220741) (lf 3506559) (lf 1220741) (lf 1220741)) (node (lf 15906218149) (lf 15033172022) (lf 15906218149) (lf 15906218149)) (node (lf 12544308434414017740820) (lf 5534662810227242549260) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7449927727) (lf 972859988790198294) (lf 7449927727) (lf 7449927727))) (node (node (lf 96216999387275) (lf 1144016568860000314) (lf 96216999387275) (lf 96216999387275)) (node (lf 11585104751532957843482) (lf 139652607492186) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 119311441764505) (lf 76969975087116) (lf 119311441764505) (lf 119311441764505)) (node (lf 8523800679) (lf 4161142816) (lf 8523800679) (lf 8523800679))) (node (node (lf 14563877013) (lf 1080989263955099748) (lf 14563877013) (lf 14563877013)) (node (lf 1646665) (lf 1130517865612050452) (lf 1646665) (lf 1646665)) (node (lf 53332287299617) (lf 936826793187606542) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244301) (lf 999913472794427440) (lf 3244301) (lf 3244301))) (node (node (lf 88255274414894044227608580) (lf 11677384750) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8707854109071898083468) (lf 138003608223776) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13282160193960214593576) (lf 936830091722620948) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3490125))) (node (node (node (lf 204805) (lf 95666437537838) (lf 204805) (lf 204805)) (node (lf 1071952929991475342) (lf 9371927876426256826426) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 134705007206549) (lf 666609714825691148) (lf 134705007206549) (lf 134705007206549)) (node (lf 13577312605488510992464) (lf 738675003700281370) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9731956877) (lf 1135019265209892940) (lf 9731956877) (lf 9731956877)) (node (lf 16980025517) (lf 139653412798566) (lf 16980025517) (lf 16980025517)) (node (lf 122610379350227) (lf 7674728317161321299980) (lf 122610379350227) (lf 122610379350227)) (node (lf 2056411) (lf 114354578505760) (lf 2056411) (lf 2056411))) (node (node (lf 2214813709) (lf 16107044871) (lf 2214813709) (lf 2214813709)) (node (lf 14564270277) (lf 1022424877619511318) (lf 14564270277) (lf 14564270277)) (node (lf 843875) (lf 999877188910563342) (lf 843875) (lf 843875)) (node (lf 3178789) (lf 122060555403326) (lf 3178789) (lf 3178789))) (node (node (lf 88859811120685952419553286) (lf 9371954891426951331886) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1071978771065159878) (lf 1022425978204897318) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 909387) (lf 990906277163565076) (lf 909387) (lf 909387)) (lf 3440987))) (node (node (node (lf 1253521) (lf 1144009971790233646) (lf 1253521) (lf 1253521)) (node (lf 3691405347) (lf 126457528238156) (lf 3691405347) (lf 3691405347)) (node (lf 103367511432038389123694614) (lf 693631310576697356) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 111830139851395718072385586) (lf 972862187813339162) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7748434236364146507923) (lf 1008923970718318597) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 14161584323) (lf 124809334849548) (lf 14161584323) (lf 14161584323)) (node (lf 139103053766869) (lf 666610814337318926) (lf 139103053766869) (lf 139103053766869)) (node (lf 14093884496544365527102) (lf 120960238354464) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1812127759) (lf 9371729710346070769708) (lf 1812127759) (lf 1812127759)) (node (lf 1794251) (lf 124804905025562) (lf 1794251) (lf 1794251)) (node (lf 134706081079461) (lf 8559964871516177481748) (lf 134706081079461) (lf 134706081079461)) (node (lf 3244337) (lf 1044956074325377112) (lf 3244337) (lf 3244337))) (node (node (lf 7046766629) (lf 116560312827956) (lf 7046766629) (lf 7046766629)) (node (lf 15101206733) (lf 124807723647038) (lf 15101206733) (lf 15101206733)) (node (lf 1859755) (lf 990876590483390486) (lf 1859755) (lf 1859755)) (lf 3457383))))) (node (node (node (node (node (lf 90119) (lf 3285391) (lf 90119) (lf 90119)) (node (lf 15637749927) (lf 9371954894725486215220) (lf 15637749927) (lf 15637749927)) (node (lf 16175079633) (lf 127558583386174) (lf 16175079633) (lf 16175079633)) (node (lf 1941613) (lf 82466593570838) (lf 1941613) (lf 1941613))) (node (node (lf 1646761) (lf 954862085975212084) (lf 1646761) (lf 1646761)) (node (lf 12148170915) (lf 119860995244116) (lf 12148170915) (lf 12148170915)) (node (lf 122610110881943) (lf 7305604284502109274124) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007219) (lf 936833390257618970) (lf 2007219) (lf 2007219))) (node (node (lf 117110136283283) (lf 14362001413) (lf 117110136283283) (lf 117110136283283)) (node (lf 55530505183301) (lf 1022399588314824718) (lf 55530505183301) (lf 55530505183301)) (node (lf 1135030266232520916) (lf 8559955861018387841038) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1148555360443678942) (lf 1044953867785797664) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 6375858203) (lf 1135001672419295276) (lf 6375858203) (lf 6375858203)) (node (lf 42336231399437) (lf 1130517866014703642) (lf 42336231399437) (lf 42336231399437)) (node (lf 9003056068993060733092) (lf 693635710636474388) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3522869))) (node (node (node (lf 1335435) (lf 3391869) (lf 1335435) (lf 1335435)) (node (lf 12550758563) (lf 963882476215304246) (lf 12550758563) (lf 12550758563)) (node (lf 14295916739) (lf 1130525566220091472) (lf 14295916739) (lf 14295916739)) (node (lf 15906676941) (lf 7305658333195195957270) (lf 15906676941) (lf 15906676941))) (node (node (lf 5167521805) (lf 442375) (lf 5167521805) (lf 5167521805)) (node (lf 34638307680279) (lf 9298239994716249522262) (lf 34638307680279) (lf 34638307680279)) (node (lf 9076798001593970114710) (lf 1044912086343483404) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852564565) (lf 882795691481792544) (lf 7852564565) (lf 7852564565))) (node (node (lf 2214797335) (lf 15033475168) (lf 2214797335) (lf 2214797335)) (node (lf 8412670172896167501956) (lf 1022401787740766228) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15101321435) (lf 693632412101591054) (lf 15101321435) (lf 15101321435)) (node (lf 3482023) (lf 1044926379994775590) (lf 3482023) (lf 3482023))) (node (node (lf 11476967587) (lf 138550008840236) (lf 11476967587) (lf 11476967587)) (node (lf 121510062301325) (lf 124807723647008) (lf 121510062301325) (lf 121510062301325)) (node (lf 9076870068535266394278) (lf 999880487445200916) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3195205))) (node (node (node (lf 188423) (lf 918828890909671468) (lf 188423) (lf 188423)) (node (lf 34637904994347) (lf 1144046255204073526) (lf 34637904994347) (lf 34637904994347)) (node (lf 121510330785989) (lf 639588116658765836) (lf 121510330785989) (lf 121510330785989)) (node (lf 17114718439) (lf 8191237156723686408214) (lf 17114718439) (lf 17114718439))) (node (node (lf 1187857) (lf 963882479369502796) (lf 1187857) (lf 1187857)) (node (lf 12550758555) (lf 131956428636256) (lf 12550758555) (lf 12550758555)) (node (lf 8265118743802991411352) (lf 999876089398820876) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 7986667575) (lf 14764343328) (lf 7986667575) (lf 7986667575))) (node (node (lf 6107389979) (lf 1135032459483644004) (lf 6107389979) (lf 6107389979)) (node (lf 5436416069) (lf 1130525562193559572) (lf 5436416069) (lf 5436416069)) (node (lf 123710025212113) (lf 7305649321597894688782) (lf 123710025212113) (lf 123710025212113)) (node (lf 3178773) (lf 120960775290936) (lf 3178773) (lf 3178773))) (node (node (lf 125906229502117) (lf 9371783754641110941742) (lf 125906229502117) (lf 125906229502117)) (node (lf 16040730823) (lf 124805576114212) (lf 16040730823) (lf 16040730823)) (node (lf 132506789404841) (lf 120956211626004) (lf 132506789404841) (lf 132506789404841)) (lf 3342673))) (node (node (node (lf 598057) (lf 963865983540641799) (lf 598057) (lf 598057)) (node (lf 62125695672361) (lf 131953878499386) (lf 62125695672361) (lf 62125695672361)) (node (lf 9002984002601856041108) (lf 8191020978444014092300) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16175177961) (lf 882790193923620890) (lf 16175177961) (lf 16175177961))) (node (node (lf 1543675923) (lf 1008922873824018516) (lf 1543675923) (lf 1543675923)) (node (lf 4228341807) (lf 1022399588180606988) (lf 4228341807) (lf 4228341807)) (node (lf 122610245066907) (lf 990906276626694156) (lf 122610245066907) (lf 122610245066907)) (node (lf 208915598884980) (lf 891820483057057824) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 156132396138508) (lf 16912523388) (lf 156132396138508) (lf 156132396138508)) (node (lf 1663051) (lf 124809334931478) (lf 1663051) (lf 1663051)) (node (lf 1876069) (lf 1044956069359321102) (lf 1876069) (lf 1876069)) (node (lf 3162407) (lf 7969930296323065118788) (lf 3162407) (lf 3162407))) (node (node (lf 8486285992611741450374) (lf 9372026949020989390894) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1071978770662473870) (lf 124807723647024) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 109412288176133264657432618) (lf 999920073488187412) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3375457)))) (node (node (node (node (lf 548875) (lf 3457393) (lf 548875) (lf 548875)) (node (lf 3154485291) (lf 9371981916323250487348) (lf 3154485291) (lf 3154485291)) (node (lf 123709085556881) (lf 124809335308356) (lf 123709085556881) (lf 123709085556881)) (node (lf 7584194605) (lf 891795194289324054) (lf 7584194605) (lf 7584194605))) (node (node (lf 1812045835) (lf 1080962875541815348) (lf 1812045835) (lf 1812045835)) (node (lf 837768498751226002) (lf 131955623329876) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 122609976631495) (lf 8191048000041778364428) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023603) (lf 1044919782925123610) (lf 2023603) (lf 2023603))) (node (node (lf 954862087049461892) (lf 1144031962157006934) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 97926681115941660810297348) (lf 124804099473422) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1826911) (lf 675618012652552206) (lf 1826911) (lf 1826911)) (node (lf 2089201) (lf 747687701855387684) (lf 2089201) (lf 2089201))) (node (node (lf 6375858191) (lf 112161729380396) (lf 6375858191) (lf 6375858191)) (node (lf 12249124497688531386380) (lf 138003474497562) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 108203214782563847118798918) (lf 990876590349172756) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3227961))) (node (node (node (lf 1597603) (lf 3506557) (lf 1597603) (lf 1597603)) (node (lf 26941055082509) (lf 14227767350) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134419) (lf 1022439175700070488) (lf 14430134419) (lf 14430134419)) (node (lf 15906480301) (lf 82467533226006) (lf 15906480301) (lf 15906480301))) (node (node (lf 112711552868493) (lf 954865384510095418) (lf 112711552868493) (lf 112711552868493)) (node (lf 31339772813353) (lf 123159932829786) (lf 31339772813353) (lf 31339772813353)) (node (lf 103971162662587912732344344) (lf 7231862344203410636812) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16980549845) (lf 999889283538255904) (lf 16980549845) (lf 16980549845))) (node (node (lf 3825410069) (lf 1135030260460388448) (lf 3825410069) (lf 3825410069)) (node (lf 98531217821732469624815622) (lf 1022408384810631188) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 17114587355) (lf 738668406630514702) (lf 17114587355) (lf 17114587355)) (node (lf 3211529) (lf 8191246172719034187814) (lf 3211529) (lf 3211529))) (node (node (lf 12013887651) (lf 9297969756748374245422) (lf 12013887651) (lf 12013887651)) (node (lf 130305886822541) (lf 124808529051680) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129454243941) (lf 7231862348601457147924) (lf 62129454243941) (lf 62129454243941)) (lf 3211591))) (node (node (node (lf 1237127) (lf 1026915281966759980) (lf 1237127) (lf 1237127)) (node (lf 61027123601455) (lf 9371864826031473524794) (lf 61027123601455) (lf 61027123601455)) (node (lf 134705007239381) (lf 8190993956846249820172) (lf 134705007239381) (lf 134705007239381)) (node (lf 17114718383) (lf 7969930271034297679894) (lf 17114718383) (lf 17114718383))) (node (node (lf 5435957263) (lf 1026932874152804428) (lf 5435957263) (lf 5435957263)) (node (lf 2072763) (lf 126459138850916) (lf 2072763) (lf 2072763)) (node (lf 1008925627771322520) (lf 999876089398886412) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 139654554501334) (lf 114354578456608) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 102264984453258) (lf 15436128358) (lf 102264984453258) (lf 102264984453258)) (node (lf 7047094345) (lf 124804636344342) (lf 7047094345) (lf 7047094345)) (node (lf 15101321425) (lf 999877188910448654) (lf 15101321425) (lf 15101321425)) (node (lf 3162391) (lf 999907975236206654) (lf 3162391) (lf 3162391))) (node (node (lf 8412526040113556504708) (lf 9298113871936450363438) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16040730767) (lf 124809335046180) (lf 16040730767) (lf 16040730767)) (node (lf 1049465172316979368) (lf 972858889278570516) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3490135))) (node (node (node (lf 1253511) (lf 1026916381478387758) (lf 1253511) (lf 1253511)) (node (lf 91882494582086001678942224) (lf 117661435084876) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 52232775721031) (lf 6051207673089068548108) (lf 52232775721031) (lf 52232775721031)) (node (lf 1085498367919587536) (lf 120956614082586) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12013707411) (lf 1080980467862077524) (lf 12013707411) (lf 12013707411)) (node (lf 69823216672815) (lf 124803965386764) (lf 69823216672815) (lf 69823216672815)) (node (lf 9224371956933029609626) (lf 999920072951316492) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2072821) (lf 999906875724562464) (lf 2072821) (lf 2072821))) (node (node (lf 6375612443) (lf 17046741118) (lf 6375612443) (lf 6375612443)) (node (lf 6107521091) (lf 1044959918186889238) (lf 6107521091) (lf 6107521091)) (node (lf 107598678076771388835266596) (lf 675621311724306452) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3440941) (lf 8560226107782356140102) (lf 3440941) (lf 3440941))) (node (node (lf 1384489) (lf 981883680853508148) (lf 1384489) (lf 1384489)) (node (lf 12396716473473078755400) (lf 15234220088) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1941707) (lf 6125012669280108625942) (lf 1941707) (lf 1941707)) (lf 3375461)))) (node (node (node (node (lf 1204357) (lf 3424627) (lf 1204357) (lf 1204357)) (node (lf 3959808043) (lf 139650057355316) (lf 3959808043) (lf 3959808043)) (node (lf 1728595) (lf 124809335324742) (lf 1728595) (lf 1728595)) (node (lf 8389501005) (lf 999881586956828694) (lf 8389501005) (lf 8389501005))) (node (node (lf 13624254603) (lf 12080701492) (lf 13624254603) (lf 13624254603)) (node (lf 12148170917) (lf 119861129461846) (lf 12148170917) (lf 12148170917)) (node (lf 122609976533143) (lf 76969572302860) (lf 122609976533143) (lf 122609976533143)) (node (lf 1859795) (lf 990910675612794906) (lf 1859795) (lf 1859795))) (node (node (lf 84023517546404981246148614) (lf 14630469637) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 125908377182403) (lf 124804099604494) (lf 125908377182403) (lf 125908377182403)) (node (lf 69825498701911) (lf 7305586271203111387150) (lf 69825498701911) (lf 69825498701911)) (node (lf 2072801) (lf 1044925280483147812) (lf 2072801) (lf 2072801))) (node (node (lf 10551960982613441822734) (lf 9298122878036193493036) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 114912724082829) (lf 124805575901216) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407277777095) (lf 81367081943060) (lf 131407277777095) (lf 131407277777095)) (lf 3391803))) (node (node (node (lf 303109) (lf 3408255) (lf 303109) (lf 303109)) (node (lf 11611234469) (lf 1135024762163740726) (lf 11611234469) (lf 11611234469)) (node (lf 64327403610181) (lf 138003609256030) (lf 64327403610181) (lf 64327403610181)) (node (lf 8523751535) (lf 120956345843734) (lf 8523751535) (lf 8523751535))) (node (node (lf 918828891648401540) (lf 1080966174076698682) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1531963) (lf 126458467762266) (lf 1531963) (lf 1531963)) (node (lf 12691792317210304249880) (lf 8191093036038052151308) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 16443416757) (lf 120957419438112) (lf 16443416757) (lf 16443416757))) (node (node (lf 5973155865) (lf 1035953267681312868) (lf 5973155865) (lf 5973155865)) (node (lf 127008023044291) (lf 1022424877485293588) (lf 127008023044291) (lf 127008023044291)) (node (lf 53332690018385) (lf 78069486583822) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326217) (lf 14764458032) (lf 3326217) (lf 3326217))) (node (node (lf 88253503491431971867082756) (lf 954858784151748654) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8707800064226900869260) (lf 15235514400) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129454227529) (lf 990883187419037716) (lf 62129454227529) (lf 62129454227529)) (lf 3375437))) (node (node (node (lf 204807) (lf 1135001673023848492) (lf 204807) (lf 204807)) (node (lf 96218744414351) (lf 9371909862027747311674) (lf 96218744414351) (lf 96218744414351)) (node (lf 134704738771093) (lf 6124985642184786214924) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129722695729) (lf 8560262110191096102934) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3288604689) (lf 1080976069815566412) (lf 3288604689) (lf 3288604689)) (node (lf 1482925) (lf 139653278580836) (lf 1482925) (lf 1482925)) (node (lf 12765696389844702937114) (lf 120955674804236) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1007675) (lf 127550328602656) (lf 1007675) (lf 1007675))) (node (node (lf 981886983751221386) (lf 1144040758250029158) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 14564270279) (lf 124804636475414) (lf 14564270279) (lf 14564270279)) (node (lf 15101272273) (lf 936826793187852302) (lf 15101272273) (lf 15101272273)) (node (lf 3359007) (lf 120960775290942) (lf 3359007) (lf 3359007))) (node (node (lf 88858040197222780681601030) (lf 8855419035764380090414) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14966907023) (lf 124805710282790) (lf 14966907023) (lf 14966907023)) (node (lf 893027) (lf 7674728321559367811092) (lf 893027) (lf 893027)) (lf 3342681))) (node (node (node (lf 1253509) (lf 11678031918) (lf 1253509) (lf 1253509)) (node (lf 3691421747) (lf 9371954907919625748556) (lf 3691421747) (lf 3691421747)) (node (lf 47834326425623) (lf 990874390789013516) (lf 47834326425623) (lf 47834326425623)) (node (lf 974931) (lf 8191102050933888303130) (lf 974931) (lf 974931))) (node (node (lf 14161207443) (lf 1135023663390621780) (lf 14161207443) (lf 14161207443)) (node (lf 4765294659) (lf 1022425976460066828) (lf 4765294659) (lf 4765294659)) (node (lf 123709890977997) (lf 6051198666989325418510) (lf 123709890977997) (lf 123709890977997)) (node (lf 14093884496544902529118) (lf 999907975236206624) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 4228128783) (lf 783720896786710572) (lf 4228128783) (lf 4228128783)) (node (lf 14698520779) (lf 1022407285701640218) (lf 14698520779) (lf 14698520779)) (node (lf 134705812644037) (lf 7969669061156398088212) (lf 134705812644037) (lf 134705812644037)) (node (lf 3457327) (lf 999920077514719312) (lf 3457327) (lf 3457327))) (node (node (lf 7046766631) (lf 8043618184630142189620) (lf 7046766631) (lf 7046766631)) (node (lf 12396716473473078722576) (lf 124809065988152) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1958091) (lf 7305604289999667413014) (lf 1958091) (lf 1958091)) (lf 3506533)))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 1204359) (lf 1204359)) (node (lf 11611234443) (lf 981886979388424246) (lf 11611234443) (lf 11611234443)) (node (lf 6107586627) (lf 1130522267685158992) (lf 6107586627) (lf 6107586627)) (node (lf 16980517101) (lf 738672806421889046) (lf 16980517101) (lf 16980517101))) (node (node (lf 11476885643) (lf 123154362794038) (lf 11476885643) (lf 11476885643)) (node (lf 1098977826827436180) (lf 125358687682646) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8191327264458147414166) (lf 936825693675978764) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2007157) (lf 8560289133987883630618) (lf 2007157) (lf 2007157))) (node (node (lf 117657945956486) (lf 1035951066443415559) (lf 117657945956486) (lf 117657945956486)) (node (lf 7822338331541218279556) (lf 1022435872199081998) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6376087639) (lf 8191029986742780477454) (lf 6376087639) (lf 6376087639)) (node (lf 3227907) (lf 1044925280483213348) (lf 3227907) (lf 3227907))) (node (node (lf 1335331) (lf 9371954890327439704108) (lf 1335331) (lf 1335331)) (node (lf 121510062301381) (lf 15234170912) (lf 121510062301381) (lf 121510062301381)) (node (lf 128108608413863) (lf 891794094777696276) (lf 128108608413863) (lf 128108608413863)) (lf 3522875))) (node (node (node (lf 1351813) (lf 3539327) (lf 1351813) (lf 1351813)) (node (lf 130303739076749) (lf 1144037459110920246) (lf 130303739076749) (lf 130303739076749)) (node (lf 12544308436063486509076) (lf 639588115048153100) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8523735087) (lf 120956345892886) (lf 8523735087) (lf 8523735087))) (node (node (lf 9731956875) (lf 1144016568389681159) (lf 9731956875) (lf 9731956875)) (node (lf 11585104749883086422042) (lf 9372081016405773746266) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123709622509769) (lf 882782497342357516) (lf 123709622509769) (lf 123709622509769)) (node (lf 8523800663) (lf 107756703318048) (lf 8523800663) (lf 8523800663))) (node (node (lf 118757524684948) (lf 15301640197) (lf 118757524684948) (lf 118757524684948)) (node (lf 4899528773) (lf 1022435872601735188) (lf 4899528773) (lf 4899528773)) (node (lf 1585320401457315920) (lf 972855590743441422) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3293453) (lf 120960775290928) (lf 3293453) (lf 3293453))) (node (node (lf 125905424130211) (lf 1135002771930923054) (lf 125905424130211) (lf 125905424130211)) (node (lf 14027415751) (lf 127558583386144) (lf 14027415751) (lf 14027415751)) (node (lf 132506789404901) (lf 120956211560468) (lf 132506789404901) (lf 132506789404901)) (lf 3211601))) (node (node (node (lf 335877) (lf 837765197128482862) (lf 335877) (lf 335877)) (node (lf 130853629149326) (lf 123157785346106) (lf 130853629149326) (lf 130853629149326)) (node (lf 134704470204565) (lf 7231790286609372577804) (lf 134704470204565) (lf 134704470204565)) (node (lf 13577312605488510992432) (lf 747682203089240090) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14026940559) (lf 1135019265344110668) (lf 14026940559) (lf 14026940559)) (node (lf 138550948823212) (lf 138554572243056) (lf 138550948823212) (lf 138550948823212)) (node (lf 122610379350219) (lf 990899679556829196) (lf 122610379350219) (lf 122610379350219)) (node (lf 2056379) (lf 118753161887776) (lf 2056379) (lf 2056379))) (node (node (lf 1812111373) (lf 16107233392) (lf 1812111373) (lf 1812111373)) (node (lf 15638012101) (lf 1022425977131155478) (lf 15638012101) (lf 15638012101)) (node (lf 1876195) (lf 990906276760911886) (lf 1876195) (lf 1876195)) (node (lf 3195173) (lf 1044957166320730174) (lf 3195173) (lf 3195173))) (node (node (lf 96218610196643) (lf 125356003328046) (lf 96218610196643) (lf 96218610196643)) (node (lf 999913480043151502) (lf 124809335062566) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 909355) (lf 8191291198819703324692) (lf 909355) (lf 909355)) (lf 3473755))) (node (node (node (lf 1384593) (lf 1144009971319816199) (lf 1384593) (lf 1384593)) (node (lf 3691405331) (lf 131955086458956) (lf 3691405331) (lf 3691405331)) (node (lf 122610110882003) (lf 6125012663782550487052) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023669) (lf 120956614213658) (lf 2023669) (lf 2023669))) (node (node (lf 1220629) (lf 1008923973335646294) (lf 1220629) (lf 1220629)) (node (lf 14161600707) (lf 138003474382860) (lf 14161600707) (lf 14161600707)) (node (lf 139103053766861) (lf 7305577264003856629774) (lf 139103053766861) (lf 139103053766861)) (node (lf 115457101795695841518534718) (lf 999913472794427424) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 4228079639) (lf 98967589650476) (lf 4228079639) (lf 4228079639)) (node (lf 1663115) (lf 137999044558874) (lf 1663115) (lf 1663115)) (node (lf 134705543946405) (lf 693635708623208468) (lf 134705543946405) (lf 134705543946405)) (lf 3260721)) (node (node (lf 3825606697) (lf 117659824472116) (lf 3825606697) (lf 3825606697)) (node (lf 16174948557) (lf 124807857881150) (lf 16174948557) (lf 16174948557)) (node (lf 2056395) (lf 8191048005539336503318) (lf 2056395) (lf 2056395)) (lf 3309929))))))
set_option maxRecDepth 524288 in
private def p28921 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1af480a89f303aa0bbc12944a5894a1b7c82c82c90a4627fc369850f112e224c290851b140628140a6814b085613ac7d6903109f227f43028a150d46181c37588250e561fe42c983e707ba101c2048a11018a078412d45939126225c8188329067228342ae86bd0c76164c0e889f320aa096c4d644a586fa1484501449f894a1a3424f50638c7e1b4c36082ef0df1416634d852313fe0a34145868f0a1e225c44990590a42146c5018a05029a00c41999003094e130408d50618c86181282fc37f06f600c2371c6d30dc61c9c82ec6d30d7a18ec37c505b8aba164a82ac1d103aa415450650598dbe3e4628785210a46280c7c889fea0af1584324905586721b342d5503586e640d2829c6e70dd21a8c30b89fd0a0227ea376c6a30dd9414639386e8a09f081c1028582a09b15842b281e690031cac40085e6a09702a466c47e18e521f82824c8290fb5411e1c19045870200c21bac37906ea00c27dfcfbf0fb5410e0168150a0830a34018503b8b5e164281cc6770ded40c62b18565006140463158627142a40ec50447bb90221eea392d0310ded07863928a0d0ac2078481c8223044e410480886bb0d7e169419c89fea02307448085041912e081c0f2503da07a40fe17889f2a07b18dc36990310df140e60f086df0ac240e431b86d3059e285437489f3104a1b04178872b10661be281dc6a10dc940e6303860d0c0a0dcc4fd50378cbe209c414880a9e33080c0fe8f18a06b18bc7f9503386d61b4c41b87230fb620cc39588250dc619cc2694f8d8c6e1fee36986f88e4b1af42c586370da607840e88897112640cc13a868f0d321a6c7c681ad051a4074041808713e6046c111825f05e2030c01887fb0e4a20e437c47fb86f615743c587fb055a16442c981150b5e0ca44ff8a090602129c25183170a52133a819c6bd0dbe074480882c90282074435e90110aba18dc36986df03c20b3c1668a1512fe182c3748825105e1cac39487f910661d542c886f90dee16bc0bd852114120594501855f01520df44fd86270c09404631b86d3041a0874111897f135a099417990110df140962af86ad0c4a160a80ec1ad03d91dde111825e83c3193450b81e10ca21dd64d685db85de27ca0f0c5e90be61ddc103820503c228542ed864d142e40c436886330df21b9c393d0191065176e34f86a10b0628220f0c1e1112e192432881ec83c3078438a8a1083c31ddc0ef89ad13e61c9c0f08a0d0d8a0814103901d1412156c31981d10bb640942c88775103e1fea393c2e10e4d409631981d110120b6c4bf4809841e09941284777a0664092393c2cf13f1176e2d685af203a2822129c55d0c6617dc37c8833107220ec39587250e4e20243fd87770b26094412983290bb602e41ef83e90cc140ce12288970c9207aa818c6c113e540be37f9011a0220942816c5e70fbe2044401502b8daa134c33986e6a05309ec15c50278276046a812c6511359408e30590218da21b8a80ec5f30bd2407280fc42b09d51bde36986f6a03b1ab42c1501b8fb2406641a8824a02f20443bb501584ca404e166897ea0231ddc408883aa01f079432581e8a01b0acc034900b8f221cce4038732a01300fc10281a50399401e21584eca00b03c4077869ca0071a3c34d849c88ff11fc242869ca003400475d82031d9540060ff82011dad3ffe7ff8f07069e3bea7ffc351069a3c027fec59f06b23f927fac1a503953bce76d83451dc93bc67fa8ef1068e3c02773cee706820cfc7744ee79de60d1c7734ffb8c4e18842e64bab97560d045d74ff99ff23be419f8ef09ff30d141a58ee69fef06ac1154ff5869e0d2c7744ff38dbe08743024ff18c923fbe1b986049fcb01447f24fed81da04227f5c1ff05613fa610c862f1fcf0ddc3024fe583d200bc19d448f892a123c34e4fe38cda10527f0c05306b202227efc5610db61b2434e4fdd847602c601d80b08ebf208c3af4fd980a23f627edc20500a206940f44fd983d2006404447ad90421eb27ebc72b1fab20943754fd38da21e543ce872b0e5220943f08fd189aa135c3398fcf8bb21baa7e6c2bf0cf613623b7c1b50edd3f2e36986c105e21bfa2ebc5d70dd62094395879510260ae42f1867c8baf175c2ed867d05723f2640b881f0f313eb621284f51f331b742938fac8f731b4c1758fb91f3e1bfa3b7c3090d4e02a42ad856f0fe61c943b787b91f3217941c84fc7906a1e527e2c6d304f61b041608f9f0df13f0e7d9853e9f8320d43f34fbf8e4620da7bfcf7f09e51e5e36987970f3a1c8c39488370fc21bdc2ee84d69f33186c7cc4f958ab61aa430a8f948b03157c2c04fbd8dba0ddc2784fbb8dba3e427dcc6d305d6050c7dbc21305793ed60a482c09f673e1c3f34fb1822a064a7d7c6dd085614ac7d6c37d09d53eae36e842b0a560df42794fa9838e3e9e2af831d0b113e9635286190dc93e6e3698f9a9f47146c7d0c6d302863e6e7cd872b104a1b9c33886750df60aec7cfc8371f3b20a43cb4f9b8da61e5441982bb0cf21bea7ccc0a904693e5e13c82b89f2b06d42b74f9386be17422eac6d30fb21f6c3958723104a20dc37185d50ded3e461be842b09e53e3e13d82be9f1b0a2c0f44f8b8daa106c2694f898daa052415e4f87906a20ca7c2c14509ad3e0e05481649f0313c47bfc431086600c22e5c4fd09d517262e480870b95) (ReplayFast.packedGroup 6 0x207c3c54817903e205c33e474390421d0a39dc8230e751d7e3af872ea0233e743c44fcf896e1cce03487330fa53f367e687308fa31f447e6c81d0f813f063a28761903a1d827c4c949129602220aac0df0111054e0aa802502a53e16322825e941b04a409b847a93e73e2c3518fce8f3f0af43cf84da935b07e40db446b86fa407a231c4630d0a11aa419c19d0a85200e146828b06e91e7e3cf87a50fc51ff636b82e520c91f667e087d88f9b1b1c809472b903e1f322e5c4250b951c2e36b81471f9918b63d2879e8c3f20443fe44c58dae0b9481444178dae09ec17182b883c3078450b84c513f2105c501862d1422188c30f897f142a084c3858825106a1e541758f888c5b078450b86d30c0e26b44198835104a1cac4d68833106a20945068a090ab620ec408880303c2285c31b8417140613144fc86d30c0e0dac2f3821312fe18b44f94a0d83c2285c26289f90c4a27ce3858a14935b078481e8a168e5740444fd44178de2105a2ebc42b13fd105e0f08a17098a27e430385ef0bda17ac2f48a150e1620b440887f50bae25fc31486230c5e2824508871b13f6156c3508637082e27fc215852509d613d44fe83090ad616b42d78a0d0d9a0ce42d245d783c2285c26289f90e16209441a85d68df320cc3ca86d30df219e415c45d78f2a078450b84c51f7227e220bc825106a20cc0f08a1704a71afc29186f683c313241298a030a5e07844fc8253140627cc36b827b05c61cac20b842b084a27fc4fe86c70d46175a395c6d70bde17b427981410e160aec252cfc71049094e25281e113f21c3450a870b104a20d43ec882b103e205c36b825313f6189c504855b0d421cac287853113fe052420e84d48e571b5c2f685e90e0e1aec36589f313fe09ec20e867c84a707844fc870d142a1c2c41288350fb20dac129470b8dae181c3744709883a144426942538dae052428a84d683c326b450181450be226b450181e10a6227fc20e85ef0e12285436882530c0e13543ec8835104a1ba2384c4c5142e1c243858a048e131bcc4d68a030e121b5412986070c56187c31689fb142225fc1b583eb01520e3c3db872b0fb23e12384c4c5142e078436f87050e121814508855f0ac2282450685c90b5e30e280ac8290fd11c8e36f864f0e4526b60f084c50a5e285a391c60509d20e0c1c090410591131681f84c50fb61c8c41b86d304a6419a262c253059e285426286070da61ba441287258e5620cc2edd03f0bb51bf635e863b0ded176e3699066898b176c4d682230dbe131437e869905911bf636984c52102280c12986df0bb626b411186fd09a619cc1678a15112e224c37388250e5620cc3928633202a1812820c28b208142061678a150bb626b411186d30dbe422439288330e562094840508b8bf61a5c278472584a61c92844c633210f0df43025013822a0ab2262c141059e28542ed89ad04461b4c0f082530dbe225c4499039140613a40a6814b20621814319864b141a1af42629012a0733f4481c46fd86ce1bae32886048bb71b4c129863f0bb61bf41678a150da6209c375508587fe0f8237ec723106e1bf2841c3730765420637486e70c2e1a8c4fd89fd20ff0ddc21284fb09e141f639980689f031b7c301822704523e023c7c81d0f1d41b610485d0a0c31f543c9c7e50f25416620e847aa0a7167c2e74fd58c6e3f52822d02b0ded3d7631b86f69e93200c2f348958c4622461be90608e53191412d42678dbe1a6c145828d208a13ca0f0c6df112e224c8368a031e920784164869b05160a3482384f283c341b4501905903c213e450a86d120a620bc3948755104a1cac41984f713f615542a98253112622544488141029a1c4438c82cd142e28444bf80b50c6e02a47e58167194a331c6678ced19d204b406c8267069a40327a4d06d14061b7c44b88930c06089c11482c71efd3cc6218803083c3416412987110e32285c50881e11e623d747a482a113e541ee35189fca0f31c8c413506d828a41b2815c6d5106620dc3958723104a1f6c81585d90dd141de1118604a0eb1b7c111864f0e0e1a3c16450738e22285a838c31d07653f5636a8fd11faa40e2836c6d520b2094c8368a151fa21c4438c8a17142240e430586371fab1f6437b872b0ce23f52837c8350fb140e636a84d709aa177481c506d8e2e41661679058a0d71c3450b50698da61bf2833d06513e53fce3218ff2a0cb1b0437d4fd18da220cc41b872b0e4620943ed8fd0a0b3281450a819d0da22814129889511221bac76a8ec9105e41643f5c7290fd541660ff85430a82036c1a68137201701a480582b4a0ab03cc0a8505181e60482375c2cd0dd54056164828b051a417a7c8c6f50e35388e357846489931c3450a44c58c32414437b4429898a02142644427884e10a401846eb92fe186437442538dd6285c129851b1409094e3758a1704a608a411382230c0617e428786df112e224c29085231f22280c4ff814b00620ccc1f383dd08120312375c2530bf21b7c7118a030a1e1c1c36586eb13fd388e1298223135a08a411386030bf2143c36f889711263dfc0a587070d961b244f9812113fe28340f6811505da075471146eb8a221292129c6eb13fe094c50b851909491bae1298a170c9a094c50b86cb0a1e164e36f8706894b1c4450242538a1e1b4c25286490c8619445068a11135a)) (q (ReplayFast.packedGroup 6 0xf82814c3092051439e04c80c4a12f097c130822103d13d6e3c0872e9e0f425c26b4e579e0e395c0b98f5aa1cb39a42398e6ca16b189c85a50e3a00a0422870c0d721bf1cbc3c082709f6b184c7da5029a0523dfa86ec6192041436e21284fb063a11823ecc19d028a1f6241ad04920f220d286cc11721af1d3c39050d58d661602869c501063a108c25c86b308c141c61fe83730c4e140483850d18c4e41c2867c0f3029d43361fe837307b9432e27d90c9884a13aa863c19d1f051f6626a87d90a81431630b9020a183189c35990b5863a1602833c21720cd42ce30b903b212f406c8105067a042419625282bca07b120c266503b883a40ce1b584d2a05f13dc275502988761f243ee501981e6046a809c14506d6135a7e2c72f0f0209ca7dbc42b09d53ed6184856a87bf17dc1ef4f8f85f20cea7c5c44d09953dfe1b58f8a9e931b4481e472384461c8a3cfc6d70f3d3656369902e813b013404e4b098abe42ca4f9c01d202526b658490288e170dac38548358da227ca414c6dd1efd208e305903290431b5c7da481f85ca3f1240ec6d3218116462ae859090371b4c85a48198dae3652409c55d20cd20463119096901f1b4c80c48098dae3eda384c6d50e11201e01b89ac900b18e440447f98da6419215ec6d7057915ae2ad856a8b1f15742c741b9806e06e20ddc037037506de01b81b6861b00e4186430b80720c2a187c039061d02ae01980aa822f011c08b4105806a041205dc0450175076602481d883b701240ed41d78092075a188c039062106f601b81bc83bb01240ee47f18dae3e3a196c04b06590cbe025832e8657012c19546fb8da61bea3f6c8290fe11cd641a87348f8720d43fc4757906a1d5a3bfc8070efd1ece40387c28f63201c3d9471f903a1c7a3d4c81d0f511dae40e876a8f4b20743d847878f4a1e1a3b9c7a50ee51d6e3d2875a8f9f1fb43e747cb8fda1f2a3dec7ed0f791d663f687588eab1fb43aa47ff90223d223f9c811101d1f2640f87c88f57207c3f947a38f461eaa3ebc7a30fad1f1e3d187c68f6b1e8c3da47e58fca1ffa3c0c7e50f011db63f2876c8ec71f943b147a790461e9a38ec8210e391e8641087a08ecf20843b3467d903619f239bc8190cf91cd6409867c8bcf20142f340698e6e01a2397c73500d11cb639780688e431cb403440138e42004a38fc71f00251f6e31a855d20751bfe29082eb02920aec33d86d3057a179433c85df0dfe20dc41487db09b50ae636b82b885831b5c16042bb8dae0aea15fc6d7057d1ba636886e88dff1b4c37f44d78daa135a26dc6d509b5134e36a84d289ab1b5426a44d98daa13622b6c55b0ad915be2ad856e8edf186c3b75027809e409a840c561210142b61ff90ac88d71b7423550c384323e1280ec0512039403e028900ea09f157c8275051809e4142803c6dd200d3fd61028ff49ffb081c7fe4fed807a3fb20f2c05103c9079e02881e683d301440f441ed80a207b219dc05306751c1e36d870683d701440f541cb807e072a277c6dd09dd13b636e84ec85931b7c16444f38dba13ca275c6dd09d513c636e84f08b971b742e540b5807602d2059c03b016506c62b281b08603158c180410f807a043a085c03d0215042601e81088b5715842d5411d809e0472090c04f0241047e027811e818b013406240b7807602da086c03d0219046e027811a822300f408845838abe160a2c3c55f0b0d16a62b085a88b4f15842d345a58ac216920e4c03f0391073601f81cc839f00fc0e7432180820c8218fc041063d0c96020832486470104191432780820c9a7d2c6d11f4916162af85848b13157c2c450b78da242da83fc6dd20fd42463119090a1171b74845504d80a24132860c2f30a4642d238ec71d00250276062809b013a181285fc4e102a50bfe19d856305fe1a7285ecc6d1ada057c6f650bb885a10bc01845918c76164212ec04d00a2097285cc615036a08c2558c51b0a422ac285bc6d50da62afa85ac63d0d7a1bfa859c5650bfa0734121501380520dfc80950b18846119a857ccd71ba205847704c8d82b6058464650ad8c8642ae1b983e29bcf379c0b08ceea1533abc6d382931da9429e6918c3f02be33d2852ce6f1c2a05f46a050a3803a007c0a847958da21e52850cf870fdd3f667ec825aa13f210c42082e1108942762ae863d0d8a427284dc6a1042e4056174909a904f4054413509d83aa164284dc63f0dcb1b4437250998d4218448105097843a090a3b8c8110ee13e5e0af8b729cbf39846cb815f19291b9e36886e69b2b085c7cb4c939cbe324c0af8d94a033107428e84d48dcb1b9437cd0190df1375628e86f699b7375466d81611dc9425601e803b0082372e6e58ed902c233427ebc03d007601046ce8c9b02be399a3cacfd70f292bce59a8af302c22e8a849c6d7042e0b8415c5091807600fc847c2190485423680b879a9f933f2433e508983e22f82840c6410b4d14fe01e804108ce12a429f47f590221fd2833c63b0b1d1cc640e873100d141061fb8fcd9f9a01a281fc32907c11d7e034875f036d40f635086110ab60a7c0d9856d0dca2d363f9881f10552c265a68b25161a125c0b48b08969b05c40b58b4d092e2e4a814cbbd16ea2c4424b817d16a11d3e410874e902b20a440a867c8e93208c3a442b384e20acc80fc78f0ef9404e19d83e68f17) (ReplayFast.packedGroup 6 0xf2469b41d986863b6c1a68edd078a3b8c0d78185203239920ddc06300ce092c04681d901561cec3b441af835e3b7c1a48ed9069a3b7419e807d06a23b941a18edb05f206ec22381af1dbe0d2476c83431db60be41a68edd067a474c0d78edf06923b6419e834d1dba0d44772808309860ffc18e85cc898706bc76f834d1dba0cf40dd83511dca01f47f144479ff610542df8320881b024c05941bb835e3b7c1a48ed9037610342238ee0881b06bc76f834d1dba0d0c76d833d06a23b941a48ed90376130c041840d08ca06bc76f834d0aaa3b72206c2f90aee0c8420685d2898706ec0d78edf06923b6422d8ee0837706bc76f83491db20d0c76d82f9067a0c7c0d78edf06923b641a691ce835f019c19e813b027a382c7668d9b035e472476e8341068e0d3c76d8ed91dca3e3c19a859f0b163ad415291d709860c8c2b3857b1d4a0a4c0d081bb03b7076c3b3875ca3af06bc8e48edd068e3b648df8428a393155c8e481af0851475676c82f923a73fec18f51c9a392474677291cd8696472e8df8ed8a393130c09d8e0b00fa020c19e866d082a174c313831d0d66162476c91c9067e34dc76d83c503163b8a0d7c07d097a13048e591cd1db206bc8e7cedd1ff70e7c77041af86e6473476c813b1c1601bc03b8083067a2e8c5d28341069e3b6c77284810912120c17c83391dc646f47fd85d10d3a190c8568605013606bc01880f9030239928e6c083067a0d2c19f83471dca3b6c76e833907fe17428e5c33d239a472c7f18edca3970cf41a0834723963b6a8e6c33d1dca3bcc1a591cb86660c7c76c51c9867a0ffc1e48edb1de60cfc2e9857b1db1471e04680baa38b0e9c1d68edd068e3b628e1c18b1c1547061a38edd067e0f1476d51bf889a3b828dec57708a60c8a8ddc7fb23733e7c15c51b7812a03840595037a06e4082008d07d00d21d443da811700220caa8dac34d0a7a036482051b38af60c9a8d8c42b094146be35b842708cd46b606680cb1d8546ae06c80cf1a650fd601a8039006e36ba0eec1f303b90fbe1f7806307e930961a68c288b7b1cbc3f285bc96c32d842388c249e7f3b1c79f853d1e75469e50b86ab152542ee85d84a09f1f0d4c7c75139834206da7d9d0691f66150a7e8cfd1227215248d384fd158e2b845229179107a1fac0ce8541231614ac55251a985e229128d3d1390a921c6a8d2c6190dd1468e3939144a34304f4088519f8c9218127e8c6f31fa1467604c8150a337037405b51398e1a44e28ccc17d1a6d44e62979138a32f1a8c86e5195895615028b3c61322cd464e11182c8a3230dac1c8518f820610f2259d07d0fa612ca8c6caa5231712ac54751898c2e1ba28c3c0f30239461635b869ca3071b0452251758fc61f84316883d22e945fe26b87e1107a45fa8c0c07d021545fe8bc8a449b2b18fc6ca517d8c921b3419c85a4a2f70d942e946a9836a1aa42b6517985e21fe28bbc2f30df545d617590690df6177c33c82c0a2e70bcc31f9068a2e31a8c373516f8432097a8b6c2190c0945ae0a29169883613528b3c3090add459624783e0a2c70b1434e514f84f60b8c8a74fd19fa22b7a8b0c1d50f99447682f86049fa33f4455c47c58f021f127e8ca45223a0bc43608fd0a23b44745704f078c2e0dac783515f8d9a1a728aec3fd06e6440e3249102a2af1ad42c051478bc2134a88ed139148a457436d91390e2244748ab864f20ea088c8ac867f0d1a1a2c36485070a12097c12d809902a200ac07681e9010e020c266846706e6451a8abd139223a1c445229157158e41440a2819d1ce1447689c911ca2bb299c171814902a63a328adc091006145663278706a2af2a944f2811505da39028aac14509a9454e3529020a273152489c51518272046a8a7c7e30fc218b441e88210bbe3f2a89cd1390e3545362ae86c5102d3f460a28fd10df5452e2f284d6a27344e452251498b5a169a89ccadf22722ae28a3c3ab0c093ea63598fa8a27f051426b5139828a44e43f187e10c5a20bc8a28a110596299c171913ea28b1a943735139a272135271ec16902da38f28a1c6a3151d1cd639a8824a28309ec3e6467d810e020c267447b8cfa11ea82cc11520b144fe13d82baa27b04ec08f513b85da0b8c4e15139883a14c4552513781020c822e5c37d0b9544d63598353064144ce23284630d660c82898c42308c944be2129124a25b01f420a512b82860aea894c223224f194412d512586fa13aa6b1ce5502e2358a891c23d0c0944861c481648e931d2439641c7838e447e3148588a23b1b2c88dc64d0e0d446603e84cea22f067478451158426444e13c82bea2231afc25586fb1f661502887c52f0e353e8e1758fa2a21b0a1434e510b9f9a0fca884c095016120d620d8834a05f0ddc817510787124416417875502c9440e19c83dca1ff0bf418f45d58baa134c2ec85dd21b520d635188350baa134c41b90fea203051481c47a58f4a1f0287fc5dd0ded436e87e86f68a970ddc313831d21b6152c1d950fd8e4e408287dc1a9039143e63188604a16b13ec21290db216a0c741b284cd027a11a23e7d021094a0aea33ec7cf0cf943de32386c906ae0d942d250f58c8e1b242d585a5040e174a05ec225017a097a879c20703c912fe0428fbb066212fc878d019093d43be82484d2a1db1a8c86250eb86161e8c03450e9813a))) (q (q (ReplayFast.packedGroup 6 0x1a72726c09101ba02c405980c5100f0dcc32883068f0308843b4c1e30c96096a3a9c2cb029d1d060738104877b17a42fb83b6876b0ef42f783b48e7f0ec41ce86048e731f041f8471f8ba218742e7457f8d6a16222b3c7b50ea50f9621c82f706150f7e1ef83e4898f012c0238e4c8987191c38344898ba2120604184cc888f01f42664443874e1052207c37721950f1e32690aa877f19fc3468464875317a42fb83b8872f264c2558994860f18bc8b643058b5e2a8a14ec0f3204d09be305903683b30d1439841af872e0ea4302419f8886114c34e406380c63af2080c5570829018e0ec8edf035e0cf40318edb06820cfc76e8ed9060e3b82031c33d00c63264080819f1dba0d1c76c82f9063e0eb477041bb81f2024c1628156833f06bc0ec8edf067a067c080c1d91dbe040476e8347239504060318c9903b23b7c0d7833d17462e9408083a3238a0f141e383c9215a0ff426684890e0e1c6c26686af05b2120487184688203018c64c83c7077e03845d18ba5236e02dc047c2410c09018e19e808f00c63b94779834f0696475476e4063811e018c752803f03b23b7c0d7833d041206ec76c91b30202008c17c8741011106ee0478347037504062bd8322811f018c752803f035e0cf4047801f060a082404481011a6e037c76e8347081d040600f833d007e06bc1048089014a076476f80b901c604040ec8edf035e0cf4137829c87df03e434e429d803e00fc104829d01110c161f78ee4811f076476f808f23a109be0ec8edf0906122c8e18ee2811f076476f808f089e3b82047c1d91dbe023c080cedb067e472a047c08f03b23b7c0d7833d02021a342cd84891f1e13342a984688203018c7528209035e00fc7f081d91dbe0cf45d18ba502021da476c83471dba0c14137869c860b120414ec409099909be03182971d4904060318ea50412076476f8ba3174a040476c84430af61a740acc1a9039904060318ea5041200fc0298ba3174a0d1c76e8101039a07242ba8237078e4472080c0631d4a076476f8ba3174a06a434e84411dc1023e0ec8edf1f16018c75281d91dbe06bc19e8ba3174a023c76c834b067e3b9476d8101021608240159005053a15e40e641018912132a047c0631d4a076476f81af067a2e8c5d2829b021a00b4191831f0af615fc7728ef3200a0d3c2448edd07fa131a045c20503c9019e2bd85d280c7076476f81af0202366c0318e6501da3e2c0854063845e04046cd8067088e3b641a38edd03b23b7c031808f01563b841c2845123a5019e2238ed904de08bc04581011b3605641038eb50342019c39e87390ec2201c0dc8291060a06bc030805902123fb4072871d011e3992223c26f045e022c0808d9b02b2081c75a81a103b23b7c22a81af00c6019c19e810b022200b40768291063e39940db8385011e1d842b34159807a076476f81af067a3f840448edb003e0cfc76c845502150406137808b045e3b840af8e6509863ad40d081011db2056469b808d0496018c0338ecd052606dc7e080ba82b3076476f844d035e0cf404c83071dba0d0476d82f9237a0562183c44d0aa2133a080c33f068e3b6c76e8447011609bc2618eb5034208bc031806100b2019c046824b2392201c0dc8101060a0c1c38f85678e7a02aa261c1d91dbe06bc19e8051040e022400d9095067e0d1c8e08edb1dba3b8c2cf833b09160f24209c4c31c15103e3b48ed884df3b9413783ef83b2473476f426f9dca0d3c0ddcedd03b23fec76f419f8aae133a045c1d91dbe06bc19e808b1dca3bcc1a7834b1dba3b6417c8769081e0c7a045c07f045e06cc0ec8edf067a022c76c833f068e3b6c76e80df1a6e067c0dd83ef2392092c75a8ee10b3e113c13785890cd217421f7ced9068e3b7419f8edb00fe06cc033833d0372068475a859f04de174435986690b1106ee0458ed9068e3b7406f8d37067e3b6c117833d0ace0c1c137858b0b3e3ad40d081ba833f0fbc6cd808b1db20d1c76e80df1a6e023419f8edb00fe08bc0ec8edf035e018c19e8413060e02ac39f87390f02067c0738e0b0916132a209c08b1db20d1c76e80df1a6e02348df808b1db20d1c76e833f1db601fc0ec8edf035e0cf40d08eb50b3e133c20985d0a393018c3ae8743238d46fe1a38edd045e018c03381b90ec21cf4055838523a50fbe0458ed9068e3b7406f83ef1a6d09be03f840b0b99067e19f8edb00c6018402c8067067a159c182871d033e068475a859f03ce1734122865304dd0fbe1f781d91dbe3e2e2288ee087df06bc08580eb01da382c0be8e6481170fbc045808d011e34dc73280df1dba0d0476d87691f153f8e076810a9f170cf40ec8edf05f246f47708159867a0be418f81d91dbe06bc5d18ba51f16133c240848909ee1a7416280f902b10fbe0ec8edf237e0fbc0ec8edf035e0cf4191832705f21d0676d83411dba103e20784ce87df01fc117806300ce0cf42b3876923920e14055873d0e821d843e381b903423ad47f18535081e3b741a083ef1db6194c8ebc59f0ba147263b4833d063e0be476d91c9068234dc06f8edca3a7076476f8ee10aa2473e379850ca393029405c80e303b23b7c3b48ffb9fc615447704fe383b23b7c0d7833d099d1da60ec91bf1dbd07660ec83431db60d3476e8e0b078a0f2477184c3831634da0ecc3431db60d3476e81d9088f) (ReplayFast.packedGroup 6 0x49ea91cc13524710f961a183e49db707ec76d4fd18a1e3f428d7c51b22f1453e290914e897f149c25f445f8412117a083c107235d019e1048066a51f0d7c947513983e244e28e3c0c9238d46b606791aca357036c8d545918d7a1642409c6bd1025496e06e925aa513024494451f386a647ca90ec35d2439071e35a81c69feb00fc7fa51bf85ca46fc26253038d9247aa6aac17102ea355296fc28925bd4c0687e91dca5ff18b441886e68987191410c825a89630d9426744ad8c8e130c24b85aa80cb12b403284b0a5fb0d3406d8720a57b038405b445f86be4af2225c44b08be1a72074c47301d2045a97dc65101894be632890e68ea3012c239801180221ec40008751022d455e0e49157039506e60fb8569034206e297bc00f01754bd62f783e2a5e719441f052f184064bbe09b8730a5db188c33744b7826e12da005c0390f521cc4005830aa5d717e430183e6a5d303841d3840ca5cf43d42e452c1827a4b0408552e58cda174a971c0a1013e1812970d04f03d14b7e1438030a5bb00bc0e5408b834a022a89ac64306e6188430243bf877e1194231913509454b6e41492d9829600c2808c27b055a404415c510d8dbe4432223d15304ee1cd2130c081088d096613085f904b120062ae863510013ec67d8875b25af20fc7e552cfa59e0eca969c52325a54b562b1855f06453f063048fc0a5a745e47d8875910794b4604980b0a59f18bc05883b4a59b41f43e984b4a5970f7c7c792ad06e619241f152c9863e4ab417d83dca52b4a5419d43ef81f60fba963c5c91f4f189c7d352c58c4e160a195c2f706554b0e0d081d6a583007c00b813d06c2022295fc357011149560709254a35f009400f8017005646ba2b3c1170ace0cba95ec57b0b9d4aee2ce81e8a573009405852b789c2141a95ac35f06454ace1ac833aa56307248fc81cca55f0eb405952ad85f20d4c18f52ab8d9614c488d432b86820caa954c42509e14a9e04880dd01654a96075811ca547109427641d980960762950c1a9051d4a7e802810aa53b0d041f8529b80fa02042668423099d4a6607b9278a52f0bec19050eb80960bdc87552958c92169a949c095012e1812948c4872515418625b906105694a3e2bd8320a3db08148f6528d8106047a945c13b230d4a2606e80b0a50f108c253528587860f3c302410186c204023d7c33f05ee0cac18587a70f5d4a0e1ef837307ba0ea492dc65124b54a062989158a4ff0bf4192527d87a60f64302527b845e02aa8ebc083010a475a930c1f524c1019e1af80668af315e480452798276121c08e52778e5e49d63c982b0a4e707ec15182b08f631ec483e8005065549c601c834920f949be295811ea4db11cc5b7526b813240c2934cb890a7a2e12933c0cb1639495e19e92571825499632d8baea4c72ca40988bb2a4c30a8415852538ac248d41848a7f24a316bc53e4c13a4a2304c1a38c28a113494c8448bd2a4bf04d40968b3ea4bb037492dc09101891ce63988738a4b304f422884ce860b157c2b08aa5060a2a7a09cc13901d6042a0e2c083038a044292bc555088549561d380b2a4a707f40fb8bc0a4a30d3c1a58c0a8ebf06843af524f81a2036457c524d88b60eb4192524b803a01b405952498be617ec1ee5247a45e042a922cc290a7a30ca58ac049008a2c5290dc3572435490e59f853d167549065d3815b170148fe5d7815b170948f6610923b8cb62faa91cc127025a2d948fb8b3ea46f1d543ce52358abe15845478a8d951616bc546523381da043a918cfed00de480a8fbc13923ed1e167e38784a45f0094059522d8ad22e9a915c04b008e2d7a914c68b0d2e128c1e284a0a44f15842b281e8a44b308429e8c2aa447179426c52218abe159410481cca43f144420e84d4a43b157c2b1844d06451f963f2872ea43715842b18483067548661cf835b0641485e1908466a40700f4901521597a62d241498bfaa42701a43d18310a4230d6c07083a30829483e41b8f9d0575483657e81611681482e5db8afd02c205745a091e71719110e0708442a4133d6c1355207a012096a902c04d00a60f9a617cb9f172e0a4c5944c19983230bc2398b6aa40703b40499030a40311448d0505386b2414a399c733095d47fe39787931fd547f62f485f104bd47ee80491ed23f318a42c051f781d60422829c20720a547d62b48942a3e70be419151f186fa0f8a249c49309361a728f7c0eb027204728f6c1a5039147ae2d590f30b4947a62c482090b01479e09e8feca3cb350c70b81891dc53cc630182271e6213aa8f1c37709ee13ba133c69b04cd47863018227045220a28efc1151cb1477636087faa3b7119c1d68464a30b108c8c240138f46004a8ecc07d023d475634d84dd09ce3e04164501ba03613628e9c33922fa470425385ab204e081c8e8c02b03c947362968706a397045470b51c98d92130a8e2c7f30cb9470e03e811a8b2719342c9426789e60e0c133503fa07e11f28e0c3390d9a12726eac6bf1ba93fc62b08ff0a37f18b441f87fa9f4f1acc7d351bd8a4a40ba8d9c73b0ef545b63fd85df0571432e36685a4a1571fd43ef5095905e1ba281bc3fd21053ea63178fa89f630bc47d84ffb8c161ba23f6c7ed10153f062d7856a9f170c742344ef3882a037c1f341198056009408c90ba9db70a4c0db4ed99fe20cea07bc0f701ea)) (q (ReplayFast.packedGroup 6 0x4ea288ec64322394fde3da832ca7eb156c30993f28a97152c20753f38dae18fc10b87fea7e30d74234479f860611a237fc6ff1f3e1e7a3a4c749020940ce2899032a7df108c25c91c0a7db0ce425353bb8c8618849dd53eb84f64f4a9f4c6410b514f4e17293d2a2bb14a48ae43158c4e0dd418a8030a70304e425053638a4a4e0218ac315076508ce107826504654196373814320c9457e28684ea8b07187435a8582a19715848af464b8c96432a982cfc72609178e41b907921310b0613d86d50292178c9b182c0a7cf03d409047958f2a0ae29f2c64f04bd4f8e17688048e6b156c39a9098a7c3037c04e53df86660c029eec61d0c8216fc9dd53338cfe4cca9edc6df0446421a9cfc6cd273d45d620d9174a2bf10ac8af53d98056053a8aac837209245529ebc20704b13f26215852b1f923eaa8a3c82b104a205c8379146a7ab03dc0905007885613cc80383770a194f4e8b686e6a60318dc98052239fb6096a160d22305813f26366833923820a7425345e18a4217827dfc20703d51786171827b0dae106c0a485e309b617942f08fc91041178e171827b0292178a407c80f1f7e3752385c3ff0e154f4627f8faea79f0bcc3fd478584f2084c0da82bf0f0a0a528ddc2e90c7e085c8dd53cda5c6053a907c14305d6483c3fd53cba78a465a9e4cfaf0a5602b428645818c3a160298bd315262e13aa8b6c8251f0e3f1c8b650158426186480a51ff83fe47fa996c50f22354cae0e4932b265949fe173930885f70bec93f84f299bf0c2466f53c78d961a729e2c4a51011160e9a08582a7870a5c34e53c1885614b427953bf8c9e47329dec52f2235473636591cc9a973af471781711a951d7631f90fc85070b24347870685030a0c140871d0eba06da8bac1490a4245d426a4a958a462a529ddc3ff0cdd4ee631f87faa6e7422c9b984f0a76f0ffc9c993a6a76b1b743228fe8a5ff4bfc40c53b38c8a41da41ac52110694c463229310a7631884020803b27454ebe36d864f20ed4dc69719370a75b1b6c3278fe8815b0ffc05653ab858e18129d4c5bf0cdd4dce218843326e618129d3c62107fe4d529d2cd5b1c7e05c477053a387fe4e861b983b6a73f0cdc8f547d98a2a1f629b2c4b106ca4d929cec6470b494e6e1ae8326a73311fc2145341808200fc2c44583a682160a814c41b20514e5e03680309b9f335476f81611b9d4e561bb83b88f0f1e1c41840ad86e6190c31083dd215a47cc05683b6a7274a241f040ad815a02bc0625391a52602d29c7c66f00fe173a9c6c0a919ad411e823938b8bf61a729c4c3512599411e14390468d871a8c36884190d854e1e1be84ee861b15a4186538582be328a9c1c65107c54e062158faf0aa647029bfc05100a616aa9bec603048520160ea8804a6f700d401c843ca6f3189c2c246c38aba1b0a917c07d245d4dde802810ea6eb0df429384eea6e708941108030a6e30fbc0a747ed8d4e18343f68fb4a6df10e4781536d8c2a15aa26cc4d90bca0af2843c651210d4d260a39348a6d7009408553698ca20f729b3c08526cb020c2e94e8582b63a129b1c79909b2178440b46c38d86205a8a4d0170fe6094432f81d122914d8632386c90b4d178e36b87dd0fc6205c31685e3058140b636b814906d640b29afcf0d1a8a062c70c43af86e60eba9acd1c90b91160e2bf93590b054d76014802d029d4d6e0bc8d4a85fb0bf49acc35f063d4d5e1fe935586e60ee27f3c6211fcd4d4e0bc8ecca6a31d540b342338152186c119502da05a4d22706cd390316383271cce13031634fa6aacd411c2a062c7844d119a223b54704818b1a6934466aa8e3902f234429a7cd6d1b4e062c67a534d82f2343a1d7c3fd07c50e6e1cd83af0c094d2620d9348a6973a14769815d19994d261b584d8a68f4a4c05947ed8fda197a9a2c5e90bee0eca17dc2fb06494d0e31c865ea683070c018533fa6424cac18f50438052410a99ecec71b7e056c73f433780a60cdc018533b81c24b42874c5f90bfa180c87453398836136299bd2ad0b020d648f453358d360b142785333a3da16742c15331a006409c253532f85164c34164532d8ba2160a8f4d1e90ba21602995d321010e0d7c0e48582a653183c1195327a09e4c962c18f930b114c8e8f0826705914c862c491e903911c2e310864306e642b41ee928923e60eda2f3c36b0bce1ffc31687df0e1543be6ea841d0a3a43bc41b531f812602d298ec5ad0cbd4c6e3608a2e8adb1844350856ca6330ddc27750478d360a2482384f2a62f0e0c018531588620e042754417a042129420b51018a424402989c6430a4e0f8a988c2190c4618123cfc521029241a437d85df0bba19dc3cf530fa0421c9c8bc4ff38c460df47f951bd885646f2986c02700560542985c20f04ca3e9485cd0b90ee71dcc41850fda1fa1fea984d153094a2062983c5af21394c1613c912aa0c304dc8304011808e0042980c60b26011d461a18750877f108c1df527583f649d2875c33f21d53cc61148f308f63012c3d851b5826a46d2888c51722210bfe02982fea37f1b048df52f186a24bc2939c12724e53ec62918fb0823301dc08c515181d64542244c3650911152e280854aa16b1acc85a50298d4e40a2584c5eb16114c0e3239302a3bb18dc8ee44ad8d9612b2074c12b01d112de1a884b6a5cb0d94972527b81a6) (ReplayFast.packedGroup 6 0x25a44b286530d3e1a0c340838b15760df498889a70df62b6c35e863b0f7110ee255843a8df71ac416086b715222a042f182cb14d61b4c053855b0d3e19fc37d87f51f6a16b48be865d14922aa440a87888df71ac416086b715220b2c535855b0d3e1b4c5248fc90d8209ec55484190e6d19768be908114922aa40e891408bc71ac416585bb8df629aa1c5c36b0836184c18486d30ab642ac7bf90290fbe1f743fa87bb0ffe1f247da8391071618ec21e81fd069e035409885ba87db1ac416b89a704262b52053c7d90d6e029c547863707da4c6c35b82c10d622a442f187fa8bc3050c87e86790f9d0fb63ec86b7014e28bc1729280854f187c3ed40a78bc2029c55c87ed0fb21a7c153930114710a9e15382cb14b50a9e1728a38814f1f641538523014d0cae1728a3c814f1cd43ec83ed0c6e0b043f682a70a1e1a140539099105a1fcc30f87f5205e0e14308869f15363f2456285af04de15ac32e881301b60cac3d2929c8e6b1f6428d82a687db0a9c2878685014e40bc3ec851b158d029e05387d90dea1ac49fc40a7854e143c35886b70d0a029c1be915e814f1f6455a93c50c6e11b416087ed0c221a7c9b19099105a20ac41287f50f761f247c387350ff61b8c33b8a7d12a225341848fb5087610f42dc85b702624b341f680a707251cd616087ed213220b43fa8ab526c64f1423687d905964f4c2d78fb505d61cd29e9ca6505ca290a9e2c2c10fda18443ec869f26c62b643719065948a0b948344ab5854e1f6455a852315492ad63f687d90d3e2ad4777ca3519c30bc49804ab58fb2148c15347ed854e17843ec86b115be2aec55a8ac90d62143c342902f15020b043f6883b0fea3ed48328ce08fdb143c8178a810fda33862918aa88fdb0df431b860920ca4d8c7da87ed15b61fbc3d586bd20ba1f0c40687db10261974124832907d24da44f44ab58a361f6237dc2e514910a9e3ec86f50d621c6c35885e10df62aec3ec82a70c6e0b042f185e10fb21bdc3608a388df71f6437d82a68e6b29548de8a4c8df718dc16086b50d621adc34f86850cfe1bec41d8839106e1fd43e490790a4e3e64817909915020c247da85ad0b5e419456d8aa90c9210642d2843d23e6155477791f102c24a9c67046fb8dee1b0435f86fb26c628d237dc6fd14850a9e9e28ab5105a1fd416088251f0e4f4c53f8fb50b5a1f6437e8ad910561cac2f08ab90d622b7c369869f0cfe4d8c3248aa50b4a1afc20c83290df61cd423e82a714894f4e2f0943315712ad63588ab515bd4f163ec86b11f2141962d685af22fa2b6a2f0c69f0d6e1ac43ec85e120ca45ae1658a24a0cb1f6417887d920ca1a7c35b86b10bc24c04834c2cb14cd419634f86b70d621f642f08ad5859629aa2f0c5e122ea28bc8a791008bc32a4452486c10bc12a2e31b90688fb345ac3ec8a8b05821adc33f8ad520ca2a2420d9099104a41bc88d850f09aa05241658a5e95ab45ac5458ad528862a2a8b5c7d915160b0435b867f22d64ef488d92ab150e143c542841d2132209483784d502924a028b5c7d9278a0b0484c882520de45aa9e2c7d90582426441787eb151619fc9de92ab152e46560ce919488f71064255847aa5030b2c52847d995161ac433f87d9250111ee36b827b022a1b1c23d47d98cfe446c35886b715221c44564841b0a622aa425587d8a5034ef455d50658e222a2a81dc51f20752b563888aae956b42641604a8b95160b2c5364a8b95c21a7c16086b115c6182481088251f8e298ea028a4a9483465c0a193c485831ad41608a4093bf14bca1e42c18d6a41944ef8ad5156a0b2c531869f0d6e2a2c16086b50cfe1b043638ad725022a7a56ac6b50596298c13d8ad50d3e510c56b86c127a5510e33f93bca0cb1ad41658a63042e0b8456a869f20c920d63608834a8831b049f5543f8c8a3f9a9e7c63f279d50f61be84f2a8671a14a19543b86b208242e954398c161bb2a1bc37709e5474e32491d28df318fc10b82e90df245c2a1ac60b0dc510fe01a8039087d503ea0784f2a867149c81754318c8a19ba9e4cfaf0a1a4f243854ad58d6a1ac456a542f84f6292240ac4190d7e09ec40a47e58b5e2b522ddc7e50b753f0e1f58fc2a1573dfc8559166a2d714548b5542d8c9a0f72a15c099219d094e31b8252a8530f74a13c3570675465628c9194a84b03b4a11c099029d50861e58604a83f0a8c17a541d8a2e1afc7ae541b884a13d427550b38a3a42caa0cc72721d91d7e0f8875ea82f1a741f784e302ad0e3e1b5861b01520e3c1a39190a82b0dcc1ff83b2a827009403e8108a8230cd436746eb84461baaa07c097016915b62b693b3969a426237fc2eb0dfd4cbe36f93b2861b0d2c1864fe98dba3fa2989c227265d3f9e36e8fe6a16b101c989411980de04622a5c54b21694fbe29493eea75318749d4454b8d66152a865c6dd2195459e3539166a74718849d14fb58d4e3ed2354c6150d51111e3528446a81b01fc2e9540b8b7e43026f3cde71e114e76364939ca8130ffc1ee51258a5e4492312c625268148de0a19405246e431a88cc0812231501e2529092a80b09ec171912a8583106c160540381ee046a160c2e30581424e13d9092a7db1b349f65401843607929ffc2f906414ff635991f8a7f7190c1f049918c1a26428d9d1b304d54fe629a871aa10f1b7484353a98c82)))) (q (q (q (ReplayFast.packedGroup 6 0x1961658a05059e2b24166899d1f4a20947c3882b0f1620b430f86a50da2019415381d10d1e1aec164822313b64ee456586cb0d9228f454d8ac504ee075431e905b229a11dc15641d1859628141678ac9059a26747d288251f0e20b43b88065054e07444ed82af158e1c3c1b48aca855f083c1329329055e39e20e8c06504460b2413a8a3d059628141678ac9059a26747d2882520de20ac3c582a70fda1c6c327825b03a21f343ee8a9b239a2aba3f6c06504460b241658a05059e2b24166899d1f4a20947c382a71256249c3878acb107e143c13387ed155d1f8e665815d1d99111e73c8cbd055f057475e419ba20a3e92032ca3d12d62b2c2238aaf02960a9c166899d1252249456a846d059e2b2466e8a7d0c3229d498f8cd101520b2c8fb811b053a281462e812319aa1a943f181031932332c0329301105a066c15787d30f7646d4938839294fb111c5578141054e0b344ce8ac919ba29d498f80a914fa13841658cd9140a05d488287e29c3f1d544174cdd959225ac5658447155e249c495814b029a40c415386df058e0b2c50286a5260244d45634cd1854e0b344ce8a75263e02a46394ad5947a25ac5658447155e0a9c54d90510a46045472084e11c7d2ad6167871a92d71c3c9558a3d059a26744b58ac713b609941538a9b20a226d608a8e2e92d70b2c2238aaf277e193c11182cd04be096c94491ed15360a9c166899d147a414408a8c731c5e08bc70f444792d62b2c166899d0dbe1c345648619058a0b2c50289b51f4a209483787dd0cfe1a3436a869d1fbe1aec3658ac5153628f42ae841d088d25ae290896a94fb0a9c166899d14ea4c7c9c649b5940a0a9c166899d0aca157c0e78ac1036a2f1a4b5c2a7107e20dc824814120720b3c564483f8ff228f2153c2a705962812153c2a715960bc451e48158d7a436a3f6cfa508eb20948379100854f28f43f68ac905da276c9558a9b0e1e2b1c36382770c9a1a9436882cd133a11d41b982a70a1e14bc557841d228e3e92153c223059a26748e49159158a1a2c9d78fa504b6189c41681d1054e2b0223ad2ab15361c3c5638223022a1b1c13b864d0d4a1b44166899d14ea1f8c054882d1056209430f906f20762abc9de837d0a5e1a3436484f304b62b14828931f03a218d48a68c7908ea416a3f6ca3d0e1a0bc456547e38c2e454a3efc64f04b51f760a2932d09aa10749558a9a8fb33e1c7c647cf812600c23d2c6c11479129625290208f33029c01f803d053d070e0e185a79fea16aca1d85a6894b129415f47898a763d4239bcd3f0312384a0edc373281106de0fc826b0efa1d843988009036d06860d081db22711cd6024875e8e1719ec26a46b78d6e136a37dc4a521311ade3f1875b032d1ad6107814305791ac60d3822a8cf3050c15f456b8c224ecc2b5465d86ee13dc1d943bd814a0ef22f1c82b21d9105e3878a4487db0bc44da42c18c860f72140c36b21dd02fe19983dc814f029c05f82811f460b021c5c14707150b0614080a70a3602fc14082c1213220947c3917922d50e2e289903886db146c8b9428185020db416b89a886db0b2c14082c1017e184434f8a6d0426105c52543279f562aaa15ec2e70579029e1408327014e2b2a1b4d06314790c9e05382c1017e184434f82cb05ae408452f899d104a3f1c7dc4309937a0b944e240a78e32029a140c70f014d02b6056870a8333145473840bf814e1ac405f870f15c502fe35885e313d202fc1778a48817f029c358869f0582194c4b289690d6e2a441f68199157614841c58a810c4202fc53585e313d21ad4341864306e60ffc81a89a70e160a041d985490a0d0a061ff86430c420b0434f83030cde16b48b990a126d9066616086b106d21adc05f8a6b0bc6029c35a868306da2aa40cc85350d6a1ac435b8280833327a40cc87ef1f0e1bea0ccca911502459c7da81fd15920c244b489650ca63fcc1be8fab080e42d425f9363134e4c7c873832715b602a464d80c70b6233740cc904086db1ac4160836915021adc54883090bc627a4053869f0d7e148c8bb88390f9210ec32e43698d6202fc53586b71522029c35a86831fe61c2c293852b15920da455440bf8d62178c4f486d30d6e2a44160855b0d3e02fc55486bf0832148c8bb8839285e205a1b4c19d222102fe35b86b10d6a029c1f685e3017e27a4548836d06d22aea1b6c1430a4245a43f187e10c5a20f4410867922ed0da68de82818a564f2205fc6b1056e178c4f4863f07da1adc548896912ca259c4b580a70582156c148869f0cfe2a04309902d15760df41408aa91f5e14ac7d5850d216a439c05f814f005603cc2a990ba850318fc369855b0d7e106429191770f7220ec41c87f527ea205c8b38fb506da0da40fe82808877106421d46fba2e64174291851b15b62aa49b18ac88cbb1c6456445e38d620b2c53586b71522178c8ba8aba8bc71ac434086830bc6201c4d382cb14d63ee435880a70bc60ffc16086810d06201c4d3861506e618841658a6b0d3e19fc3cd879d0fea1d5432e85ad0ad60c0c9d183b3014a13dc564819d0286059232ec62d107e1e643c582eb0cba417456d45e38d621adc54880a705821ad4341868115020c242f186fb0a42148c28d8abb15522b241be90b5097e4c449538327134e02a466846fb8d620b0435b8a9107da2a041658a6b014e) (ReplayFast.packedGroup 6 0x297e9168b969423157c2b08a0b0b5e283a506c2d70395281691d8c3893cb11c45ac499d8ac226724d1c35d25a926764ce85af15b926762af8ad692d748f461c495f977e49945cd495d836a26924adcbcf0ad2303a4accbcb183615a4604492b81e649aa410c3630bbd202650b8103152505561b081548ffb17a497a47f986be4b223efc6b3252d1ed60a9814f084a009c98b479787fa0f7a3c3c053009a155c1ef475b882a0f7a3a2c6cb0856129a395c37d13391c76326837307cd1be63218053009a0dcc84246b78c8e1b249bf451182e605b46fe44db86ae0d841ee4295a28a1e1c14a44a7809e014c253447d8d1e4cc223dc62f206d0e2e29b8edc86e302cc05b862325250dbe02992be855b0dcc1d182f907c10aae1b9831327bd09fe17882f31379070e28a851b1579065e155836f12b6257c0e18a6703a62ae4991832d14fe103c13f819725562a941568a4486df074c55c852f05572b848d481c314ce09fc16782ab15bd0cb619689a30386299c0e98ab9032e257c4ad836f26460504054819d06e22b7c0cd8a7c86e3070c1678a6686df0dbc0e98ab90a5e297a1b7c1c314ce256c0e98ab912be0dbc8ea832d070a0dc498f80b507063f442784371865a268c054836f1fa2335a1b7c32d13460e140e18a6703a62ae44af895b264609fc98f904a865b070c1668a6684ff065c28d85190df22b820e1c27f03862b8428d819684ff070c5708a7503862b843fc88371f3a0cb413f81d315723eac0a0880906e10cb60e1836e84ff09fc56f832d106e3e7416d89a303863ee4570427f84fe0cb60e18ae1032e2a9428b832c86e30b6c4d1436fa7f2065a0e1c1c30282074c55c837107160dbc552438b8a32065a1b8c70d15be070c0a081d31572065c29a852f06fa3eac2798aa5084a2a3c214918b228630b423d8a4486df4f042fb91cc8387074c55c852f25562a941b78197038629121b7c36f03a62ae40cb837d1f560dc428c8aa4856707fc159437183a62ae40cb8535278213cc55284250852462c74c436f83a614bc55c42ad8a6a11b408a918b20a210a472a41c385c6146408a81c283a7074c3868adf055a1f84417896a855b074c0cb82ad0a221be2156c1450fbe074e0cb8ae103a6299c1b7838b15be074c5338147032e2b8428984d5055a19dc3cb436f83a6299c0cb8ae10a261f8441e832d8ffa2912156c2db05b2268c88a8a1083a7297c0cb8ae10a26074c3fc42ab95c21fe413fc72712d5065e5228a8905e201945028ab90a42065c552892b04fe299c8a7827b05562b6431d8fcb106e3e748a58820855701945028ab922ba4fbc53f9349151d09fe54482f100ca281455c852104fe065c5528065140a2ae4544852105562b648ae93ef14fe3dfc54742ab80ca281455c8a890a4218ec7e581d3906e41e416782cb059a2b7c5088fa51345065e0328a051572051408a8065140a2ae420e8a8905e214840e981970d6e1d6c2ee92d683a701945028ab9083a2a2417885210172074c26d827f8fc220f43fc427d80d21cc43da874525ee0cb20e9c1d313ca194408a8065140a2ae420e8a890d8214841b385dd06d63f2c53f883907fa1cac81f41d3822a01945028ab9083a2a2436082f10a4225744ac863f22ee20e441b883d0e5641243ac905908fa0d0c13e81d503a624ac7d884db032e032c09a836f27ee01a213eca8900ca281455c895d12b224ac17881150d8214848bb88390f160ab413f827d083a1cac1558a0d08fa41641a1883d0eb220dc824863f1f62136c0cb80cb0bca0dbc1b88d950e3a07fc3904a89951201920e1d0511c8107060e081c292570194502892a84a318f41284a9b8c7e1b9253ac2e51489281650284f915be13dc53f861709ea450c53a8a67204220947e3940514892a263888ae094eb281427b84f51fa213e456f8a8f14fe29d416689a294eb465c054882f0eaa29d40818a7d8596284253ac95f12b6059c0a0932294bf46a45704a3d85d63e82502c71126ea1c5c5708a0515be28f450891a923461fe251eca0520ca05047cd9068940b148c7d78aa492d71ba44b586e693b705ac6ae499d8c9a0f9a4b5c6a514221a8456891430c32185c4d18fa914fd1fe63fc8a449257051455c47df89aa107437cd2ab154913161b9938280cb0194563832b0fbd0196032899d06560b6c56440658df22b2c31b806514be084c26246f986561be21c9c35506750cae0328a5f06560e4c3744929a75a1a2c9de492582861fb415e432b8656182c3878ac6907f1b749c584f28ff7029c36e842b0a5a1b2c82393c08fbf1c5456447a5828e444a37cc70d15910e4e4128fc7280a28f215ec21705790e361c985d90719177e2b0855f0b9d13168df8a3c8657019452f8acb0656185c53a8611158218644ce82d7140a157c3ef8ac7098a276c9da86ff155d13160328a5f04f20cac3088ac10c2e29d43ef8ac7159646ec37c86bd1512502c562432b9596019452f832b1596019452f87a50bbe28f426287ed8c5a20c437447a595961ba44128f870f4a1fea372c6e50fda19d48dc47ed8ff619c437247df959628f431b860b00ca297c17286c10ff620dc83c86e88fbb0b948ee46bb8c16425223bc61904261e744178147204219d415f425185c2424c0ea908d04a10da610c87de855f08240e542a78c82158430e93e12751074614582270591)) (q (ReplayFast.packedGroup 6 0x5a45b34ad5971a056c5a0474d95aa03fc1d185f30bd619bc07f83a315aa1d346104ad58abe158c07f835f06420e1495a843501ca0e8c9128561185604d456a8f8f08da30845b7c34d07e21f442574ad5982e30ac1a1804b01ca04d42af856301fe0d7c95a843515aa0e8c9128ba3179e00dc2ef81ef0e6611b48f78b7695df035c0688aee96cb04d40938b64966f012c0248bdc965f2ddc60b4b2d826a2ca60998bf695db00dc0198aec962f03649334a7f806a00dc59649e3972a05a45b7475f986649b460d474d940a065a082c55f0ac2278a072c0ff166e03fc5978b0f162e2f041af85df173e2e6c0ff8baf01b62ca409780350ac6157c95a843506be0c8402680410bf617ac2b2820704122e645cb8c2f00921d7c5d9921d0772024401880e5020a1d2c3a6907d24ea2eac1528a7f169d1d7e0248b9b01b62ca401a84a9069a2b545c0875e962f158c2af8bc1162e4ad25e0cb370be617ac4af866f032d2e9e1d692a697470a6c9104b818abe159411682af15a1299e1a98a6723e5185630a909a96fb0d0c9774b77985611cc5b34b5d883210f25adc6970abe158c341832506420d7423243a38abe158c1ad83a28ad71a842b54b5398322d4c237847116bd2d4e60a847916c92cbe59780b901fe17cc2fd8b3707c52d2e2af856301260eb489b92ae8f9f013c07987ce965f03fc5978b3792ae2eda59ac5f30bf60f82597c0b901fe17cc2fd856107c23e3c24b8b4f03122e8a56ac6970abe158c341835f15aa4ad2593c54916371bcc2844b1788b62eda583c5f307c52bd60f48bde958f0d5c53f4a758d161a5c0278053094525f6026915a81ff2e9c07f8b3714ea25f2561c3a70a192a2609e8361099929d607f8b3702d205c45c0874f163528461d98a0fa54e0f82505c4510a0d278e33685c893c30e9c95e474f809a30b23a3c5610ac60e4a08bc36124b103ae075803d009e40c42f985fb01220f8a07fcba701fe30440bd8bfc81ff278c3a7924113c22bd45d38c0f25d22f9c06b8bf10e8e04bc27080ff181a4a445ae80e7022e041421a89ec81ff278c60780ff0d2e1a0c254846713db1bcc28349e3981e15245fe8ba702f630424f0c161174d1d3e5f881ff17cd1d1e5f8855f0aca0a441498bc90476073a08bc0e7008e302c5f8812f006a15842b187470e961d3c83e833d18260d04604833b08da045c1528c2517b51f3e2b2856300761f3a4d8c55f0aca0abc16b9220933b009408d497da2a22d724b9c23b2511252e06580d7162d22662d7819690ff332c0b4816b160d16c644c85b114960b8c53645b18b62292c44c85f30bfa1a642af8565059a0b240e782ed12e621fc4a589e1141628445ec8ac304be06746168c2e92e715942d8855f039e292c44c85ad10f6283c4ce89b090ff0b342d8887f142e292c44c82a305da17f434c82c90aca16c42af82cd039e25bc4b989eb135206d45a9892b180d21fe2b285b10abe073c5e28a17036a26a243dc5f30bfa309412d45b18ac2159453a81ed12fa292c44c855f15122b1c1508bd5164e278c43d89e110fe27b40ff86990d060a6c5978f49173204bc2d885af21c12c9e52582ed11312b1e53a856111320b2c525856503da2b1a544c899059615842b28a7503da292c5448ac797ae0b8c5bb4a899132292c3418699053e15842b28a7503da0a8c150915116a929d62f985fd0d3217ac2b0868304ba096c12f8fdb184a0a7c16b8c2d25122c9c3378a890abe26a45688ac702ba2bbc5768afd12ae29d456b4b27964e2a265ca8b0302ba2efa508cbfb242a0a8c59a4a0f978a2f4c1508c25178125f62af85610e2a172459386f3187125762af85610e32172244cca4b0bfa17cc4be825f151225f45a58cd117de2f945ad8bc71e3200dc5d1813301ae226416582d712b922662af8561141e282c44c8a1092bb17f42f9897d04ba257434c868305be4a2414f915116fa050c4c68ad102d205745734cd18be617f42b0922299972d3c0be8b0e96fb2df4616c03d0aca158c04c80ed0061301e2f985fd04bd2d6e2f985fd04b630946034a89852225f42f985fd0ac2159412d8ba303d23f6c0418a891fda47dc5be816916b52f6638c8b2692fb2d2c4be82d713620b344e3895d13da157c4f086110d424084982882492fb30b45a5855f12fa26c44ce8bc692fb2d2c4be895d13da157c4f086110d422f62616cb4b12fa25744f6855f13c218443508565039e2f6616589c704f6084c3ca495d85b225724cec9e1036a25f24aecbef142e159416d855f039e2f1c54491f716b60a945ec8c250e2a301c4ce895c984b15842b28bc3840e07a2508ca110b62437a5a5c5610aca09140f68bd9048a15845a54b7794ca07544e34b4b95ba292c0ea89ea966b47dc5b74b27933a065a569cad306a20d3c60e4ad3984a30ca4abc55f0ac64862455c5610ac614ac19d48819156255c0ea888094bf297c5df495d95a625745094ac5958a2b860b0815d164d29d62b48a7495ab476c1904ad195d62e6c1178b96959715942b18075272d0656125819495932d2c585817116e5079e10381e6958f2ddc5bc822f15d12b167cb8b2895830d942ef4ab9810201fc2ef4aaf97d62f3c1178afc954b07ec0ff8bc2951f0c0c2334a89978e2fbc1498b3487470e8c1904a7f8ac2158c245833a94fb11544d14a75845e2bd2533c5010641) (ReplayFast.packedGroup 6 0x1a8ca1c84190d8e12ac4158817022a2d8a263c4c712dd16863088619109d131e1aa870d0c9e088c388825f0a5e141c4b388f30082143c01d9171104a41bc1e683b512323dfc46d43558c9e088c03b807500f201ec8e48fd886a7231c28e88ca861b387c0b14263807a010425c846283731ab431240ab80a2013430185f704c5003e069822f03721d943b087a30e7a0c3400780aa847f01242638e2b0b4208fc63c8a0506a618843138ff50b9a388472d8e31045e214c4288ae70ad2394c1d08e4686a7168426383530c3a2bbc1aa8e53009238ac50285a106a618747fa8e21047e212463c4355809238ac50285a106a618747fa8e21047e31e426383550cd24ffc7188e5b1c8e08bc2b4885086a7011468f84c714fe0d4c72d8ae711a90d4e1a98a05047e31e42d085730aea391c7108849871221241178e3091ab281411f8c7910a602a446a4353940a08fc63c80491c56131c7fa85cd1c42396c573893b11aa15a41a993ff1c8d08fe2d080451a3e012471584c70792394c57b862f047e188c3148e210b9a396c5738af11275173610383590b3e173257bc0452512347a1a9c35506a6394c1c48e46940b011468f8e410b42090463c8e1702da37fc04c8a05059a053a578c56915df391c576c35327fd29fe1e48e528b43011468f8a7f0182011468f8a7f01be394c06e8c791c6201fc0248e2b098e07940f5808b035616842cf8e210486396c337822f10a62b9e32d8e3094ff131c5b680451a3e29fc5b583d9013929fe0228d1f009238ac2638b6d16d6095c93e4a7d849609aa507c65b069e437a502c16102ba35ec0768dfe9347403c8b781e492fb4684053929e9297111422b869c8e9b1434a1b8506874703941d180ff0e9a03949748bb68e9b03fc072874d064a21fc5b9474d87f2039407f802524aa2eda1fcc0e507472ebc06d8b9a864b00ec2b2856312f903fe07f80d301ca2e6a07fcaeb01cb035c06c894b15de2fa4048925517d50236046819d01c9023607280ff011a29f490e832507464832192c9a314fe268c50785eb01fe023490e8a7d16b617ec1dc80e50e9a04b401a8385064a30843e7834f17d628145b3820107f2011c7e64a7f81fe023490e8c38934703fc046835d0abe15842e7807f040e268a507c0e501b2035c5f449a38bd603fc046921d14fa2d6c2fd83b90be617f44d183e10122449c06249a381fe02344d185611f1e12e4032475f964205ac5c6474d81fe023453e921d16810c9607f808d243a29f456a80e4811b039407f808d0abe158c192835f06420eb495a845b15ce03fc0468957064a0d7c57680e50abe158c19083ad249e4ad422d925f086a283c3a6834d0bbe07bc104875f14fe2cdc7e74a0f8a7a283c9214aed984a0c92573cb3f02c22bea507c16115f125460ae8af8928717cc2fd8a0e8ebf03fc046895701ca157c2b0856306a63e3c8f9832108da10d422d8385075a250c927875e9287023407f855f0ac60d4c19083ad23e6116c4ab80e50a7a490c5768af88ebf04d45b7874d95f2058459d432581fe02344ab8ad301ca157c2b18b2d14ce1d344a18c3318522c0c92280d9249a0eb45a48325064200d421a83531836012c399875f0f9e056c5ca494381fe0234533874d01ca2cb44ab8ad30abe158c573843508b6250c5fb8bf515e22ccc29e80d9075a00d4190835317e6012c399847316b2056c3e78b7a928703fc046895715ce2544533874d01ca2cb45698af7008a250c58f853d15f22e9c58e4af7811a03fc22d843512ae039458b8c1d167e2bec06c8b4b15ee056c9344b17811a03fc22d895701ca2c5c29e924315f22d2c91f4b17811a03fc22d843512ae039457b806501b22c5c28092a715f125462f9855f0bd615843378b809287157c2b080651286254438c8898963f2bec5d38b1e95ef023407280ff00d21f5c25b8b3f15f6056c5a58b8895cf03fc0468a670e9a0394596895715a6157c2b1832523e60e141d68af715f62be4025853d01b22b9c09c8ae5006a1ce2573caf700962bec345869709462b9c23989072599299e5338b858402080c5f14a6783de15842b28bfb03ea07a45f0474d8e9a039459680ff011a255c5698aed14ce2cfc22d92d5010a3f8c0ae8b8894cf0394068803301fe157c2b1806502ba299c5c2843508b63f3c0258b38970b255c2af856325aa0c940428385170a1ce4025922b02722ce25c2cb3b1fc62e123a6c0e501fe02344ab874d02c2490a576c16101c91d3607280ff011a255c22d92d5010a3f8c0ae9268811b03940ce86970d0603fc576835b25aa119421a80e50e9a00cc068815d18562e3409a874f16422fe4022808d18720d441018fce811b039434b868301fe2bb41ad92d508ca05745c6874f164202345fc80d10abe158c1908385184a2e8c5f58bdf154a2f3c125822f236649ea3a6c74d15f92e064a68899127d2bb661580e51842036407f855f0ac617ac3a685fb07720c841a9833d064a10d4912813515da12bc3e98b9715fa305c019804b170241f25cbc0ff0abe158c2f585fb07720c841af8c3895db039461080ff0abe158c2f5874d0bf60ee4190835306be0cf40438085064a10d45ad8c3915da2e061018bf895db11b45cb92250abe15945c0803315da0734578829120c12e5e952922a970304d406c92251f9d1d3607280ff07461d3406c8c2096ef))) (q (q (ReplayFast.packedGroup 6 0x9420dcc70d037111d614a8217042621020dcc03d12dd06d636a85e680d736e465e81611d7900f603582db10aa0e1c23a803d04ca065a01ec5831126215403581b9036a00f22c1c2d900d500f601d803f195200f46d581611d41156e31783b68a0b00fc02093410b0e181c98e450384f246ea035c06b12cd11d6035871512cd106601f804126f101ae1c382f300d5098e7d28773046501ae452826308324c0403544198d4623ca1c3c29510ed0a06305828086a71a8c980428185d21b92131c26300d6194c3708f9084c700f401d804104c6118c49d828111b5098e131841908ea0a0403586370a02232c46383530d7e4112131c28104c6140446d42639f5a1a7c0358263204620947c3806b0c6e24246ea8918850301ac1c382810d3e408a140c06b0c6e106428182811231140e23a8908870f22944128f87052a418c43b406b80d6065a11ac6170ab606d411a8f951f4a20b43b883870ffd08d63d5882b1f4901ae334806b11aa23ca035c29510ee1414035884f213220947c39063108501ae0358669046a1a9c7d288251f0e418c45042358a0602a484c88251f0e418c41687710a06083c30b8235036a220a1c3c387046901ae2818385052a01ac16588190a0a140c1c2806b0596185c31f8583109e22d410786148b07140c1c2806b059616843509015213220947c39063113501ae0358017002a006c46a85828a0b08b42828041038e1682282c6690eba175431f85050a06185c87e86c111491d7635086a50d4d17562828503052a216c35286230c2e00ec01f881110be090c13c820d0f2914161758295007600fc282881110bd1416177875d1135140e3348295007600fc28185050baa4ec44308885108e20d4174876e906b230446a88cf0c220a54430803b007e4c243b7c81111591d7601d803f102117562828669007e23b4469888f1f4e24e4308875d230617523aec29510e20bbc45145d58d4a0a543ae88708b430a5416582d70baa1684420909f0dcb085c54d45058a0a140e3348295007e1dbc28188ed10e2234c7d389390d42405416588b68c2b0ba437245038a06235414a82cb0c2a2066437885f10ba1a84a20461591aa00ec02093a3119e18544564503814e0a5443188c10a0623a435082cb202a22ba3b7c619052a2064360876f10e2223c177863f0d4a43f240cc8a30edf4ec446d46a7910e23544464669914a065c14a88770cd2418c41b907921da00ec02086a727462212353c6a321ba1412334d063106e3e741778819106e41e47d2803b007e22ec40888548bab0b5c16588448a0b0b5c42a4503807e01043138588897318dc32f432d9f4a2d347ca432b854631ba14ac4b9065a0cac47986a3052a215484882cd032e22ec81188251f0e1f74452429589720cb447986a3065600fc02085030a1e229436093eb11760b2c44982950d0e1a6c2828919058a13cc2f783770b12236c3b789408a0b229425c832d11e620d41954295914a12e419688f30d460cac36093eb11760b2c449827704461864810882f0eaa005c00a82c90282040c14a8167036a02a44a088db0abe189c9ed81508a0712e430c88a5065612e419688f30d464c3a25cc50309720b6c42a44b98a0612e401d803f11ba215c10c862f0485140e4b384b903720cb401e803f11e6236c35382d9112606d416788bb020619a448c84ff1b6512e64b384b90a060b6c42a82d90ede224a281c967037306e44a044b9865a23ca23ac03d0082108c25c8466883300f4020842509ea11a2196ca7f0a0a0cac01e8041065a13d4281891912ce106448484230972119c34f84752189106635f841d0a3a0a042ea86370d42065c46a8940865b29fc282832b007a010413189090832250435988d508d20cb42128aee88331414131890914fe0cac57389670e2610641968aef923218dc1404ae794fe1414131890906561a847d690b3123129fe282803d0076010453f88da8adb011c86c453f85b61c6a289c1b50ad91416195806515ce14144b39099104a3e1c28d91791149141628288db0656019435784191232144c1b58715065a18dc1f590ef1212108c29f87e90fce41247c390330cee3d72573c32b0dea25040dc88d50e35141619586f50076010428293a30e3529fe28084631277155c1da48d5807e010435987a38c3a162220cc425007a010435787a286571064195896e8a0b00ec02085050c560dcc1dd485380ee00f4020807b0cfe214a3d1c4fd08d10d5630386110c164d0449c432b802a005c46a814f02a24efc195853500ee00f4020807b099a0d543d1846291ab0cac29a88d500ee00f4020807b2556133449d84252886119a49dc03d008201dc29a807b099a118c37084350a120e1449d8918940b368c650815f1cd924ee00b8077023a00ec01e819d217a3f5c0a285151cca39b47388189214e0f5c73484730f5d0cae46a871106552356386896690a71a3436584cd08cd05f60c2817d1c2d21466a181811a15212634d8468902f19fc34684688f4701dc01e804100f6109427a93bf09c213348c9868708cd1e1673291991c151d967558f010ad23ba239ec51923951b5e6d293851cdd1b1e776936f1b4919a60a38784883310644b74625826637122e6c6cb2361131e73684391afd10662638077002e01ec47988bb0dae1c3c0cb88a504f61c4426789270e1a4aac4b3811d1212) (ReplayFast.packedGroup 6 0x547f04031802a00c2044c01501111b9636f86dd02a51b560f981ff1e510c2618482ef05d22892369c6970f3e0232368c6db278d1b0e13081008d731a5c34686930d0a4f5211ac6d104691a9e0258b7c88fb1a6c23e4661806e1cd22bfc6430afd15e6300857888eb027c23a41f18dbe1baa0d0c1f103410dfe10392ba807b0dfc01e465f83e24b0a2e6c52d0b9910b621693de855710b415546338a5e1caa306c0a72219182605386b8847f011c11f45a18a5a1d122bfc373276d15e62f890e88abb1b348e945418d4a4bfa21dc12b0ea10b7601c90ea85ab494c04642d384324f920e9c0a70af10086026805307be143c33486c3004214cc1be83e125e6190c32481d3124621cc4828ad905e6206c41c88370f921e2c7ce907905a6258415e82cf11710af60a182bc85a70bcc169867522c22912169c6e10cc2431446b83b321a20c0c21d88ee83a71b0c0108053009a0f7c299837d07c2192431992f30a1e0b540e988ff10da248440e883720f20b4c811892e85a723fc35f82d31116140c16788b283a70b54361802100a601341ef853306fa19a428782dd0dfa20ec41b883d0fea41e43f590230a820ecc1818fc103a624344a3919521a223da2a0c04d00a61b0c1ef802105ba143c37e883d0fd615742a088c9232a23122aec04d00a61b0c1ef80210a660df416a82dd0a1e1bf441b9079204620f43f5801f003a4aa40a782cf0a82237a16ec6c305aa0084029804d07be14cc1be83e10c92240ca0e883720f20b74811895485bb1b0c029804d07be0084299837d07c21924481941d107a1fac287855c85ab1b0c0108053009a0f7c299837d07c21924287867105aa24847ae8837107a41e43f582dd12aa15760e9854111a10b76a1c86a10a8223ac49b82dd11a10b5633a86c30042014c02683df0a660df497982d511fe21b440e82f310721e2c8b0889e85ab19c4361802100a601341ef850f1eba20f43f582d50aba1504464455d8ce2014c02683df0a1e1b0c7ae883720f2008429981d3121a50e435088e505ba24022a0c3eb0b410b563388053009a0f7c28786c31eba20f43f5850f00a6013c0ce8ef51c2a11cc2a041d380a601341ef80210a660df433483b905b615fa010c0211f5e1a9a055c16b1a3900860e98faf0d86013402983df0a1e244446680211246190c1f082d512420dac055886d05e6206c41b9049227d02ae301825c8043013402983df0a1e008405592f285ab1b349bf4021802a3ebc488801f003a008443682d5124219249cf42d585e6183431b836b0da6157440d883b10464fcc3ff892f1166083c16a884c83a71b541b990d100a601341f086490c664bcc37c8faf0d860f7c28781d310f201cc03885cf12a645cc41d87f30c3e013435e89450c1216bc3ed865f0496359a0e9c1d312291b56029804d06e60f8432492f31f5e1b0c1ef850f0d4e2444436892111ce0bcc20d915510351b0e49a86c30ca20674324805111023ada361c04d00a60f841be89350d4f013402790a3033a4292334c5e90bde0f82330c961213224f230ac177031238422f3c1f31eb629f22d0c04d009e39446af81710a850b761bb90d085a70b4c16e88b30f7221322bfc06d003a02c2282c17702e6347a1d4c3fd219a0f7c92d83a888eb005411392d8883303cc8e190e6847b08dc11e83db87b60f54302429f814e0a7a1c3c48722790d9e09e894b12f90d56097829305610a561c4927a84eb00cc064872084df020403f85d084c71af455b42318d462a1a112c6a520f506e61a3834f1ec901ee01a803318a501e629386dd0abe189c9ab8e4d0f2d01de04c89f280eb183c10782650461010600a8695100641da01fc12b02523d1a01ec2250186028a00cc22304b5005600a801904ea1e6200cc0191176005416b85e7007a11d401f829510ee0b84452403f8df60ae201ec0191176005416b8855070e00fc4058041007a2502020c015014e18e41328505128100fe7ce9093114900f601f8041002a15fc01dc61d032d00661658014802f180c1db4015807a0a5400a887d002e22f40dc89751126168400c896280370dcc2ad4017807a168400a8963112600ec00b8931003606e401e89750c160a5443e86391f4a4c2c41689490fe6198432f83eb0b5a1064470403b807a0a5443e826500370b3442c4017837200f400a8975052a21f4449807700ea00ec020807900f6005c47083fd06e60b341db88590c4e083c7d290b91f11005e01e85a1002a258c44981b9007a25d414a887d059a098c42c4015852a21dc00b8015112606e413289670c16006c93f88ba80370b3442a40198c1649fa00bc5a1032d0056388803f0082005433f807b0b4201e436485d10b0e006c955833b0bce0d5444986a50c9a214c00b852f06fa0f7481083e9105a1fcc0cb82950cc218e443b40179232249c44986a50b424084415882520de065c44986a5002e09bc54688a51212253c13b86c2802f0a542ee86390e12219200ac64d002a0a5403a80c52236143c9de92ab0bce242403b8017023a01e414a801903ca224c3528669083a0d9c2d0829510e218544514367803601ec3059023105a20943f9906f09a60d9c2ee826f0cc216b41f4929507c119a614a886b0c2a227231fc1770312381a30ac2ed1369179e0dc89668bab0a4c75045a1807a1c3c4b7458382c2056c6404251842e)) (q (ReplayFast.packedGroup 6 0x15a245ecd970cb636a245dcebb0cb63b5a2b4c0370ad20d2c909427584ea1d0c8e348b98096012471348b78092011468648b59e3a07f47a548b383f6080c791489f808e04ac43cc20310f1189641c862490b337ec0b98e888b7304bc09681251c1116d62dc85b5159d035642b885902ee05cc68440cf819e034406c8cc0819f325406a8ec28193227c69980c91929032e06580cf116522be4578d3c819f03540678c3e9167327c0648d3c8197034406c80cb189522be30a8edc915b05c40ba8d4e914b04cc0938d6e88f311e43d748a3809a03740444881a35a46ac6a64877910221dc67948a19a66381c0c58ec8913f03440658c44913b0d94266489b814e16447ef85d090ab01341ea83d710a9204e6d08d7502e2340235bc1291025070634686b70382109a2b9c5730c6104c609681309133033469e48939aea05cc6e6488f808a345a446c0cd01a630fa445c17902e2396a443c17902e235ea442c17118f104c609881251c25220e09381351aed22060b881771ae121f62b285eb0d32455c14f484f81be213a43cc351201521de0b98cfc90eb09241268cf88887110c908836108cd21ce24b812090db1884a0a486390da2ef428a886d177a218c28d8b510dba1b6c5d08ba5054628ea431c86d177a1b7429a86db10c611b43e9486390da2ef45d88bb910c61b7429a86d90a0e11345d48509070a10d436d87af175a122c3e9486d90da21cc29d86e502b62e1a439c86d0dba1b7c0ad8153172521b636e86d90a6a21b46138b470a7a30c45058c3690db1b7436c85350a7214ec4368c1f14162cf2438c357091621be09d84cc90db14ec611486b8db61b7429948658bd617ec1db4863977a14dc5da486180920114698485f90be3ccc0fc8f1c90bf07ec0ff8f1490bb217442f820103e63caa42fc85d1e4a07dc79a485d83ea080c0ff8f268923124435c45478a8e0e942f1485b8a36019223ec28d08f90fb617983ec90b337d473281711a4d215e42b818302da05fc68548578f0a05ac0b48d1282fb21440be816902de347a428c85702fa214242bcd231bda062c738400f9a6634bc6a28d31001e34e242ac3010edd214e1898030909f0d6c20a46ab8d56463a20ec41d0a3e1352426c219108f157c314860480831a640204845814e4f0a421c42509fa449200ac04d002921061a88203259920ee0d381c8907304c409a81371b3120d62fa85ff07c120a62248506904f326c1178ea68af715ec96e928e82fb05ac0be45178956507428b8fc29047361c7328161190920767708dd102b63a2a40dc1ad03d1206608990a502d205c46954813825e04cc6b6432b865632aa128c26504a120460af815d1b351fbe0a1814514b11f4e3e987ef153a147c559480d98ce333c1498cb690170dcc401c64907c11ffe7cf8a8a8ff701441038088881306a40e744038812100c04447f78bde17a490247ef8a422a52177c2eb05dd1f6e178898085df0bbc51f47d38a36146428a8a9885df0b8c53042e9807200dc0198cae85cb0b945308a3f05c22772172c2e513820bbc51042e585d20b944dd47cb938e0bc44d947c385c60bc44e347bda3da096a3dbc44d27351ece7668ea50526366a3d8c02f0455186e6ff81711a5906d6109861b036916f62b4834b0b7917664fb8277143d134e2ec867309a51eae32191f08edb13940a846fd87020e0c01846d188561b42354c543104e1ba233bc69d08c21976181808c8c2716bc354430f948e28b41f58a3e8027004c18745e3810a44b22c7cff50b1e3f6a2c8c209053d163e2df85808adf4fc4232410da55213c4078810c86870864a0040e9808e03a41a190d68a3b080450744b98cf60aea239d1f3075110fe856925d274d0ca61b5901b21890556132934280f302d405b8025230101860198037007200d46d98c55075a36ba02fc093029d01760198037196232cc2398c6e80b705544a6893f00f21c444b689070e2e259402d88f121a6236430b858f0f7620b48c4405b8e2e259435184b90d4618ec35e89070a6a000c02d805d00c2017c2b78917237a236430b90c50dc610fc4168825096a187c7c387d50fa61db43d8905b279e0bc40eb407982aa24fc19488f10e2e259403c89170d4615bc25cc7c91056408c21ec719032d01e638b896502aa24fc194843d11b20ff4313846d09ee19747c78078887b23c41c6c6a309721f242f143298e2e25948388fad11b2245c30b836b083a16443db906f09a61474388896c82ab253438b83290c26259435081550fee1ef43e58591122e0e3425c8fad11e10e36309871712ca05543fb87cb0f7a1fbc3e186a10a6a00cc01c858f11e20e441c685dd0879163e2c88fad122d10f602d805d00c2017c01c8035087e10f425a86770fa61ecc3d883f70b5e163a2c8c0330072464225cc039006a2d72194c94d0e2e259446c861102aa1fbc3d58f870f86203438c87111132065c4b684b920ba164440986fd04920ca428788750ca243322b7c41b26f5055601b80390d4215ba00ac01502a91ee600a892a8f6b00543fd436f802a0dba3cfc01526451e6600a87b48f2b005488e4315802a0c523b9c01526e50cde00a83368edf005496f475d802a4b6a3a8c0151e611d1600a91e084cf00541334735802a2c22395c0151f011c8e00a87228e13005482f4375802a0dd2213c015084d1bee00a88288dd7) (ReplayFast.packedGroup 6 0x22e4189401b803610a21c1ccc102c236f2189c8d502ea05a474041bb919a233c78981fd1e69055e6468d8f02ba319200dc3130aa612041308653089e1144220801b0886113421a823b0472090488f83f522f60b5c1668383012610341c2839d09f606ec0ab8fdf01e616d42dc85d30be61a2c92b89270e0e486c1e845d38db60fbc380860487070c4c2a9865305ae1134227801b0476447c120823908a21104221843507060e141ce86290ac217cc345808d124e16d438380e52436174c096815b05ba2e0a314c6db0c9a18121c1c3130aa61bcc00d82610882142405983830a5e13ca1e8c3a32456023483e82dd0ba61e445ff8bcb17e62d7c149927280370c4c2a9801b0c8e1584226844f0db6194c37991c907a225543148589046e26ec26f8ff10a1128fe2c18d829447320c0b08d848ab7365c6cf8d990ab636723a4cc9b193a325c64a855b83fe0b721e8d1c9089a4e741e283d10ab61b243a44981879a4a6406a4481810e120246dc52f0a11174e0468b39166604cc16e401b8ba61934383868b0626174c46d8553081e0b34130862f0db6006c1b084cd100e04ec0a986db013a0352490c15b02ba31a200dc31311b6113400d48db8626194c2a984410de6174c2848921059a19341be84db09e650b49ae833a8ba70c4c379844d0882113c2a986db0e06174c042808706ca0d8451f82d702b2253c2ad8749a77a14222e9c3130aa61bcc297850906e6113431783b7079a0b3426690bf0adf04ec06a4367958a0d9c57543878b72033c4649001117a3bc485e80470e910d9e5708ae502b62ba21abc35706cd0da631491e886af0a644c043138e2219341c383130ade04f454484cd06ae136c1b483de8adf0c4c1c38653150e19fc34686c9102e15bc9088f8f11b650b41b4c373254d0c4e3268387062604f426684db0bf617bc544835707be43dc04382610db60b5c084802b03d20da404e45af8b5e288a189c3870c9a1b6c32988ef04c22a541b9862f100e136c1dd8605099a0c74189821f0436020c03785d3006247449b08f8f013a1c7254ccc7702c235e254ac6530d86098447783870c9a1b6c543867f0d1a1b2440b856f1f1e133446d942d010617bc3019297264a25f404e4a8d9e163b1c32d8efc950f0e1c88d4a118c9a3bcca1643878c9a0e1c54386830bd617ec046921b0da60c0c5448a10950f193436d8a8706e62a2e31782390c092a1e13089c18166090494945c3a52608e47f780b2870f14bc381864d0db60e1c1b9862f12de0eec54483cd08a623bc94c903514fd0e1e38186db070e115c09e84cd010e170a4b3ce151dc205fc73745c385ae1cd44c04387870e23bc32986c30a5e1c0c32686db059a054c54383d7047a259c24489550b8627042d54a2d82da05cc7004967a67a259c32d8a2d00c92a1e29782cd14ff054c06a4a7da4362cd243bc87702ee258a398c7310efa09ac124824d1a61297e0b08ce294b30a8c8064a478266402a3a4c0e70e9128fe44e84cd06ba4ff2516c19d1df9283e00e814e93e74b3c05948a5a67a229432d89759dfa25d474948a59e163a740ad8de88b7322942dc49dd8db64dc24b3c967138f36a4653815f1ce527063148343048526ee11b9122936b067403249b3833e0ed24c8c15f193d260609e90e292fb4724327922292eb056c6ee496f8c5e0ee24b3cc8d1bd1258e0b08c4c92c3082c12d895f834e073a4aac8f326b1254e1468030929f17bc9be494d8062109c1804947928e36822eacd970baa3aea4a5c17b02f2355a4a4c60b0c1e26423f2c7e515b5251e76782931d5525160258049008a35224a0c36520d9232601a80390066317a0acd2b102b22322490c5570d85003e0078c3e819f033c49041b98b6606e47b7833f1ed124fe0b981711aad223e025888e927b07fc0fc8dac8b7316e46b681291b3124ee49d816d02d238ba49dce7902e637c249cc04b008e3922479c3650ba64b9c04188f28b6b194c2e485b4926f05ec0ba8e4292630c0c046929721f124be0f781eb10b924ae19d942c8b6b233c2da8f35119b233c46649278ca615842e4895e924701240238e04819f035c0674921819e036c0698c9e923300d401b803318a9245e0b98dd2922b3af4764818d1c0d16be2d78a42922324440b4816f1cb5244670081751d3d22e632d88b892130f7c1ab88da9203297c56889a091ef3b9432d8edc8b6f35142db8e1891e70d5c81e48b586e60f822dbc1891dc906e61a081b88b6716dc2d98ace916722cc45a48ef8d061b4a476c17302da37e2154c2a91e8238ec1528f2c85530aa471a82a11c510aa615182a91e5123ae74581691c7d1e1615182a91d65035606a878490931a1c42448e99d0e05a471d48e783fe07cc75948b9917205a40b78e5291c3381c32d8e18916f011c45b48df82f2342246ecd190c2a38ea46dc64d07c60f7c1bd833a91733a540ba8df89103011c45c485781ae22023c2c78510ae348c0c48dec917b22f46d048d78542381244cc899110123566f8816f1c61234e0b4817302ea3a32452c12d114906f614981bc91a307e40ff8ea29133036c44c48cf840207e40ff88c71e3d11e66d084511df9040606380d701b603340698c3f193631b464f8101070a0f341e48ca508f23272466c8c71189232e20481cf1193159434e48c783de47ec42e48c583f6080c78b48c1808a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b16602816d172523ae5a188eb177118fe6a5863f1a1e05cc69942bb85d60aea3e5c2f305d61f2a55bc17502f2347254ec16f02f234aa546ca8d02a5258624383cd07e90f3e1e78015250a02744d98960947f2a7479c47ffa52628fa15dc7ff05752a769ad8ebc83bf077c12d49558096255254ac5f50bfe0f9a463c5fb160d06ee46381ba951b1b7c8b14a8b98da08bc7014a87993208bc7524a7b849632e252fc85d23da231251fca8b0161288e34a869906ad28461be92a8941f1acc7c548d191a23a840fd8eba9367095c7fb499186120b864c88a6d05c2292a4c8c30913d525be52f8dd8839708ec7ee807f0395258e16d928883430c0c04684550ca602ac45292a7251203747268067128208b43fd858b034111ee953847b2511254e2f485f104b5249e7868ec90cb63bfa484ce611ce6196c73548f391e6036406b8f3c91e73b2406d8efe834306845a188eb82b62e3a0d0cb2b103a3b4c75b8ead05260a840d048bb91763b3a460cdc11bd6196c6ef48ad8266049c71b48a1859a4424164489d825a371a44cc6ef0e351bf637e92a8911b2354380865b158a2a3243fcdd71bc234044608db090ef1dbc16f81d112a5215e06f90e69093494453d4799941e1e6240cc36523d217223d8c5090a1a1d2621284f28e0328fc785437986f24d7a36bc16119551b4e36988a081930f4406446d3915a4d3471845b59bce35540ba8a988b67288c0ae815b18b516ae2d58d8b124e39aa2d5c5ab124e057463045ab932236821c1c3831d85160e0b08c508a230a2c01844db950e3b7222bc39b0f620c8a0d5c1ab03c911062c18e5e87eb21fc56443d181ae22321b7c62f12de11341db435d8436090a1a1c85711310c4e1a1808b048506b60ae8ce6833f115c1ab415780e601bc266410186c21052055c1570dad01de91f8b3a80370fd440c80ab2149003e329864d0e021c441308481035a0d8420a8373001e103c00d8153261a410c8e482c7284e07a403b9127018a0f9a00dc00f0e2206b41b0865304c210544b184810e021c34326801b23921c1c244868f2182040456882df053e072c01381a712fa0312080c711062606b2007c711035a0d843298261082a0dcc380864d00361b6c2978703078a0f341ae930d02a609849688361099a04ec0918653082a0e144b18481086a0b1416382cb0eee07248f581eb12323e9c244885d001e151c2268605011a0e8c48082dd07a216cc60d400f8ca61224266813b024610d4477819f0c8e2354857810110ee21747fc800f0e92093413a435d835a0f34388831386c20a162b784cc835b1c04388848104c206b409e91ef08a20a1444e836f11160d7494187110e1a0c4c220435d8e2206b409e870108a2227422b86db0e0625ac1ab41ad8c9a194c0d6835d09b6410c2888373239250a226dc7110902098432691f106fa439c1ee84db22b21b24a138fe522524d72288c71109020984386870102a64c3428488ef239228440f4912888f31094a1e435d803606b4329835c888314242da435d8e221204130870d0e0219348e4870712121224347868d15b250f416f829f06ba0dcc86083dd039600bca13435d8c9a1c1c345868d0cfe47242848a1108d225f47c7860307b906b62978701035a054c388826100364b4494587030e1a1b6c32982c5070e223c1ae88f30d661b4c8578ab715650e1e1c3844f08821134432869c870f23bc4d9435d803606b4388826125a24a2c386888f156e2a320e0c51111d506b61ae813b00de0214381852f0e021c4424082610e1a006c329838711e612242ef86b3035a11042848fdf1f4e0a5c87d41ad8ca623cc3598a95088a02dc32686db0b5606b44248469153a0b7c14f808b007a07020d6c19f0ae606b423c83db04ae027223cc3e10c061c2412f91d0870f0d7409d8387088b0f5c06a438786ba04ec380871104c2006c222844d070d11164708a2d088a24ea1aed13d0e2213341ae826109020dbc44e870100360e1e29787110e1a19341c3850906e60f84944847911c10e1e21a864d10922a7416f8291070e0dcc9c983b4870f02dc55b8386953b464c2bc82c8888b196c54e428588a2222c2228457027a19340768fed15ca428c986904302a20a1438480991fbe509c1f04ae59116054a570c1e9224d2b663268ad09423193436d8909013a03142f7802909b6509c5084ad18e0e1a2c36d9075050617c404e4acf9dfa2b166ee816119cd2ade857817315312ace70a81891a811b4e8ce83d525120fbc2f5808d0da60c0c1db888e953b3a4c0b48e50945b28b474781691c85238647088f79dba38440bf8e6a91c3238454d865b11ee05fc7394a9b9d7a05fc7304a9586e64342543ccd302c23732445c425224918a61178eaa86f3222c3148d20802f17c400b40a386f2028a4a0c941258d206e7ed881b053d11e62c184790cb6248251fcde902c233c246ac8d51d8d258e2ab8a8892ab011c7254921924225546c94583947e160c0ae8c5892ab0584648447988f2249c630815d1b15249e0ad8161191111e67358c9f02be11e2488c9631a05235666281611b7d233e2f585fb076523362f585fb0775214e1ba8853129922e61148030911f138428447018e2210a200dc7110035191e023888e8c5305d46b445d38096011c70744cb810201f426545b59dc23c240c68e1487eb20646fe43139222) (ReplayFast.packedGroup 6 0x51c26b84d50bca19ec2524bb18d4a3c1a5d2c31d0d664c8233bc68b0ced25be41b90791ff513b63a684ec8b6716cc5d247a392de3bd22c0c5810f46198c4dd41ad835a3a4a5d7d20b15d12b5656a8bb6975b1bcc0554bab8c5a2ea64188ffa968b2eec5a281611601208e37c924a9023208c4088c9902b631725d3c4ff26312e966cc8c9702be398a53dc65b0e010a2e6748ddf02c23bfa113c227051606c243ac87502c229ea5d1d2a701552e86207840d0166025c3a44b99808a09d205ed00f01792e5e384894c96732ce4278446991de1ffc34984688c531ee43148f1f03f23cd24e0cb97138202da5cbc3b10ffd2e5616482de96731b742f785f706ee4d1a0b4cb3902d23b8a5c1c47108de383a5c0c1811cca06346f64b7f8f6a04c46d14b7d814e4f52547c6830d2e2a3c046465d8cba366a5bdc35923ae1fea314c2010c512196046830310c923de7698da505263ab233bc6830d321a5c33b4819903223da5b9c9fd095627fa32eccf5030635fa183c62f060e19741db485990b239b476f817f1c252dbe2af86b307dd2db6046830311992dae4268219240d2ace5598d348dab07e40ff86d523da3c6a4e1c9c316d63b7a1adc35b21fd2dae4e18e6d030634fa5b1cf0502da3d625afc047008a346a5acc5ef0bee19ba5a8c177030639ba59cc16916712d36231835b22652d2e1ee92f907bd2d261af87fa968f0d441a68f78963f388c38d4737963e1cda4edcb4702da276a5a3ce8d02ee34b20b4c16911a637fc0bd8df495a317c42fc866e830306040c38e0a9567398c0c18ecc94c3012c0228d3a82d305b40b48e4090b338f442c49c393863a240b58d58938705b40bb8d28910f221c6824885994a221462741719aba39040b88ee28bb3270c2ec4a2195a22acc9d242ef85de29841788a2087430e84a104b43854610ea59fc12b167d2cf60708b3d25792cfe09b8e0896672ccc6b04b3da21206ba59cce7102fe385a59bc6530e352cce6af853d1a812cb657693a91f1d2cae3159394964b1944426498d81c210324c4c081281925ae4c482e3131916be17882eb0b5d25864b58960963f05cc0bb8d1a90f304dc43c49cd939a12ac4e84b1d84463e1258bc60525261ac2588cf571ea614f47704335866a2532584c637101d22b61be84f0807f22b401f8e148b7b16f458485390a763dca2decf031e1214dc77e41fd83fa16f2586c21b00612c267bb853d1ef52c1e07693cc912b1b7444a4b039ba63d0c1498f2095f3350c0c48e168c37199430d4af7888223440ff85b295e302342b482dd17950f8e94480b5257a025c1f144118822038a577c5070a1211349d14a9995323852488c9111a812bae65d8db702c23ada574c19f234129de53b80a9133d2b965728da7194a057c738496b85d625aa573cae714f729ec124824d188529ee53d8c4895cf21d40af8ae7049209346924ae79a4e092c73a487590ea36d41258cfc95cb2b946c8815d18cd2b960b0815b191d2b663139320917303f40e888b90591186e335860486bb0a3c30d835c929f253c121821f1299259e1b283610cdd07060e0896695a32b440b981711ab52b4671f81771a392b261a083471ec5245e72981731ea9035e48b8d7a81a3035c0688cc6958b08040ff8f4c916722cc76380d3194522ce06b80d11989217645991ed10b92ade046834b067e306a543c5f30abe17ac2b282af0cdd29f62e3917c94d3013402983de93df0a34161879493cf35940b58e9a93c70b0c34e4815950e3af2269c6e909a61b9a31dc63b1029270e13d827913dd26ce01393d892d70bcc4e1496194d20b9c4f3494193c62efa1b7c37306dd23b63058fd491d3355455b8e5902e2359246fced71d720a84772485b830a34da0d0c65310b60682428c33910151eb60b08cbe8c372114950432f8f5a0cba0bec17d10a2186c0ba88de91c323845de8b75030a2c42470c8e1172605e458648e182d605bc5924899a00e141a42dc6f3144518a60fe820310ba4024789456f86e650b21e7cac5177a2dd40c38ba486af327c3148ec283433ebc0d08357097a4aac47785610ca6157c2e4868b0e360b648fb8fed15a225aa1abc1a106ae1c3416c82cf0b62054c1e7885b15910f3e4b0856e86af194c51141a19f5e4aac1e786530e36226436c86f105b20b3c0a9856f0976108c25e88e106ae11a40d080d5090e21c41ef48e1914a45444da88e08adf468445280ab0962258c2b7481991da23a222ace9502da3d521abc45506ae1b3440c43cf8ca60f3c4d992ab12821b3425e84230e36226436c8a8d15b126ce1b084cf26ca020c2f1813b0c4e174495590570e361b6416d82cf1fe2054c46280d492830d84137894108290f3e3298a7d084612f4955871b11321b6437882db05b20b3c0a989b308aa454408490d501aa009406f83ce95b3500c568c0d5079a0f249434a7d86c2194c267813d02764aac38d82db059e054c06a92890155288e955871a936711a490880aa8c4b1a1c511412d825a18920bec14102f90556307815486ab07ec1aa48c5813626ca3a0c1250e81220e53e88c68f7307fc46247b5825a220a2bdc2090af5076e32181da8b4316843da442d809a1ee21bdc37b0859179e31c91488bc301242f341b7806e06da28ec2eb0bc1036e06d851c8ee71b743b94ac998062e440b68bba958b2b140b7817b16fd)) (q (ReplayFast.packedGroup 6 0xc4417b895886bb2cc45cd815b16f10c1e214826115121b0c2218468847b21ac1f08b350cd212ea0e2c03f0a661c14381870f0e1a21ac0a982df097a1f7c11e91f7038908f61ea83cd0a1e02ac22083671746141c11e862f060e3e9c04e8657131216920e2c3cd05be14cc381886b06ba1a0c2f585fd0d2e023439a886504860c0c593846103890d760a9835d03811f7e25e803f0a661c3416f87050e061c3c43581530a1e29fc8fb80ab08820d9c283850906e626ec7d386570b4a4d9c08f45a5924216941e281970db3196c2d546578b92248456f8065032e196c4da86570d510d7616f85070a121174224862f200a0d7225ec03f0a661c3416f822d0e1e21ac0a982390476090425e92a724ba0f341eb83d51c9a3fc41228b25011a1a042e48629007247dc569922b07461b649048b3f24722eca36cc9b5173512f601f85330e1a0b7c3828153097a29fc34091d90b851a06547850715a9170e120886b0b8512ee1b99346890b2dac8f64095a746116c9d3403f82a6025425d8bad0db21bcc242815317b64d2c0ff91f7097a0f341eb80cf007d12162428bae897b054c25e44bb812a258c0a9868105b61bcc25d815312c61b643ef83cb15aa2cf23efc9751386019429e8b1116a23502340c09523ee258c53f44bda3ee035225dc48701a9082e08d80d4815f4cac190409582a60254283820b015e288a0d7cad5113a4cf442f8385035e25d40e08497035a308c03240af812a141c16f823902a6190c06e8ad511d62074726808f226a0f041b8806522322d445994095812a054c057820b815603768fb81c0815f054c04a82df045a288c28483850ca62bbc9d183ff08b6033c2d989c7088216ac0ff834d04e61f141f94095a5560b7c0a9871b012a120c24380af01ba0352057c4bb097a208c321808914fa02bc33687fb1862497444193fb106a0dcc1b840af84764eec10592a70166430c01381ec812b1c6c16f82410472315404a808101ba03840578a7f23ee125c89884630fbe4fea04ac71b0c86025433688b523ee2a3c8988681226a0dc245ac8b50846314204ac64308464eec04a866f016647dc0148b4c98ab1c6c32182df0482108c593839d074e02bc45a8c5123ee2a3c8ed86810ffd31460a98445094522d632186890d16125472688b506e102564118643277602dc059862325da009c012809524520f143ca868909451eb66dd87ad1d7d2dee5bd8e1890eb09341248874989b33246e181611d95311e6e981611dc52e8e2848ba2983f08748844a0597962b8c4f5906714d927666438d8902c239a24e3cc1f1409266e4cd826513b1165e049850b01661b74272826f0b2e023a490c921138d31160b08cec988730f40c18c6a980b35cc0ad8df68233046460241e78b3e079a61fc111021e01f495c489d987e04cc44e4c3f9da604bc6d2487590ea34c22b4cea10ad23afa61bc8eb226930ce3328b3c8233108c08c4c07980e3722618c25909864a22617ca8f08ce1a049494bf5998239ec0ae8ec283eb39f40ae8cc281d33b0464a8ebd1d763b147038e611d6200cc15081f5167e03a25f6c53b0a6e28125f4c2490e612f369dd8508973b14f41a383411ec12cee36f93aa86ab2fa429d8bec85530e8c04682731f8a1df41a3878f05522cec5fa835517991ed63298ff91f8a2e745cd861a82631ed40984c2d82c235c2614c24d21bd309e29b8eea98332eb438d4861a4663eea398cc191925023e11c808e88f7218439843af876a4d1423d83ae95b319fc34284a08d8f2d1c1a78f7c8d7b1af452141ad9a823bd477686c7019a0b7201fd34b007e01945888c2715b214f40d64ad99cde328c77a8e1500662b62613ce9719d605747814c238a7a378c0ad8e96981f0d341a08f7096ff2a641a0801185460042098c13116fe04ac6b647d1981e1f447ba834b1ecd3056073856c96f731ec0b08d7c852b2dec2cf826e800f012402380071c3631c471482951c4924f660a865b049a336a36bc1f9127a07fc36b4c1f983e318c0ae8d8c983f05840ad8c8a9833306462b815d1b0130660b0815b18fd28265048efb06923ba2504c34d068e3baa3b2c765128e2822608c3f1181f0d346074839988e33ec0b08d34825b04b441c8c10967f04d459f435d86ba1a72608cc111da13056699865b1a89304609781331b45303e1a3834f1ed53036966938906923da2605cedb1a8d1f461a483511ed112d61a683f10fa212d246bc8d71c112b6615180e888130b7c43b88b8835310240d48ad8981308240e44c079daa05846674c05a3ee48042504c03809601146a94bff869a1cca08cc111021e468408c44b5869a12d22f0c0cd0bc12ff6212846497f73c0c6a0824d13992fde6f18f0302c233aa5f9d233021e10cc7de4bf18e1e065a5f7c22f2411094653589a7032e27a4524825115b52f9e7f6846697c3056c6814bdd816a504c05b4bdb9d8e39fc0ae8cc497b33b4c7428dc697af371c769816119992f563219289215a0f8a5e9c627014a4e82360c6bf0d810ef6415882f0f921d54355816706060ef25e7c6a513fd263e8d29189131d136626c80aa9797285c3528ae28d831b0451a4bc9a5660f7a56fc7e515bd2f1e346846697831afc52a4bbf8d4629425dac24305bd2e964b78f8c89b315542d541dba7463e3c0ed44b98972136233dc62717491296810882520de) (ReplayFast.packedGroup 6 0x48c03e91e723ee002416686df1ea6004487383d7286219144a9861d090a18a47288f731e8a2d0c7b640119ea6033c3298e511ee6339c6af885d1e76011c5a380331851003600482c5058e0b3c36f800d2086190c3878533084644d444790af11aa2f5c459889d03fe03c4567801108ca118c1df815f0d662bb40798b59233a0f82008c46d252211fc2418a9908a61e8c564801081e30f0430d400d80120b1c16686df09c213a40a6814b0e1e186c46a80cf001a2b3c10d82390e0209cc5fe812d08c61acc57687a3009603c413e82450c8a1ef448c80da84fb031403e926e81e303c4857427389c21c0446a8acf001a033c00490af059a4a44078c5b904e6067403d85b9069e2f5c54c80470546036c8ff824901e109ce54c804702e601ec65180db05e629da11cc6630cce2cea10dc00d144249e45fe84630d662bb49fd40f195d647b447b403f9d9a0a9475a4009807e14bc00440af83f23c3a006c62127290026057803f0dba14ac1be800926ba138427380f111aa003438d82db04362b3c59586f10dde42bc11c86510c92258432d87010b92122458f89b3267d08e68578acf019e2f5c46a827301320f5c0a787a30056012c1a0827d0ac2157c9068b5b0b9208e213ec099029e03cc2dc802b03fe18141f7822b118a091436782ef032e16a41f58c09123206749048a8b05462864175830e84e72b3c9ae83e104e615942b0855f241a2d6c959823884e723549ae93cd25c6181401580f307de08ac2dc824504b2121414a85a312321c047c794270cb6036c0328817231a2d7a10dc03f0012138405780f1001a1c6c16d84e70a560f341e583c50f46086c2b2855f16da48345ad81050473073c480421b8e364d7446a86ef0de203241be86dd279a4b8c30283ef005603cc1158259090a086c1fd83bb04720c8c99993268473246412285b900962f5c0ff8b1f141e120497282388437246412285b90e362f5c37786f1009607fc3618b4d267e086c11cc701068a1b3c2c5827d1221086e2ce85c8801b0034078803f00121384057837d0dba42bc189899082bf44cc1af846281e300fc00484e709c24d7429580af0dba017c01580f102be4b4499d9289263e020403f826103920b7c3158e2321064b5419186ad204a4cac1f7859b1015057e01f80090a7e03c600680bb0c860df436e808e81771384046830310da10344c692a7010222ac59a4009815e03c460c80af01e200fc004800d8e2a0b7a004c643088216cc1b3837d0a561b7411689bb2622225410f821b001a10141e683c5019216cc0ff865304e61df43b08009123219b449092f1050a271a006c919045a190c329844103fe033c2d592ed04e61df43bc87830ed61d0c3e3800d07ae031413089c7069a1a9c1fb89d90a7a057c64e400d902207fc9fd81e70e622b9c15081d70cbe003405d90a71882058467b40f1807e03c41be82df0de613c421992890a56048406a40f18a7e00fc1be852b015e1b74329864304720ffc20283cd08160f1495e91b701660dc411687150c46211c01380250d061a5c046908b06ba255c1478c2f0072120426692791042073409183a303762adc07842398e2a0b7c321803f06fa14ac36e862325da08e404784690ac64acc9fd887b24b90c4e311864509861214847428f81c22b0c8458b3881e309cc7e2877d0ec2002602580450012300c6058cfe81df2e7450440af81de03b40a7809f004e00fc36e91e72466138433b8fed01060214273935d097603c438d86af05b61bc42308469015d03c638a889505bd03be077803f0de62844078810e81df12ec01f80ef021e1434078c0f1115903be16f80ef01060424012807f0e360dbc8fb8623051e423c221428f81060424012807f0e3647dc10284c3088503be07782de800f0ba4067827121be1dec39d800681df00fc212836f01de480445640ef8e6a1c6c31186dd01de0a3c8618219211e1da498883c327520732147c71b01de1cd421284bd115a1b7426f845b08ba190439a89bb05d2188c302821f045a194c8fb8313051e401424a80cf15a2166c440885910322cfc1a6858109fe3f140ce81f303f20bbc7884581927603a20fac1f501d113fe4738ee71f89125633683c527d10cd6568859b27f50a3e084806f066a00c2077c4250e3613fc456828f01de1cd421286dd08ba1a7429586ce851f1cd431184250dba0424147806f0dfa137c22d845d0b021a740e686cf092a253a27fc735097b086c44a44bb86de00fc36e84bb0c5613fc9ca8b6d17e641fc07683cb279912ee1b7803f0dba1c6c31084bb2466479c27080ed0cee4e5433293cc89770b7c01f907f022201f4041810f004a1c6c1b791f70e6a4ed4221c0c501a90dbe01f831106de110a234c5610dba0df48cf436f85b60dba221c03f0e3611a4188836f0e364a9c86191f7088511a6188836f23ee41fc0888083088630c491393b48887497406a436f97ba41fc61f431181da017a183c1a1001d09b628380950a11057e0af8d9e847b2ecc5c4815d15f5071633f8bc6833f141c547873e807f00fc29987050e061c3c386886b02a60714007848108520b7c11e8735033e02ac284844f13020dba120c3cd01a908f61168429086a098411d82410b861a0c2b0855f0d2e17ec046921b0b9218a41818ab7060e08f4953925d070a233c122920106ba09b43be87a90616))) (q (q (ReplayFast.packedGroup 6 0xdf404a85f10c3a1884335866705921a1c347828d0c4a4cd49bb90e308b6020c0378123000e00f458e83d7172d001e005800903a2073c17487d10c52079407482e9000e02ba074c0cf17ea111444080e9236a07d2003c2e9019e001c12380d505e60bb41eb88a903f502be06780d507ae220410d8580812b14cc1be864302be47dc005800903a20b3c16686df265e1814161810d09ba03c413a92010c86181410691f70ca619b460490f304e6033c34e86cf049e0a9c2cd809d00fa044404a845b0b020ba444080cf03c202bc0fd40f18a660024005815f06fa190c36f8605021a137490082c3265e47dc0e882cf059a08d413e866d21e603c406782730d3a1b3c2cd858081e314cc1be86430c0a19b460490f3019e03c40ff9201041a47dc3298579110201f4088809508ba116c99082e903f7216440c8b3f069a46d40fd8fc5151605fc87242358a660024005815f06fa190c36f8605021a0b0c99781d1059e0b3413e8235088d09f68fb827584822b4211ac53306fa19b460490f3046a03c61eb824f01e209ce22e86090a1a15dc9d1424f866a1b3a11ac1ff240247dc3298579110201f4088845b05d2216459f821b819e216440c834d236a20547e2410d8e5601bc08641e18fc63a0a0afc00b015600240e882cf0dbe057c7d585090a0e4e8c37c862108460aac22c89ef1172126434e415f801616cc2208811015600240e882cf059a194c29984dd043617c430e86210cd6199c16481cf0b562484343828d123204842dc815f048a2c7406d83d70096011c60285d282bf16ac1a780ab0a1a073c22081ff046a119c18181e104fe057c4d44235888202ac24087b703ca2fa4003421b8a660df4321800b0b661104408800903a2194c36f932f0436047c041807d0246079404e8731019221d415082b284370024299837d0c861b7c30282c304524cbc00580ab09ba11042d981ff1022074416782cd0ca616e410d89c700ca0904067866f0b563024879853d069a246439889230492437a10dc15708521024227844d0d3a504418041fb83f60bcc43390de83f727545568aa113322804538824f046907ce4b3886e82bf2b5c1968ae2815f07cc05740f18d3a10949bb400b801617f400482cf0dbe03c44478865079a17cc34584e1256e023418193a30e36097c2af86830d2e0b3446585610b9218a485180c9079a10d41c2808d06061a5c3418531078a10041fd815f010612045f3415f811a02248268123162a0b745788c1a81e3482c33b9233002348345db400d88b2005a005c009059e0034008800b246603c422e8449151a1c0c38d40f180160044076919d23ee2882005c011001a002416282cf059a1b7c078888f256e1c6c381870502be0e1c005418989b61d94449817302c231d2005c009111e057c98692b70cf6073c21a838506e62cec1d5800b233a0f5c0798fd103f618a409680cf043608e40c4865b136a174c2b441898fa218a40678b7b1cae06240b982ed08763be210dc9b50ec907ee2d6898925ce439c19e82450313033c0c4821b11a21b5c03581731c3a07ec716421b825a2464139819d0ba61cb410d855b1d7e3b143d383e51d81086e10d8ea917de3272139c739125a247444485131095086e02582dd0e7248240ce8826831304b4067891909b60e0c49c86d524121cb41ab87a702e6224c7278e4907ca3912005c88f075614c498692b70cf6073c21a83850cd23f440c487d10c5204b4067821b04e61eb4626800b0f820fc40ce8d33008a15a2139c2390cb609cc6a2893d1732329a139c1770b06341a11cc06b0cb6336a10dc12d09b61d9443f81770435062607180cf0dea4c340e78009056e4d9c3758295230e07bc45b8275107208e413981770312382213ac8b7025a033c48c863f047209cc39b834d25fa1ce43d0819d08f62a2c132941e84e704b448c8dcf1b960d3493887390e9606746cd8e0b0f661d0211cc4db10261854457821b82c2312a0afc3a5072a2cea078c011261a003400482c7059e0b3436f871b215e1c0c38288d517ae057c56780cf01e2467407983ef0b72086c11c860915320a8c522865b0e0215c41ed423983fe118c5b781cf12320f6c1eb86310f460e1418c804b0682442c9738a7a8437086c955842884370b1416386df070e2dbc31883da81e32b3c46a8bd703fe42bc488824d01e204b40228bf7069a09d40bb8ca282bf235400490af0e360b1c1e6891104be0934078815f08c601945fb92ab1399057e004871b079a0b1c36f853107820e842f19187144103c625490af122228840bb92911e0500460068009059e443a006c009058e0b3c36f800d24664adc857815f0e1e23544598bd7113a14cc0ff846d01e22b3c008919d07ae03cc5bf87a28023002416792b7116648cc46a8a21252203cc24b8c0f0021057e006923300120b3c95b90af0ca60b1c36f84e90e1e186c11c88d5019e2f5c5678273025a01945fb853d1b4a202417982f1056500465eb81ff215e194c4888a21008a49e4032812d17ee30a429e807a801b002416786df001a47dc07680110c8646740a892e30c42223c5104011801a002416386df09d2186c11c84e109d200440678fed024601f48f391f70ca6002416686df0d8e217451090e707ae0914a18864512a62554295848502be3cfc86f8037006632d20afd04100ba23f2008c0cf1fda) (ReplayFast.packedGroup 6 0x4424036807f01022cf494492930c060b2c16c80a70e362b440d1829f0b121a6c14388770b9e08ac180859f04b1068e30185f90c0217c458b858f04b100de001819f0002442403e860100120b2c16c80a7006e03bc381940281df067c000800300bb4a2406a40378be217e43008b3d0c064e441d9910900da020494492930012029c1f082ad0ede123c2998f8f25521dcc22b93a90e35000e0cf8001221201fc2fc86010be22cf4944929300120b2c05389b3029e08ac1f786030bf2096484b85a31005000600482cb00060014000860122a20a6416c80a70e061a7403081c0800b17e430085f1160d000e00482cb033e000400290bf10221bd41068291088200dc2d981ff00ba23141278731009209241508a45060e271c09692610f1a1e443c987670f421dfc0eb81dd05ea09ac00181a30c6a19e4307872f10f21e6c1a691c480bb002416582d90002001485f80370e06110430080a70a1e03bc07b849110e6048408d88450b42021428485071f4e0172077c009059600040e4800480bb43d432b40378e1e0002002c5f90be2002405380ab0e062772000c60100120b2c16c819f01de42fc0f98299053607d4462871b049e0024053825d00c21a748a88859167e002414883cd07ae04a440c800d0d9e0d3401b80330002001402e858b195a0cac6378567196100364408581103221641a68b3f001a03c607881e0801b00348ff41f5801203bc0f9915103e909ce0ff8271203e0ac212ec4512731086e2288428822304cc08841f380120b2c07790bf0bf217c416c819f05221c6c32988110b6611040ff821b118a1cc4124824f04e21df43c792610d6e04b424381f2849f0f34067421b80120b2c07790bf05b211042d981ff10221c6c32986010522032410d824504e21df43c7824f04e611042d981ff0bf217c40048291093207cc12e4273852211043c7824f0b6607fc053826fa532097609682b4849f16cc2dc8feb054642f4621815d02c235aa10dc009059603bc85f82d90e36086c299850908220ffc2bc849701a9086e00482cb01de42fc300819f043608d43478499053e1ac4123c025024108d67d58b7c843703bc00481f58596072685f80d481df03bc0dcc0ab035345440e040ef8c0617e430085f100120b2c16c819f014e4b8c4d9814f04560a2407980ed07de091438d865311aa42bc5eb829f0b7207fc51083cd118a0ee45688acf019e15ec15785bf05de2324367848f08fe03bc44090de833f0b5c00440e98d1a4a7a030c4dd1051002600482cf000f018404683030be617f434c800700121b7c07481a90e1e0b240499231263e4b4499d8acb119e052c0cf83071fa106a607480610be617f434c855f0bd61584003871b172a4b4499d8081271d03a6166800880c30184167800880c307d40d4800700121b7c166806117ba30fc224845d0e0a1c0c4f1873e80c306a400380090dbe393407481f5059a074438787050eee236c1ce89c100fe072403081e500fa0ec41d689e106863f4406a8307023e04b44e1846d0a5a125c256821b0a0e25142c28629037210d4259421b9fa226247d385070a5a01940ce8397139a2dcc13285d483eb002436f871b03ea44d400381f500121c6c60f807d0352001c00486df1c9a0e9c1ce80e901aa047c24b93fa8417021404185d083eb03a400380090dbe492c38d82cd03a202d40128229172a1a1c3ca800701d21c6c05b80b5035214245ee802901021374286861d0642119c7d58260835303a400380090dbe393416681f503a21c3c3828b3d0eee086c8fb81a900fe01f40f2811f095a09bc45281968353002400380e903ea1c14105821b23ee0b3436f8e4d01624424450802507361a1c93c8121035206ba10dc6df1c9a0352105c009000e1b7c72682cd01d202dc05a807d004a082a0fdc1a104c107d600482cd01d2001c36f8e4d0e3630cc0e8802103ea18848418643277615fc89a837313de1ffc1af872b00fe14cc428848f0aee173a0fac0b7016a01f4012811b1441057e24193fa81d300241678007001203a438d8705059a4b4403e90190dbe4c7c163873f1c9a2882074c009000e1b7c16382cd226a4c7a005c8af0cb616da003c0070d32002c00485fd0591037629e8cd302ba3a1a020cedf1d12057466a400d801a0a8c1508c711bde0574702400d815e0a9465c8eb502ba39d2003c04123ee001c00580090dbe0b34167815f03a20354381870515d20034111919304b61a1c14690e326ee0f549d780dd1fa2116c2a380e91032196c0fa80d5009a0a54061894c81bb002c06e400d801201048fb800b01aa074400386df0a5e0f341eb8819019e4c0c0f6858103823f4400685070a12196c871867b26ce07d65168ee5121205fc70c415f956a0022020c0070016002405582cd059e3f4438d87030e0a11042d9830702be088c8c9825d0eee1a1c34d804103ea119c297850683eb02ac1d581f5109e1b6449041f5875615ca020c723008214220afc00b102200240e8815f0e620a8412489bc82bf07b487985a4801b1a1c164852f079a141c0068508800f1c3c00341299f5609b2088c129026e384a086c8910a6503c6078817f02e6398a078ce0902da37ca074c93b1536381a057ce0b18e605746fa400782be47dc00482cf0016001c7d5809584da0702003c15f23ee002c00481d1059e0b3432986df0a66)) (q (ReplayFast.packedGroup 6 0x15943418a0d02b1067e2fe86991729057e27a84f7248d02ee05d8aa503f22f1204bcb65012d057604683030bf61a4433b936b13e503a60748b291765056e046834706923072095d25f24c504a661a8c210a762eda088c23b055d0436075868b0be617ec34b85610ac6128495983dc81e32b0c16d89e081df2c2c587815b160903a609b8135173d03765dd8b9102ba2c0205dcaa517c5028e2fd85650ac605343ae4095a11201c404a4097976604ac5a74095874602341818c1300721ce460e8b61181901c6024804716a90186039806d0829017e079805e80bb007c037810a808316344814037845e06da010c7272349003603980710bbd000600482d9001a1c6c01b800105960084296848702a6454434040378082003400482cb05ae0b64000871b0a6214bc0a9805d0d020a6c0a9855f0ac21724046830300c24a24480823d006e0192030c15307e901762af85610b9202341818481085221f422881c080830f34006800905960b6438d852f14fd00de29e895124d10036006800905960b5c16c80010d2214ac0a98037090e125c34081390cee04a494489e1166900de000800905b2003429582cb02a60b5c34c8241150e0a7c53f9289012900360008009001a00868f782d7011a0c0c34c85eb0aca0a7c4d8928d22ad0036000870f00120e8c29982d7011a00e42f986990bd615842b182910042422c1208a870cde0a7c61292b304362cd4944800c8043000400482cb05ae17cc34c85eb0ac2158c0108a870cde0a7c959942516690086000870f0a6602ec00482cb217e0e8c32982d7011a00e418185f30bfa157c2b081050e8e0f3455b864704be24bc010829b136a2402010c911215e23542dc8c28800726a40548a828003067c00482d90006008402080010dba00dc283845b0db61c6c287886b27460ffc94489ad106900de00482d90db61c6c2f6886b07fe4d542bf9289092e2882000c0410012000c14c800105b2029c01b80610d3a1c0c89a871a8083008400482d9033e010436e850917722e3c600818302ba2c8c8cd8afe80830084004800305360a6400082d9033e029c01b80610a12097428684df08b60024053869d22a20174381871b0c363eac17487030e36025c33387d100ca03c4067800905221ee402080d507ae044442c819d0ba649dc43c82a31c310106057804101ba227c7724037804206a4001402180120b2c0019151217e50945104003806e000c01086db0002028c382873e806f008436d8003033e028c38783852512000400482cb014e03a499e870517b20e6c59e825f03fe25d401b889d103a01940778307035e308c14b848f035900de0cf80032512008400486db01d21c0c01b40e980421b6c00180090596029c02f870307dd028e010819f00064a2498f80b7016a0094955807d023a035204bc86b021900860cf80032512000400482cb05b2029c38d802113c2025c1ce83b1075a028c28385330846057c8ed40a3868642fc38d8f850012029c14886dd09ba3f9c08686630c82019449780d5033a126424b84870cba2acc7738a610d3a04b44e1803524ee407443c88de812f42fc00480a70a12143405b80b50dba13740148fab01020434130861d242d008600482d90e3600040108c370012067c00192890596017c0798a20804300040cf80032512002416c871b1f0a4c7c05b80b5257a4cf404b80210a664fec24b81c0804325d427892a9253610ac0328b1118462fea001c00100120b2c16c800300421c6c3828703014603a428381a304b6069c026869b053e06940618426834f002416c82cb000600840d180e90a12000438d87050e06028c02686db014e1a74143828906ea18141d580c310a9068e004819f00020b2c00190bf05b2008438d87050e06028c07485090a0e110436d8811014e143c1ed83ab0c4e03bc18384670cae1a6c2d3829e81df44ec52240e980120b64010910e814742fc36d80a701d2142428380a301aa013c24880f710e61a74143885281d31b6c85f852d006f2df406a40218012000c16c819f00421a5436e886b0a12141c9d193bb053e0c7422f8ff520ad0086387865300120b2c00190bf1022000416c819f014e0a442d9844103fe00dc26f80210c36033c07482450c8a096c13886050efa1874333878f1fea248448c829f0d1e09bc3c785b303fe16e47f581d9054642f41eb8c0481d326444084037a26a1422010c00905b20b2c00190bf0002029c26e84df0c36008411a8499021a1884334850d165a21c4233402180120b2c0e480038002002416582d9033e029c05581530dca000c38d87030a5a0fbc828814f01322882001c0ab17ae000c0a984e90dca4d7400480a705221c3c30d80cf004200dc04c814f0ede0fbc14f852b021a1b3c2f4861d0cce0f5c7fa85a8806f194c46a90af1f0a244412687c304e5000e35b9291025900062fc86010be2002416582d9033e029c0009289167a44249c8807d00060a6414d8311006e01841d6869d0b121c0c03f80810c06002416c871b15a2173c2cd8802806f180c30085f1076600dc074870308964a7a074c6030bf218048b28532806f180c30084f1255203a2001c19f0002442403e806d0c0217c42fc929300120b6401b800301de068c144811a83471c0c30080a7053e1a740d384dd084e141a001c0370006067c00080090bf218042f89391075a) (ReplayFast.packedGroup 6 0xa5412d40bb80d6136c03886590caa281405d852301462aa2072cae3131e20b43f989eb02aa26a206ec9490c6e0bcc06e89cf13a626bc4e4897b0206148c0548c6681bb0bcc4c780dd105e05ec291875502c6272c08189aa81c3148c07089d304ca265a070c98f105a1dc44e88995046612d206ec22521b61afc4e840bb8ce208944f48a6b0a062852051d0230a3a20945e087d8812f142ca1e86b900a205a4408809582f62e02046c651109a086412d905307b901de03b808d030e05ec0c78d22811b01dc4ed8e710306350a03bc077011a216c732408d82de05e4693407793b63b8a034c0990ffa01a2038cc4719b10146953805102f901a62348bc880a3047c917812080870ff41d7404182de060201cc1ff14bd00464af87bc801b01a45db801100e21a44034804100ba19dc0ab846d001a014c55b804f074601440218069011a00e45b38bdf182e30e409381f705ee1634197872080830044037807300e201a447784cf0081004603b807100d202341818bb7002210d44778095070a233c4668a8924062e345bb846d00d2023456387af182d02560348bb7012e02ec0348097011a01dc00888ef027a025461c834b176e039403880390abe15945f58b8501462fe409980dd00fe08140808bdf0ca601247e2822d0345037603488ef0abe159414d81cc817701a44c692a70ebd028e034808d0606256c0db409780d201dc00888ef086a01a4610813d012a2edc038808d00ca04a490d8c17012e0e244a18afc812f023417b8069184230e41a580e50abe1584424830b0f4e1efc1f9409580d22edc072808d0606157c2b085c915720d9456086530ff607bc1048bf90266025c4368094812f01a4046833f068e305c610921b07922b1c474409580d22f7c0248beb011a00e47e290df045a2abc8cd81ae802301a45db80e500ee01c404683030852446433e846d012a02241b088cf002102560468069158230e41a580390ac21594091813d02762d045fc8b6701ce080c2b682a515e9004603880690cfa019488c801125820004094407780d201c40328bb7185614e40008c34808329d4006805300a2013c034856118722f7c60b8b2f008101c6038855700d201c45db854d186a4924563817516cd01c638c8070802301a456a840d002101c6038869100d219dc345869700ee153c04a93810e8d02560348c350ac2157c2e48c3918561a2c34b849d182e11bc182407780e201a42b0855f0b9230e43488677011a0c0c46782d50ab2025403b852900d21a2c34c86910ac21a0c17f8081010a021c0ae8159036d025634880690cee04e203bc0690abe1a2c34b84a3165e2a7a038c5610abe172434880690cee02346158c39168210e491a406980e201a404a8053009e1a2c34b84a702ae2d4c48540718de6025c038809500d21a2c2f9855f0bd61594077866f022e03a403b829b0232073c3a38ab701d501de03880690bd617cc04b809501de19bc08b80e9014603fc04683030bfa157c121890104da194c2fd869709e61d3c03b817902f62c6203bc08d007230ec5e8807703f9025e0518071012a01a42fd8697020a2194284809709e5028e03480710d321a0c34b80950d16480c41f8a0b017617cc2f580a30cde0382051c095021a01c62b280a30abe03c40e782cb00e2056410285fd0be6096c04a80690de603bc38785b10bd619bc05d80dc81e301c40518159040a17f42f9825b012a01a437980ef0e1e17ac33780bb059a16c406ecb4515e6146c17240a38de617ac2f9807100d20254077866f017617f434c8243053e03745ca80a3179903be34585f301c31c1c38d40bb81c203ba038c6f3020a025403485fb0d2e01c443285090a1a13cc54780a306ca177c10480dc80e31bcc55c869901e201c4968829f033d01c607880950de604142f985fd045a01c454783650bbe081c12d925d118d01c605d85610abe17243298105012a01a404680390d2e1d343e785b9184a019403882a906aa2e6a078c55f0aca0442077c09500d20e9c0788ba10a1103ae2f585f30cde194c0468039060617ec2fe8683045a0b5c8fb81bb074648ac3da8fc517ca05cc5ab40dd8bfa1a642f581a6812b0004034c5550aa61c5c04a915100d101de046855f008a47d45894069812a01dc2a4853512ba1c4403480978e9e231a034c5b10d2e1a2c250886502b61a64341883f0a1610d4533894101ba01a4291852111f101a604b83a3011a00e403487d7047a037439984b713c9025603b88650a9217ec34b8a8f0a1613cc04a842d118d025634b868b094217cc2fd85fd0d321a442b085650d06231c1ee82ff0102021c57090e680ef01dc2a480eb035a152408e83850d2e1a2c25080970a6a17cc34c86910ac2158c34190cd25660bfc0439227012901de54785490a6a1a2c34b86990d0603f43e7883f0a160e144ae80ef12e64a2411680bb24ba09141fc808d060601dc1ae8c110f8a09aa077c7cf0abe159407781590396020c4ce40ef87f202ec095804501dd04ae095815b011a00e403487c7011a0c0c608807681fb03f40e484f70a92231c94482cd02a507262a4811da54e231a07ec13f0a921a5c34584a10d3203f4192811c836f17f42af85eb04862abc4d041af97d62f7c1258b20823b04741fa41ad8abe159411d81a2834f0a7c5da41a38536073a0acc08d06061a2c34b86910abe)))) (q (q (q (ReplayFast.packedGroup 6 0x94c1128eee812f138c27a92ad020a127c04b901900fa103416580a2820b0c0c16580f110561f245558225152620245ae41018596038a001c00314e6065c8c488251f0e2af451c80ff85e24772001c003032e051402d8a828007065c18181450c2e016c1658bcb204620b43dd9191028a016c166800281fb196c70840efa20e4622005c7190015004e0a2852122fd002e0cb800b09ea1c4400980dd957605145718a810a420dac26b87e1107a032e8bc8a4880d3051406540138016004c38884f50c162af431b806914b614741758ffb0ce219d48b640699472338435282cb1405004e00584f50a921c440a2801300b714844764013828a01a4541801302a629b402d8ffb104a20bc8378fc70eaa0372009ca8306d625c44b681450846182c85b843505962f2c50b9023065220b44128421083e1fd43dd91c115ba200400982cd1351004e1b580a9071e184c10a821100260e4206ec4b902f6399c8908e6a80d3051403485210a3e2aaa034c8ed00d22a0a065caa916122b8a05ec0ed233901a61b584d70fc21aea02dc60b1ff6209483784d709aa0dac33984a5149d009e443934e8017065c06e80690016152409c850b0dba02f421588610b9a128414886cd01de03b47f1807d081a009c02d8d1106f2032c075897110f102f606e80bd0e222b8a05ec0dd00d2002c2a481390fa2142c36e871101de03b47f1923300fa048c148840d004e34441bc80cb040625c405e40eb81fe38e40bc81751a350376034800b0a9204e43e8850b0dba0374215886109422b6414886cd01de03b47f1807d02461034013805b1a220de406580eb0fca0a6c2c340eb840603ac15a8ce10f221a8c47a907c81bb01a4005854902721f4428586dd01ba03bc0a080ed1fc648cc03e8123052210340138d1106f2032c10180fc81ff358c78240fd955225a44b2900d148e4b4a077c00d01dd037600681390dba0374077c17d1c9a02ba06ec1390fa203b47f1923300fa048c148840d004e34441bc80cb040602f40238045047e346468a8c3d0a460e2453740bd856a1e4483e88f1120e0e3446c402781321d4a005c197004e01a42a48711017a0b2c5718a83016a050400580e701ba03cc0a7809905ae3fec4b5882f01521d540b2817b02ee313a06ec2d71ff625ac41780a90eaa05940bd817318f102f605a80bd0147039c40480a2817b4c7c166800a8177336c5bd818d02e63c32051c8c102f622f2005d2a700be0de4369800b0cb6252c48b402780d2152428580270856028c05e80bb01ba4c7c07740dd93660374077c0e705e20bac51240bd816a0c24073931f254e017c2508ad906f21b4c36691f90cb6002c2d7894b1ea902d605e80788147009c285879f059605340a580b5059a4c7c07382f1014603c44fa8a31130e28ac08180a918ce05ec62940a381ce0bc405186bd119204b406788251f0e0bc431b87d10dee05ec80088bb01d7229c80640b582820b2c28582cd263e03ac05a80f105e20bcc3ba83ed105e25dc4db810301524d42075c0e705e20bcc4df40dda54e103412c807f134502ee03c80eb09e64a9c2fb916e81471e0419b864a804f142c36080dd004e02ec05182f105d6287450d8a192832094a051c637014619d49078bbe8177142c36e80ba804f0b2c3cf8141059a009c4a480e705e203bc51b89f51462148c08188c081df0bc43608637044a03c486d882f0a4605ec3aa89831f06289a06ec6c10dea142c36e80dd01761f2c5d240bb955216ec29180ef01750376285879f059602de0a082cd263e03740734027816e01fc01340f1844a408a077c0e7254e017c03b40eba81e01e2074c201241101e62d580791241028e30580a281cf08e426d40bb801a02ea072c05115c902360c6817b1c2101e632d844080d3142c046854900d204e421584a1093e1b341ac85d11f76020c7f14069801a02342a4850b01c601e416580e501da00149ae8069029d039609c80ae81c7043c9198433287901e603c81c713124d9c0af404182d201045c088d31be902be0b48b8111a605ec0574097893a127c366820b20310236285808d0a4a025c2158fab01c61a3c144900309420d6408d808323821742071c0a70b220a7c07190cb0aea174499b808521e1038e30490cb0b9103865318a6c817b4a9c03b40b5844a3384a1a8fc91485025e285808d0a4a025c16f8fab097e3f242e485d106d2020c80c8ad8812f14943cf82c5058e1394292879f029a12fc1bd8fc901ce1d742e48fbf0ba206fc0d8408d8a6a1524388808d0a160b2c16b80b520a204fc0cb800d263e4d7428584e5014e16b436e80bd012e02643b794170d9e16542cd83dc812f4f5c04b40bd81ca1b041848f8d00e220dc29190791ff62aa204bc00d23fa025c12c80f9103616649e640b5801a04b436e80771c9a232457289c70b5616cc2208811019e05ec1a681ff030e399c63e84c70712230c39c4097853e164407182590112206c2e08ff4804f4a9c05a80b704b2009c05e408d812e04b40468196817705c47268070811b142c36e84e50282038416f80e915c603ac04682e1017503ae8d386e7105e1d540a080a51012059a074c00d05be142c27281410dba023418480bb254e165c1ef40e18a1613940a085ad059a0b1c98f80e101ce039206bc0d71b4d038606780e701ba01ac26d8dcf01c201c2073c65107ba) (ReplayFast.packedGroup 6 0x37920d5c1751a6d0626026804f02fa1c64000418181f214440a7413b9c1a05e40ba8d14802b005438c8188802b45f41b29057040e1b34324937f03024fb409d8089002a0f7c060855c802b06049f6813b22fa12c4366864926fe0d9482b82070112102c00a917b152a1acc04b4181a2fa108c258842f0d26415c366864926fe01f40c083dd0e12078c1ee85ef00a20f7a0c0d17d0cda1a4c342917d20ae19249b385e306e6189c1f3802904ae06020c4d17d06ca415c10386cd0c924dfc9f790cd098245ec201808907ba0f7c3fc85ef0182157404586850b1105be7c7816e8027029c3b7801282af01340298a690e3a01820a4d4070dd103c61098bab057102de7c7839f0add001e003897f01e20b344fc4007816e065c0038a030292285c0d58521205628543798713036905265f880b7845a183c0a480650ca61c5c0038a03142a02dc83941498ca603c44fc8007140614d40048515033a06d43798a150e36142435491c907d2249c28381890b9103c60788a1520d6001c37f8a0281e3001c50180f10dfe052450b8bf1000e280c03286e10ca63fec38d882520de487c0d840f1800e280c38886ff142d001e00389fd02ae01940ce81af035a1f9c8ca854313fe03c450a8715032e0fac9e889fa81e303c450b81af02ae01940d68825000e27f43708fa3232e1c6c4fc80e112fd06be0ab80650a3614640d88a16835b1c9450b80f18992055c00381ad0fd241e40788bf0835b01944fe919513fe1b2c9de4157800e1c5c50a81ad104a41cc0ab8724835b03c421e41578a46175c0ab4007884a06bc50b81ad104a001c50a84fd02ae1c5c0dac0650012445a0d7c1af104a06d20d7c1af105e06d60038843142906be3f581af00ca002420789fb0e1e065c1f588330a3206c695589fe835f109483981ad82ae1c92003cfad0dc2001c207918913f506ae29085da82af225c28d806502ae3e620d3c8af127e23720d1c6510eed067e0ce81431ce105560aa812a812f025c246913c8313103c989867a817b138405e4137826e21020c1c20f04ca179a0c0c64920ae00a482781aa812f025c813416f87ce213c1ee4169800615620b3cfd3042611dc15f87e10e1505964b780fe82bf087c586415d8a8a000a0add1f107be1924a1341598f2e4bec86641578aa6000a04ac6170c2229e2020c169012a010205fc709017e00c2006c0e50786430a001c7170005002e9ae800a800715540014005801a00120aac00d1675023e006808e827b00344e04139801a50fa099c00d0c3504b60068894825700349e64129801a26ea093c00d0da1047600683da823300340f84117801a40d2088c00d26ed042e006932e820b00349714101801a3fa207ec00d100d03de006908681cb003498840e1801a3fca06ec00d2269032e006860c818700341f740bb801a49f205ac00d092502760069184812f003407b4079801a3932034c00d1db10146006809c805300343024013801a1a72001c711000600a400984f7157500a60348013000614042908145019620dc82491691521004e034800309ee1c6405b8029001a000c27b8501002601a42a48719016e08c437388251f0e1b7c03c853522ba0dcc04b82cb0446201c32884c503e21cfc98990cd0186189c1d58333006218242e481cf051a1f4417482c9092648cc09881890c52014406789132081025e13193cf13ae33844dc40798e3202dc37388251f0e45e451c406995c6000c27b8abd0006004c28080790e3201a40a28a9322ba025c0cb882520de4ce42f2841b1f8e02ec05a8a6d0f4a285a05dc9a9105e1d5441587c9105a1fd456e8a171012184c355816715ae0c0c5e940b5801a106c81a8a1710120ef204bc50100f21c6403488251f8e0b2c0704069a1ba408c8a289a505ae284a009c00309ee140438c80b5012e2aec0a28069154e004c2ee880e812f02dc0cb8231012d02de02d8196816b2b8c55e8197028a01e4811882520de10745554097a04620947c38253152d01e63518a9280b7051402d40038e22000a033c18d1c11014605d80e7031a05ec07e89148053065c51c8a5b12de1f72001c7190005002e014802f07021bea001c54900ce002c0018051032e142c07292ad07be50f4953843321fe0bf4042810b00f1019e00580030a920144956850b0f3e13940a58067012e127c082811a812f2b8c16581970a161e7c28584e5255a0f745a586510c9201fc7c980b680cf0404285405189ea0372001c00b0006152404b819700ce142c07286dd016a3eac02840b58a16039417d85770169039695684e526ba0c7c057c0811695019e21a84f508b203940cb81530a6a02bc23680b500ee019c953891915ee271c57284d9102204b40678bff0a420bac45840af82a602ba072c19702a60c0c29a80af08da02d403b85ad00ce4a9c2b5891915ee271c57284d9102216cc09680cf08822ffc1a684af030e05ec32a891b11c622fc3ea8b711afe39740da8763037902be1e78051801a014407289c709b201e41a680671ff602bc408812d0b66033c220882f0242061c0bd8755005603dc0b28d7f1cba0dfc11782930cc21cc204bc45b0272025c0be92a7015d04361be9368814714743388675241d025e9ae8fe3010a0c7a001c00b000613d42a4879f0202065c27284f5255a025c051849f2032041603e8b4a81470b2c07888251f0e)) (q (ReplayFast.packedGroup 6 0x404c54b812d03e2065a00fca5503c6039404a8aab0db6019400f899501fa29bc51a82150c2e1fb4a02401f812a2aac10a801f152e14bc51a82e30201078e52a809515561b6c10a86510a1e28d417194050c5a20c4072806503c642641be8a9f109a2654080d237148229bc2078a8481cb295412480958286194410a8fa305d6019412580c30dba3eb41be8a852796265408080e5164a02540cb86370145092e51e821484931c445554241a0f2412410a91712132134c5428a9f152e152c8c48a6e847308e4555423da34a0b444ca423b95563e1c11cd1af146908ce10a9171234a42648c48a85132a2a7c7d48a6e83df0a24143806f05f203c20e7c81d267642ba03ac71100ca01d40e782330a3206740008f04839f073c166898500ea12ac1038a2f03de2094417906f0eaa08e451c868d224a277c27d8141218e28a211cc145243d08ce365800f082e073e03a86cb039e1c0c11990510a32477a119c703039e1b2c36d8238839f1c0c34782332326022458d823b039e01da11dc68f0592464c1e386030be21b24365925d016e0eda119c6cb047601d20d9cb631d3101d603a871100c901d636582cd132a08f438791a5105e1d54416861f0ee21fd429a86c90d961a3c33f8a351546065c03a89d10c9e088c8c982cb000205040038613153e431c12d897d14de189c99340758466427403a930714de16b40d992c5153d08f63658214847741440ce873c847301dc020807923de02aa048c373076a024496741ab831606aa0bfc5ab17da2b92039c07302fd071e03981c6846b01cc44c402780e6009a118c0730f6108ae0398250845301cc276422580e624c2110c0730e99087e0399006843701cc558421980e6269a10ac0731551084e0398a6a842301cc496420d80e62aea105c073159908260398ada840f01cc524420580e627a2101c07315c508060398abe83fb01cc16f41f980e618c20fbc18d18d907d60398b3683e7414435c943c83e340844128f8704a603fc51a401b9a82006c695915117c105ae372816a83df46944c241e38a32145454b409383a2024c1644199828a0662061c5230a422a5a057d2ad063e0d6c057405380560094061805282ef05840bb817318f24a9c68f41e182ea30b20eece331d9a05d47a141d9831a2a620ebc1591f5d073e0ae864d0505072e1b283630275070e51f81c3031e05ec69941c39a9e05dc764417d8d7205f201ac035024a48220d8c0730e3503360d88d43019a3b220d8c8f301a2024492a8f08826b04d403b419fa3e20e4c3194199833a0662039c07305b2001a039c71700ca1c34148800900e60b3c0d8815303861bcc74d4073859e1c5c032870d00e606740cf8a6d0a360a4400481cb246629440818da6839700242e5419f8e2e019438a870d00e606740a082910012065c13c819f0576172c91988091b4d067e032851b0a322aac3798fae80e71c5c14880090e2a1c340398ba7052200240cb80650396067c5288a4d14da145c7d58a548397146c28c8326821700d460a40fb88aa3bfa06fc6630cce00a2028c6df0786037c0858050812708a4018407389fa0004951400b8196002c0094069a37a149c1be86dd09ee189c8f1902f206e0ea41fe83b9262a024c07d831b00d201cc965822124b907260ac84ea838f056438d4155a1ce215c040892a820b04143b68154837f051c000404d809a3b7c1c58ee2837b06ec27540518c86014206cc53d01b104ae372812a82bb18040ae40958c16025200ac015238106ee2a88002836f0bb417189c4836b0bcc1768a4a836305140a18a5a82d704d45c78b2302d62ee209ac1b900f2300409a81b900f24a2416b91f711d504d609a8b8e82ff50c438d413582fe2da206cc13501b212d20d7c1af036205d40bc8c7300f2344a0d8c17100f233620d7cee31c1632640c580791a6d06262918a76830345440204169829a00720b3c3730231057e8578911031e379a00ac339002903460688ec901a632920aec5f90be2037c02841598a9215542a9813a808711cc0214157885216f200ec01d0301004e00e8012828f00740ae413b803a05a2093c01d02bd02fe00e80be801700740054003803a000a078c01d10a502ce00e8474811300743cf4073803a0c52037c01d0edd01b600e875080c300743a2405d803a099a029c01d0df500c600e8030809f0074044403f809e1e1401f404f91ae382a026c04d1eb214f47aa404d8a721e22013c0a70db61b2c093809d0a0d008e13d80f0803f051c0b3401d803a013402780d5035e428a00ec01d003e29a40c4804d009e01840be90a3081e01740d892e9004d007600f805300da00740ac80b3036e3eb402e8026803f014c026804f003e007401186330369008e00e806d00a6055c0ac80b30fee0134975804f00de127c0c4802300e606ec482890f0a4223ec23480f71f5a240c434805d063e239417980eb0b6a04ec21b84f9286a24320ddc06f00a6013402780eb170611bc23881791a2d055e029804f00de127c0c481570376148c28c8934837723fc28d890e8363013c02688e880df01b4029801d036206dc207815900de01cc26741b7803e0074026804f036b05440be41b1831201b4029804d00e61e1c3ad41898312428c0d88053009a190c1be83e6804f01340278885004e05848f241b1831206be270804d009e28820d6cf05188a) (ReplayFast.packedGroup 6 0x940cb40df81be065a028c051032d050e329816e827b1ca40cb41398582065a006c00d032d04ce5ea8196825b2b440cb41298272065a090cf85032d046e0998196822f04b40cb41158ca60892087c6531135042e9d481968207130c0cb40dd81ba065a080d2ed032d03fe3298ef281fb194c2e840fb8b8e065a07ac5c5032d0396335819681c319940cb40cb8cc6065a061c645032d03063118196817f194c20a40bd87fe065a059c6530b91023e32981f88113028c0d8402186fa0082039d33b0b7901a68e481ec80b3047c090807d00b1017621981bc80af04940854055831a06aa029c6dd00a5012e03c8a208093113c04b404389ee01a402140378c9a067a016ca8b1c0d00ae11089ed086608d40908040804b139458d83992745004e04c80ed017a02240a740118092004c008805700aa39dc0a281431161004e02580131e9e0154748804b00b9004e02b8055047e0f641e483d3011e047c35c8ffd024244f4042808300fa04ec016802b004a07947f291c90b46004c2f68072802709140098485006d023e1e983c907b208fc8a8805700aa4aac881848b1fb6023c01580f503da0a7c12280c1006f08fc8a880fb027600da047c3d30792440c7ed823f09164aac1ec915100ae015408d80fb0276020c03e81eb1036091401bc037047e45441778b03111100de43185bd027a00dc29e81b280af015405986df047e0f4c1ec8057011e4a22059c05500963a447a7805d82da3bda02cc0250189015e8a88ae480ab004402d823e802308fc02586dd22a201e400883c900a9004636e823f00f24544025801100ab376c67281611ded004611f80591f56004436e80c3013203cc7e492ab07b20ccc2458331017e017405981a5016a02ec09d869f0c0e015411f80591f561b7403c837d22a23edc20c82450182015c01b4011818601647d58099047e03cc215837d0dba01240258f2f07b20f2424d8333017e032c02e80b3044e02d405d81290afa004420c40c380b23eaca15823e80b307cc11f4057835a14f41458133074a105202ac91f126618ec108403780aa015c02c8ca51d9242a401b8eae815b035485f8a20812b17c42f481de80bb05a402e40758182068a02dc09920a9008e0118e6f1a8206147844023953a279a010c23109dd007e00f82cd0045007e03a801f1322008402d82070502292a02dc143042e18e43f8881f0c5a2ea41014021842629b4512835300b6294452d80211f5a0192010c6530a6a06c200fc0750046008404a8a250e2201940ce82ed0c160b5c37480071056209413b878b0eae4aac00f81150a3206543e640958c162492010c2130e22050c1038075042e1fc43ce87590f36405c1738065033a00840c981150129008617385190a2a007c1068fc904121b14010407580460b344de8205138a2eaca0240238ca602b40d880ad00ea008c10c860b12f2262c0a48984815b1c4401189a9004602b44c9821900b63eb44cd40ad8046086430589790dda20947c380ad00ca1c444d480ff130902b610c860b0dda20bc3f588251f0e0db48ca89a9012b4aac00f402984fe06d44f540238046194c04a81b504ca00a2054c653038d025601189eb040a05944de40298362056479b4023812a0adc011860f045a194c01486c9124a08aa014c09500461934173860f0d6a24943cd8029040d0256011820f04ca1c44307864d00ea084c51281b70dd220b480b93e314ca1b242f3407580ea0252011c023138a028e03a8711012b0b2c004911a804726f417182b7004500a63079017030620141044023840a26f401189c48043085c31e81d52022062c12a401f812a065c01480650492007c4e88639042a182c02d80a3152e008452a409580521c6403240298052007c4e84029805220947e382bd14aa3e1c1b68aab059601d429a80090b2500a610a802914aa0b9c1198541000d00a610a802900db45140034029847a0852010c21500423eb4032819d00520504036840f14de02544ca80a90336040204ac02100da103c5378fad00ca067400f89d1043a04b40cb83eb0c7228d417680950a363eca036c21500423eb40368064805300847d68065084a0df43a489df0a1e08e4120883680430084014806182b24dd2014c021150a1b7c0328029239e02b4061806101b902b6032821500db0024297823b05a220948d28994805300049c34021950a0df436f801f0296008403280ad01ca139c21880c300da10fc32180e117aa00a453780af132a18740548cdf153d03961be800109d502b6542802100ca007c8e784e1018602b40708bd527ba076a061c215003e27440cb9439104a3e1c1b680959556022603a859280430df429381c9029a2a1400f89d109c602240cb82150e222aac17980208113149c20387ab0ab2132c062402186a628d200fc215003e088c010850f012a2aac061851b01ee022403286070282052c7d68a850596001c0879153020620bc3aa816302f605646e8409580ea4562010c01f01ca0084555807500024562010c21501ca019400f82230ca21bd404a823900422652072c01f0e222aac1118651042a02544ca861901fa29bc0728527152e05145d881018596001a07ec2230dbe085406e8167032e189c0f886a1153d0396328801f04461c445558095132a29bc1f180a902b233ba04ac215022e0b2c5378007179e185c8a9882520de))) (q (q (ReplayFast.packedGroup 6 0x3abc151822f130900460bd8037031a00b470189850fb64514149830c800f068c8a8801f0006406403e92d10596088c89391ed1232020c042905108da03cc813811300ce00c401a8141014602e402d805901ee005430381e90dd200bc4128757000e03440088c07035a06440ce802b026e20340b0871f1bd5001e11180f706fa050412286df02f6017c20781f501be00ec08d8fff0642033c00388d10baa251c13887830f8e0fcc1fb80ef184d017e11191cf03ea04a201ac003003e00d48a89051203201f4968815f08d6016a01ac023251200d401ec099246603b48978150806b07646f3403182b2007c0188043000601840d1809900b6054407681d9007900c6021800d803e088c36f865100ea068c08e803100b60032015ca0705e227c2006c147079a02640a880ed26261b7c00c800d00be00d4015400d8596003201ec1591bcd00c616582230dbe000c16681d105924a240a386870d1e1a6c14680ab0ca200f41eb83d502120444018830101e210f40428317022901a6000800280cf028c033402b96922f0c3fd80910b82023c015406784060bc41034061a512068a02fc079079a223202cc69b086610c4271809280ab43240ab40438e22149c7d6843d01524c54030804303ae015409d815b0996439a02ac85720a2008a021c52703ae07cc3288fad008610f4030837d01524c547cc8685086602bc02a8099284600c400f8119011e1e0400c80951fb6161c0e580fc80ab149c474404f9c7605d476e4049828e000a020c153000500ae07d80f5009d008e02a805e8017002c0024003879e00ac011800300d9008e020802b0aa6008a020c181008201e4055404182b200ae05280770056025c4f68b1b00ce01640248005014e0104034915100f22b943e984232162027424e83ab03de026c05d40a580ce446a04bc06900db01048a880ab00f2008a033c06900ee01e402c804122a200ac0a580ab038a2c6c1cf816880b3012400280a7008201a404b404980ee0124020805927ce464a024c0a500d201b4020804900ee01a403c804122a2019403383c902fd029600f80a30082454405581f502650146072805080db00ac4f6813480d3238403686df00560f240348bbd172606743f7406980da1b6c349868900561f4c24e8069034202f2036c6db0bfe17d436f80410056218c3f78b93170e1f4c23683dd09162e2c5ba80d9070a01a658d816a80570df43a4802b09dd019e23e82c90bf2180c111815d07b9015603680551a2605e4705405f81c605c202ec05d26a6354202ec18f02f634d201bc50f03ba05ec03340358a9a04fa00fc2d7059a001200dd1c9255600da006c43d00110016052805d001a001402f81fd00364d740a986e5017e139400f807100d601a4a1581af01a6078470580471b36018c04c806b045a3b340ff8035048a215c06280e703f602ca034c05f00ba003400f806b014a01c400d800503fa08b44d980c9018201ec69b80631b360114766812f03fe17849048eb5048a01a40fa40c182f233f40b08c48803f029402e80c1000a07f40e181f505a6007a060c0d702f6030206bc0a5003650ac002805d02a6017c00680bf09ca07f49ae86e501ae07d48e483070b9a0554070892902ed03860d680d71c2e0494066891500f602cc6038f0d158a0d440a440c1803650ac052805d122a003402f807b02a602fc272800503fa4d74372818d18da034c06080cb860e07d2060c22d1c2604c40598e190cb60d447088857079209142e980e8816707d48e485cd02aa02cc327884c814b002402ec00d00be006c052854f0376057c0a9942307860172052c01b02a6017c00680a50a9a056405fd0af1bce057c0c6942b15310296293813a801b006c0a992331f5a002400d80ed029e028491994231fda01f404291e723ee00140a9941b081e02fc03281a701d60674026853715f1001602f81fd003626cc060843d001200347f680ed24660014041812b0f32090c0e680cb08b64352006c0e1087a00245f8805f03fa08b400d89b302a61b942dc80a50132003406288571322045c1be8139018e01c40d78237025a079c0f08ea50f66018c3308eb4801b006c0fe80c100be26cc372908f0186040c006810103a6402408592e0814b038421e800900be26d405240e1887a00245f881fd0182006c9ae80f3285604ac093812101c20a744c880ad809a0192052c0a500da2be2052c41300e1017e00d86e500f2017c05280ad035e01b4071c50515f101b602a817b031e342a00dc06d00360f3c03c8076803700040a3816b00da01e4000814701aa47dc40e8b51003501b60b180ab037e01dc0b180ab029a143c071814500562c6c22084350b6620440ff818702f631f46bf806d01a604bc10d816502ce2fc4183816982fe01920b3c20b0a2a08020b2c385073e399c16e83c91cd1058e8fb814d0a1e01020a6c14d03022b920a6c001028e06e20a4c04714b1038e23c86dd01c60524114821f02fa052e03c802b0155052607186dd00ee01e40a2c159015501b6032814502a601b44fb86a50292297428d86e7104a3e1c8bc8a1e829306740a485192556294a036c14502961764895862d106201b20a5c065028a0b8c0a58519029a4aac519414d80ca3e8c0a28a3a829701940a9819d029300047384145801213440a9819900c904f641d91ed027902263298088804b) (ReplayFast.packedGroup 5 0x2ac00185290026007c058824701a9004e0058159004a02aa006c00b02b2004c00680aa802701f403f80810016228c00780030a52047c06a400f80160036006801900170004044800303ea002c020935d0035002e0fa800f10ae50ac020800b002d003e0fa91590d96003c364868d0d1e193c00f8027005250ac002829100ca0104009819d09ca002c098807b122a005c1e485d300420a7c0ff8fdb007e26141349277067a043c00e40298db601e2013c001004e01a40fa80a3017e03b48a894230045009e03480010196007c0398064804b007c9444021806e301a00ec33d1ff20e7c07f40198086054a00bc819034e005c372815300f2508c0768acf09c20a2a00bc08d009d005600a90df1d75005693b90df1d7a0a8c703400b87d2005429783c70016006429783c700160ddca1680a30dba277c89289b326ba02640028079003a029c7ef80b70676055400b808715c1002e29780a30dba1b2c7d5842b0132002a00cc52f0042138c001401581460fa4326852f23e2005400c402186fa14bc02a806480330df400291cf0042029c27594230d1a014a00ac37d0a5e19345f880a31116109423c80052846029c07c80271fbe003c0a1810680130b2c00440118002008a004c009005600a400f800d000e028c36f82c700f2000400a8011005a414400c89b51dc500660d7802501ba046c00c8519031100462368009001a000401586df00f200541638029003e001c00881af005a014400c402d804a037a00cc1dd007200640678033015a48042dc807109b607841a78e0b1b36015c023803f23da20547e2806a8023002436f8079002a0b14163800d000e028c80c915101e60a7420c805b0106048c0358245018604f427281051232037c08d810d1f92181c66d84db009a02d406d869f002100ae014801f001a002400386df058e000401181c320324544828829d00fa11b4968807107a2057c060805d004a34dc03d8edf01be046c0228ee5009a04da014c089001b0024014852920a2056400386df059600ac00480290a524144006815921ce2882006c00902b20b2c014852920a2001c36f800d005701f47f6804b215d0036014800902b20b2c00f800725a242bc9198fad001900a60ac80090052008c8a8829d0276007c00381ce802b0b2c00a40298012056436f82cb00f2005200ccee5126e3d7a00ac007007a42ba004c009009207048a880071039002616580088023084448f86e3126500260048002800f001c0518028800f00c416580090062007c03382cb0146000c0a0800700464a24328801923da004400a819d02e638c463c8e21045e2614178899e802b245476a8ca51c2e)) (q (ReplayFast.packedGroup 3 0x4005800902a60034372802300f200149ae809900de029c1488007000616e4010829f00ca067448a81ff001e0914009801504e60b8c178803f0e7a295c8658fda802b034c0fb80cc8027000c48a800b0dca008c03c807b035e018c70580d3008e0052007c00d00161b94011807900420024002809926ba01bc14f800700ca067448a81ff1322031404580711b36018c70580c7007e146402b400d8016002414e942b219e028404f800900161b9400380030242019408d89910099002e001843d00d1001e21e8003801e000c00581590351000e001800b0032000c006800b02b2007c00392d1215d000e006800b02b2) (ReplayFast.packedGroup 0 0xc5f8800900160004076942322a2001c0084001800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28921 : (runProg 6 (evenMask 217) (s28921,get4 s28921 0) p28921).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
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
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [48] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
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
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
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
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h14 h15 h46 h60 h64 h78 h79 h91 h94 h96 h103 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u95 := (R u128 (R u96 (R u94 Z1636 94) 96) 128)
  have u92 := (R u128 (R u96 (R u94 Z1645 94) 96) 128)
  have u88 := (R u128 (R u96 (R u94 Z1647 94) 96) 128)
  have u80 := (R u128 (R u96 (R u94 Z1648 94) 96) 128)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s28921 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3801,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z989 4),Z5389,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u103 Z2060 103),(R (R Z6588 u46 46) u95 95),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u117 Z2750 117),Z7186,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z170 68),Z4252,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u57 Z1253 57),(R (R Z5705 u60 60) u124 124),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2217,(R Z6767 u88 88),Z2217,Z2217⟩,⟨(R u121 Z2931 121),(R Z7340 u88 88),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u14 Z446 14),Z4600,(R u14 Z446 14),(R u14 Z446 14)⟩,⟨Z1706,Z6018,Z1706,Z1706⟩,⟨Z2385,Z6895,Z2385,Z2385⟩,⟨(R u128 Z3242 128),(R Z7477 u80 80),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R u15 Z718 15),Z5087,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u117 Z1914 117),Z6262,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2607,Z7055,Z2607,Z2607⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3866,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1062 117),(R Z5424 u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u57 Z2102 57),(R Z6658 u46 46),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2782 117),Z7212,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4346 u91 91),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1346,Z5806,Z1346,Z1346⟩,⟨Z2238,(R Z6788 u80 80),Z2238,Z2238⟩,⟨(R u57 Z2951 57),(R (R Z7399 u80 80) u88 88),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4656,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1761,(R Z6086 u46 46),Z1761,Z1761⟩,⟨(R u15 Z2417 15),Z6915,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3327,(R Z7536 u95 95),Z3327,Z3327⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5180 u60 60) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1962,(R (R Z6308 u80 80) u92 92),Z1962,Z1962⟩,⟨Z2658,(R Z7076 u80 80),Z2658,Z2658⟩,Z3606⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4122,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u94 Z1122 94),(R (R (R Z5496 u60 60) u91 91) u124 124),(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨Z2163,Z6717,Z2163,Z2163⟩,⟨(R u117 Z2833 117),(R Z7262 u95 95),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u103 Z317 103),Z4474,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1473,(R (R Z5840 u60 60) u124 124),Z1473,Z1473⟩,⟨Z2275,(R Z6823 u88 88),Z2275,Z2275⟩,⟨(R u57 Z3012 57),(R (R Z7427 u80 80) u88 88),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z599,(R (R Z4682 u60 60) u124 124),Z599,Z599⟩,⟨(R u4 Z1825 4),(R Z6154 u46 46),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z6942 u46 46) u80 80),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3380,(R (R Z7699 u92 92) u95 95),Z3380,Z3380⟩⟩,⟨⟨Z895,Z5228,Z895,Z895⟩,⟨(R u103 Z2005 103),Z6350,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨Z2695,(R Z7115 u88 88),Z2695,Z2695⟩,Z3691⟩⟩,⟨⟨⟨(R u4 Z151 4),Z4206,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R (R Z1180 u88 88) u95 95),Z5571,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2183,Z6742,Z2183,Z2183⟩,⟨(R Z2883 u64 64),(R (R Z7295 u80 80) u88 88),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z373 68),Z4510,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1564,(R (R Z5870 u60 60) u124 124),Z1564,Z1564⟩,⟨Z2325,Z6860,Z2325,Z2325⟩,⟨Z3158,(R (R (R Z7457 u46 46) u80 80) u95 95),Z3158,Z3158⟩⟩,⟨⟨(R u14 Z663 14),Z4716,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u68 Z1862 68),Z6210,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7027 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3491,Z7798,Z3491,Z3491⟩⟩,⟨⟨Z947,Z5302,Z947,Z947⟩,⟨(R u103 Z2026 103),Z6442,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u53 Z2731 53),Z7161,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3826,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u68 Z1012 68),(R (R Z5405 u60 60) u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u103 Z2065 103),Z6602,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u53 Z2754 53),(R (R Z7191 u80 80) u92 92),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z174 68),Z4287,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u121 Z1271 121),(R (R Z5771 u60 60) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2223,Z6773,Z2223,Z2223⟩,⟨(R u121 Z2935 121),(R Z7365 u95 95),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4610 u60 60) u124 124),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1729,Z6036,Z1729,Z1729⟩,⟨(R Z2398 u78 78),Z6901,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨(R u128 Z3292 128),(R (R Z7483 u46 46) u80 80),(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨(R u15 Z722 15),(R Z5101 u91 91),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1937,Z6274,Z1937,Z1937⟩,⟨Z2611,Z7061,Z2611,Z2611⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3875,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1069 117),(R (R (R Z5451 u60 60) u91 91) u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 Z2119 121),Z6666,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u117 Z2786 117),Z7221,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u14 Z248 14),(R Z4367 u91 91),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1358,(R (R Z5814 u60 60) u124 124),Z1358,Z1358⟩,⟨Z2242,(R Z6794 u88 88),Z2242,Z2242⟩,⟨(R u57 Z2955 57),(R Z7404 u80 80),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4663 u60 60) u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1765,(R Z6110 u80 80),Z1765,Z1765⟩,⟨(R u103 Z2432 103),Z6927,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3337,(R Z7582 u92 92),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5191 u60 60) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1966,(R Z6320 u80 80),Z1966,Z1966⟩,⟨Z2662,(R Z7080 u80 80),Z2662,Z2662⟩,Z3635⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4143,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1134,(R (R (R Z5506 u60 60) u91 91) u124 124),Z1134,Z1134⟩,⟨Z2169,(R Z6722 u95 95),Z2169,Z2169⟩,⟨(R u117 (R u103 Z2844 103) 117),Z7272,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4480,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1499 u95 95),(R (R Z5850 u60 60) u124 124),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2291 u124 124),(R Z6827 u88 88),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R u121 Z3036 121),(R (R Z7431 u80 80) u88 88),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u15 Z615 15),Z4690,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u4 Z1833 4),Z6162,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u128 Z2483 128),Z6964,(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3413,(R (R Z7727 u46 46) u92 92),Z3413,Z3413⟩⟩,⟨⟨Z911,Z5256,Z911,Z911⟩,⟨(R u103 Z2010 103),Z6370,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z2713 u124 124),(R Z7125 u92 92),(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3710⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4220,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1198,Z5583,Z1198,Z1198⟩,⟨Z2187,Z6746,Z2187,Z2187⟩,⟨Z2897,(R Z7300 u80 80),Z2897,Z2897⟩⟩,⟨⟨(R u1 Z398 1),Z4566,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1568,Z5966,Z1568,Z1568⟩,⟨Z2336,Z6871,Z2336,Z2336⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z7462 u80 80),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z4723 u60 60) u124 124),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u53 Z1877 53),(R Z6220 u46 46),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2576,Z7034,Z2576,Z2576⟩,⟨Z3500,Z7806,Z3500,Z3500⟩⟩,⟨⟨(R Z967 u91 91),(R (R Z5310 u60 60) u124 124),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2030,(R Z6470 u88 88),Z2030,Z2030⟩,⟨(R u117 Z2737 117),(R Z7168 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3830,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u53 Z1030 53),(R (R Z5412 u60 60) u124 124),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z2072,Z6618,Z2072,Z2072⟩,⟨(R u53 Z2758 53),(R Z7196 u80 80),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4301 u60 60) u124 124),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1288,(R (R Z5786 u60 60) u124 124),Z1288,Z1288⟩,⟨Z2228,Z6777,Z2228,Z2228⟩,⟨(R u121 Z2939 121),Z7380,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z492 u78 78),Z4624,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1738,(R Z6044 u80 80),Z1738,Z1738⟩,⟨Z2402,(R Z6906 u92 92),Z2402,Z2402⟩,⟨(R u128 (R u96 Z3300 96) 128),(R Z7492 u95 95),(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨(R u15 Z727 15),Z5136,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1949 u46 46),Z6282,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2635,Z7065,Z2635,Z2635⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3879,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1098 u30 30),(R Z5471 u91 91),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 Z2126 121),Z6680,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2805,(R Z7235 u88 88),Z2805,Z2805⟩⟩,⟨⟨(R Z275 u78 78),Z4391,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R Z1415 u32 32),Z5821,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2265 u60 60),Z6799,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R u121 Z2979 121),(R (R Z7411 u80 80) u88 88),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4670,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u103 Z1796 103),(R Z6122 u88 88),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u103 Z2444 103),(R Z6933 u80 80),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3353,(R Z7627 u46 46),Z3353,Z3353⟩⟩,⟨⟨Z859,Z5207,Z859,Z859⟩,⟨Z1970,(R Z6328 u80 80),Z1970,Z1970⟩,⟨Z2669,Z7089,Z2669,Z2669⟩,Z3645⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4167,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1151,(R (R Z5548 u60 60) u124 124),Z1151,Z1151⟩,⟨Z2175,Z6729,Z2175,Z2175⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z7279 u46 46),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4496,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u94 Z1531 94),(R (R Z5857 u60 60) u124 124),(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨Z2295,(R Z6848 u95 95),Z2295,Z2295⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7439 u80 80) u92 92),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z4699 u60 60) u124 124),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u4 Z1838 4),(R Z6176 u80 80),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2491,(R (R Z6983 u92 92) u95 95),Z2491,Z2491⟩,⟨Z3427,(R Z7782 u95 95),Z3427,Z3427⟩⟩,⟨⟨Z917,(R (R Z5282 u60 60) u124 124),Z917,Z917⟩,⟨(R u103 Z2014 103),Z6390,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R Z2717 u124 124),(R (R Z7141 u46 46) u95 95),(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3727⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4238,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1207 u32 32),Z5679,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2196,Z6751,Z2196,Z2196⟩,⟨(R u57 Z2914 57),(R Z7304 u80 80),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4577 u60 60) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u15 Z1572 15),(R Z5986 u92 92),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2346,(R Z6879 u46 46),Z2346,Z2346⟩,⟨(R u128 (R u94 Z3199 94) 128),(R Z7466 u80 80),(R u128 (R u94 Z3199 94) 128),(R u128 (R u94 Z3199 94) 128)⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z4727 u60 60) u124 124),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u53 Z1891 53),(R Z6233 u80 80),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2597,(R Z7044 u95 95),Z2597,Z2597⟩,⟨Z3531,(R Z7823 u46 46),Z3531,Z3531⟩⟩,⟨⟨(R u4 Z973 4),(R Z5320 u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z2052 u39 39),(R Z6502 u92 92),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u117 Z2741 117),(R Z7176 u88 88),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3839,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1053 117),(R Z5419 u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u57 Z2086 57),Z6642,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 Z2762 53),(R Z7200 u80 80),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z212 65),Z4311,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u94 Z1320 94),Z5795,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2234,(R (R Z6784 u80 80) u95 95),Z2234,Z2234⟩,⟨(R u121 Z2943 121),Z7389,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z523,(R (R Z4638 u60 60) u124 124),Z523,Z523⟩,⟨Z1749,(R Z6066 u95 95),Z1749,Z1749⟩,⟨(R u15 Z2408 15),Z6911,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R u128 (R u96 Z3310 96) 128),(R (R Z7513 u92 92) u95 95),(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),Z5164,(R u15 (R u14 Z759 14) 15),(R u15 (R u14 Z759 14) 15)⟩,⟨Z1955,(R Z6298 u80 80),Z1955,Z1955⟩,⟨Z2646,(R (R Z7071 u80 80) u92 92),Z2646,Z2646⟩,Z3593⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3883,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u94 Z1110 94),(R (R (R Z5485 u60 60) u91 91) u124 124),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2151,(R Z6694 u46 46),Z2151,Z2151⟩,⟨(R u53 Z2810 53),(R Z7245 u92 92),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z281,Z4408,Z281,Z281⟩,⟨(R Z1469 u30 30),(R (R Z5832 u60 60) u124 124),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2269,(R Z6809 u95 95),Z2269,Z2269⟩,⟨(R Z2998 u124 124),(R Z7421 u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u68 Z574 68),Z4678,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u103 Z1808 103),Z6142,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2461,(R Z6938 u80 80),Z2461,Z2461⟩,⟨Z3372,(R (R Z7657 u88 88) u95 95),Z3372,Z3372⟩⟩,⟨⟨Z887,(R Z5214 u91 91),Z887,Z887⟩,⟨Z1974,(R (R Z6336 u46 46) u80 80),Z1974,Z1974⟩,⟨Z2679,(R (R Z7109 u88 88) u95 95),Z2679,Z2679⟩,Z3674⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4186,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R (R Z1176 u88 88) u95 95),Z5559,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2179,(R Z6736 u88 88),Z2179,Z2179⟩,⟨Z2875,(R Z7287 u46 46),Z2875,Z2875⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4501 u60 60) u124 124),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 (R u94 Z1539 94) 96),(R (R Z5863 u60 60) u124 124),(R u96 (R u94 Z1539 94) 96),(R u96 (R u94 Z1539 94) 96)⟩,⟨(R Z2320 u46 46),(R Z6853 u95 95),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7453 u80 80) u95 95),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4709 u60 60) u124 124),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u68 Z1854 68),(R Z6190 u92 92),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2502 u80 80),(R Z7004 u95 95),(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3465,(R Z7788 u95 95),Z3465,Z3465⟩⟩,⟨⟨Z940,(R (R Z5289 u60 60) u124 124),Z940,Z940⟩,⟨(R u103 Z2022 103),(R Z6414 u95 95),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u53 Z2724 53),(R Z7154 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4244 u60 60) u124 124),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u57 Z1242 57),Z5694,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2207,Z6761,Z2207,Z2207⟩,⟨(R u57 Z2922 57),(R (R Z7334 u88 88) u95 95),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4591,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1689 65),Z6006,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2377,Z6888,Z2377,Z2377⟩,⟨(R Z3233 u64 64),(R Z7472 u80 80),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u15 Z714 15),(R (R Z5070 u60 60) u124 124),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u117 Z1907 117),(R Z6246 u88 88),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2601,(R Z7049 u46 46),Z2601,Z2601⟩,⟨Z3545,(R Z7838 u46 46),Z3545,Z3545⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z5337 u60 60) u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2056,(R (R Z6518 u46 46) u92 92),Z2056,Z2056⟩,⟨(R u117 Z2745 117),Z7182,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3806,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u4 Z990 4),(R (R Z5394 u60 60) u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u103 Z2061 103),(R Z6590 u95 95),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u117 Z2751 117),(R Z7188 u80 80),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z171 68),(R Z4254 u91 91),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u57 Z1254 57),(R (R Z5706 u60 60) u124 124),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2220,(R Z6768 u92 92),Z2220,Z2220⟩,⟨(R u121 Z2932 121),(R (R Z7344 u92 92) u95 95),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u14 Z459 14),Z4604,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1712,Z6022,Z1712,Z1712⟩,⟨Z2386,(R Z6897 u46 46),Z2386,Z2386⟩,⟨(R u128 Z3243 128),(R (R Z7479 u46 46) u80 80),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R u15 Z719 15),(R Z5093 u91 91),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u117 Z1917 117),Z6266,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2608,(R Z7056 u88 88),Z2608,Z2608⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3868,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1064 117),(R Z5425 u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u121 Z2112 121),(R Z6660 u46 46),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u117 Z2783 117),(R Z7218 u95 95),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z225,(R Z4354 u91 91),Z225,Z225⟩,⟨Z1347,(R (R Z5808 u60 60) u124 124),Z1347,Z1347⟩,⟨Z2239,(R (R Z6789 u46 46) u80 80),Z2239,Z2239⟩,⟨(R u57 Z2952 57),(R (R Z7400 u80 80) u92 92),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z546,Z4660,Z546,Z546⟩,⟨Z1762,(R Z6088 u46 46),Z1762,Z1762⟩,⟨(R u15 Z2420 15),(R Z6917 u80 80),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3331,(R Z7562 u46 46),Z3331,Z3331⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5187 u60 60) u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1963,(R (R Z6314 u80 80) u95 95),Z1963,Z1963⟩,⟨Z2659,(R Z7077 u80 80),Z2659,Z2659⟩,Z3613⟩⟩,⟨⟨⟨Z88,(R Z4130 u91 91),Z88,Z88⟩,⟨(R Z1125 u88 88),(R (R (R Z5500 u60 60) u91 91) u124 124),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2164,Z6718,Z2164,Z2164⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z7263 u95 95),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u103 Z323 103),Z4475,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨(R u94 Z1478 94),Z5842,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2281,(R Z6824 u88 88),Z2281,Z2281⟩,⟨(R u57 Z3013 57),(R (R Z7428 u80 80) u88 88),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),(R (R Z4683 u60 60) u124 124),(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨(R u4 Z1827 4),(R Z6156 u46 46),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6943 u80 80),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3382,(R (R Z7702 u92 92) u95 95),Z3382,Z3382⟩⟩,⟨⟨Z899,Z5231,Z899,Z899⟩,⟨(R u103 Z2007 103),(R Z6354 u88 88),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2696,(R Z7116 u88 88),Z2696,Z2696⟩,Z3692⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4214,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1181 u95 95),(R (R Z5574 u60 60) u124 124),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2184,Z6743,Z2184,Z2184⟩,⟨(R u128 Z2890 128),(R (R Z7296 u80 80) u92 92),(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R (R Z384 u80 80) u88 88),Z4511,(R (R Z384 u80 80) u88 88),(R (R Z384 u80 80) u88 88)⟩,⟨(R u15 Z1565 15),(R (R Z5872 u60 60) u124 124),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2328,(R Z6865 u46 46),Z2328,Z2328⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7458 u80 80) u95 95),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R (R (R u14 Z675 14) u30 30) u46 46),Z4718,(R (R (R u14 Z675 14) u30 30) u46 46),(R (R (R u14 Z675 14) u30 30) u46 46)⟩,⟨(R u68 Z1863 68),Z6213,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7028,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3495,(R Z7799 u46 46),Z3495,Z3495⟩⟩,⟨⟨Z956,Z5306,Z956,Z956⟩,⟨(R u103 Z2027 103),(R (R Z6450 u88 88) u92 92),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u53 Z2732 53),(R Z7163 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3827,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z1018 u88 88) u92 92),Z5407,(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨(R u103 Z2066 103),Z6606,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u53 Z2755 53),(R (R Z7193 u80 80) u95 95),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z175,Z4288,Z175,Z175⟩,⟨(R u121 Z1279 121),(R (R Z5776 u60 60) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2224,Z6774,Z2224,Z2224⟩,⟨(R u121 Z2936 121),(R (R Z7366 u46 46) u95 95),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4612 u60 60) u124 124),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1734,Z6038,Z1734,Z1734⟩,⟨(R Z2399 u78 78),(R Z6902 u80 80),(R Z2399 u78 78),(R Z2399 u78 78)⟩,⟨(R u128 Z3293 128),(R (R Z7484 u46 46) u80 80),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R u15 Z723 15),(R (R Z5112 u60 60) u124 124),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R Z1945 u46 46),Z6276,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2613,Z7062,Z2613,Z2613⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3876,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1070,(R Z5452 u91 91),Z1070,Z1070⟩,⟨(R u121 Z2121 121),(R Z6674 u46 46),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2787 117),Z7224,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z251,(R Z4368 u91 91),Z251,Z251⟩,⟨Z1366,(R (R Z5815 u60 60) u124 124),Z1366,Z1366⟩,⟨Z2243,(R Z6795 u92 92),Z2243,Z2243⟩,⟨(R u57 Z2956 57),(R Z7405 u80 80),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4664 u60 60) u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1787 u39 39),(R Z6112 u80 80),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u103 Z2438 103),(R Z6928 u46 46),(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3341,(R Z7586 u92 92),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z849 65),Z5199,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1967,(R Z6322 u80 80),Z1967,Z1967⟩,⟨Z2665,(R Z7083 u88 88),Z2665,Z2665⟩,Z3641⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4163,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1135,(R (R (R Z5507 u60 60) u91 91) u124 124),Z1135,Z1135⟩,⟨Z2171,Z6725,Z2171,Z2171⟩,⟨(R u117 Z2845 117),(R Z7274 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4482,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 (R u94 Z1527 94) 96),(R (R Z5851 u60 60) u124 124),(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩,⟨(R Z2292 u124 124),(R (R Z6830 u92 92) u95 95),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R u121 Z3037 121),(R (R Z7432 u80 80) u88 88),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z644,Z4692,Z644,Z644⟩,⟨(R u4 Z1834 4),Z6170,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2485,(R (R Z6973 u88 88) u95 95),Z2485,Z2485⟩,⟨Z3417,(R (R Z7728 u46 46) u92 92),Z3417,Z3417⟩⟩,⟨⟨Z913,Z5268,Z913,Z913⟩,⟨(R u103 Z2011 103),Z6374,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R Z2714 u124 124),(R Z7137 u95 95),(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3713⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4222,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R Z1203 u32 32),(R (R Z5584 u60 60) u124 124),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2188,Z6748,Z2188,Z2188⟩,⟨(R u128 Z2899 128),(R Z7301 u80 80),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u65 Z415 65),Z4572,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u15 Z1569 15),(R Z5970 u80 80),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2342,(R Z6874 u46 46),Z2342,Z2342⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z7463 u80 80),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z4724 u60 60) u124 124),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u53 Z1879 53),Z6222,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2581,Z7037,Z2581,Z2581⟩,⟨Z3501,Z7810,Z3501,Z3501⟩⟩,⟨⟨(R Z968 u91 91),(R (R Z5311 u60 60) u124 124),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2044,(R (R Z6478 u46 46) u88 88),Z2044,Z2044⟩,⟨(R u117 Z2738 117),Z7170,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3833,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u53 Z1032 53),Z5414,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2076,Z6622,Z2076,Z2076⟩,⟨(R u53 Z2759 53),(R Z7197 u80 80),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4302 u60 60) u124 124),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1302,(R (R Z5787 u60 60) u124 124),Z1302,Z1302⟩,⟨Z2230,(R Z6780 u80 80),Z2230,Z2230⟩,⟨(R u121 Z2940 121),(R Z7384 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z493,Z4635,Z493,Z493⟩,⟨Z1743,Z6046,Z1743,Z1743⟩,⟨Z2404,(R Z6908 u95 95),Z2404,Z2404⟩,⟨(R u128 Z3304 128),(R (R Z7501 u88 88) u92 92),(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5154 u60 60) u124 124),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1950 u46 46),Z6284,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2639,Z7066,Z2639,Z2639⟩,Z3586⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3880,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1100 u30 30),(R Z5473 u91 91),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u121 Z2128 121),Z6682,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2806,(R (R Z7239 u92 92) u95 95),Z2806,Z2806⟩⟩,⟨⟨(R Z276 u78 78),Z4396,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R (R Z1419 u32 32) u60 60),Z5822,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R Z2266 u60 60),Z6801,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u121 Z2980 121),(R (R Z7412 u80 80) u92 92),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4671,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u103 Z1802 103),(R Z6126 u92 92),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R Z2450 u79 79),(R (R Z6934 u80 80) u88 88),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3355,(R (R (R Z7639 u46 46) u88 88) u92 92),Z3355,Z3355⟩⟩,⟨⟨Z864,(R Z5208 u91 91),Z864,Z864⟩,⟨Z1971,(R Z6330 u80 80),Z1971,Z1971⟩,⟨Z2672,(R Z7091 u46 46),Z2672,Z2672⟩,Z3647⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4175,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1154,Z5551,Z1154,Z1154⟩,⟨Z2176,(R Z6733 u80 80),Z2176,Z2176⟩,⟨Z2859,Z7280,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z346 4),Z4498,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u94 Z1533 94),Z5859,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R Z2316 u46 46),(R Z6850 u95 95),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R (R Z7440 u46 46) u80 80) u92 92),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R Z4700 u60 60) u124 124),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u68 Z1848 68),Z6178,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u128 Z2492 128),(R Z6985 u92 92),(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3430,(R (R Z7783 u46 46) u95 95),Z3430,Z3430⟩⟩,⟨⟨Z922,Z5283,Z922,Z922⟩,⟨(R u103 Z2016 103),Z6394,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2718 u124 124),(R Z7142 u95 95),(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4240,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1208 u32 32),(R (R Z5684 u60 60) u124 124),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2198,(R Z6755 u95 95),Z2198,Z2198⟩,⟨(R u57 Z2917 57),(R Z7305 u80 80),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4578 u60 60) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u15 Z1573 15),(R Z5994 u95 95),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2347,Z6884,Z2347,Z2347⟩,⟨(R u128 (R u94 Z3200 94) 128),(R Z7468 u80 80),(R u128 (R u94 Z3200 94) 128),(R u128 (R u94 Z3200 94) 128)⟩⟩,⟨⟨(R u15 Z711 15),(R (R Z4728 u60 60) u124 124),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z6234 u80 80),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2598,Z7046,Z2598,Z2598⟩,⟨Z3534,(R Z7833 u46 46),Z3534,Z3534⟩⟩,⟨⟨(R u4 Z976 4),(R (R (R Z5324 u60 60) u91 91) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z2053 u39 39),(R Z6506 u92 92),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u117 Z2742 117),(R Z7177 u92 92),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3840,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1056 117),(R Z5421 u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u57 Z2089 57),Z6646,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u53 Z2763 53),Z7202,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4314 u91 91),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u94 Z1331 94),(R (R Z5799 u60 60) u124 124),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2235,(R Z6785 u80 80),Z2235,Z2235⟩,⟨(R u121 Z2944 121),(R Z7392 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4647,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1750,Z6070,Z1750,Z1750⟩,⟨(R u15 Z2411 15),Z6912,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R u128 (R Z3311 u124 124) 128),(R Z7516 u92 92),(R u128 (R Z3311 u124 124) 128),(R u128 (R Z3311 u124 124) 128)⟩⟩,⟨⟨(R u15 (R u14 Z760 14) 15),(R (R Z5169 u60 60) u124 124),(R u15 (R u14 Z760 14) 15),(R u15 (R u14 Z760 14) 15)⟩,⟨Z1957,(R (R Z6302 u80 80) u88 88),Z1957,Z1957⟩,⟨Z2647,(R (R Z7073 u80 80) u95 95),Z2647,Z2647⟩,Z3594⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3884,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u94 Z1119 94),(R Z5487 u91 91),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R Z2157 u46 46),Z6702,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u53 Z2817 53),(R Z7259 u95 95),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z304 u39 39),(R (R Z4410 u60 60) u124 124),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R Z1470 u30 30),(R (R Z5835 u60 60) u124 124),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2270,(R Z6814 u46 46),Z2270,Z2270⟩,⟨Z2999,(R (R (R Z7423 u80 80) u88 88) u92 92),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z581 68),Z4679,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1815,Z6146,Z1815,Z1815⟩,⟨Z2463,(R Z6939 u80 80),Z2463,Z2463⟩,⟨Z3373,(R (R Z7674 u46 46) u88 88),Z3373,Z3373⟩⟩,⟨⟨Z888,(R Z5215 u91 91),Z888,Z888⟩,⟨Z1975,(R Z6338 u80 80),Z1975,Z1975⟩,⟨(R Z2691 u60 60),(R Z7110 u88 88),(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3675⟩⟩,⟨⟨⟨(R u4 Z148 4),Z4190,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R (R Z1177 u88 88) u95 95),(R (R Z5563 u60 60) u124 124),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2180,(R Z6737 u92 92),Z2180,Z2180⟩,⟨Z2878,Z7290,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4502 u60 60) u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 (R u94 Z1541 94) 96),(R (R Z5866 u60 60) u124 124),(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩,⟨Z2321,(R Z6854 u95 95),Z2321,Z2321⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7454 u80 80) u95 95),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u14 Z653 14),(R (R Z4710 u60 60) u124 124),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u68 Z1857 68),(R Z6198 u95 95),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7005 u46 46) u95 95),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3467,(R Z7789 u95 95),Z3467,Z3467⟩⟩,⟨⟨Z941,(R (R Z5295 u60 60) u124 124),Z941,Z941⟩,⟨(R u103 Z2023 103),Z6418,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u53 Z2725 53),Z7155,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4249,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u57 Z1248 57),(R (R Z5695 u60 60) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2212,Z6762,Z2212,Z2212⟩,⟨(R u57 Z2928 57),(R Z7337 u88 88),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4592,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1692 65),Z6010,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2379,(R Z6890 u92 92),Z2379,Z2379⟩,⟨(R Z3234 u64 64),(R Z7474 u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u15 Z715 15),Z5071,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z6250 u92 92),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2602,Z7050,Z2602,Z2602⟩,⟨Z3546,(R Z7843 u46 46),Z3546,Z3546⟩⟩,⟨⟨(R u4 Z984 4),(R (R Z5360 u60 60) u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u103 Z2057 103),(R Z6526 u92 92),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u117 Z2747 117),Z7183,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3809,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u68 Z999 68),(R (R Z5400 u60 60) u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u103 Z2062 103),(R Z6592 u95 95),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u117 Z2752 117),(R Z7189 u80 80),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z172 68),Z4266,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u121 Z1268 121),(R (R Z5758 u60 60) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2221,(R Z6770 u95 95),Z2221,Z2221⟩,⟨(R u121 Z2933 121),(R (R Z7349 u46 46) u92 92),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z464,Z4608,Z464,Z464⟩,⟨Z1715,Z6030,Z1715,Z1715⟩,⟨Z2391,Z6898,Z2391,Z2391⟩,⟨(R u128 Z3245 128),(R Z7480 u80 80),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u15 Z720 15),(R (R (R Z5099 u60 60) u91 91) u124 124),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1924,Z6270,Z1924,Z1924⟩,⟨Z2609,(R Z7057 u92 92),Z2609,Z2609⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3873,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1065 117),(R (R (R Z5428 u60 60) u91 91) u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u121 Z2115 121),Z6662,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u117 Z2784 117),Z7219,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z228,(R (R (R Z4358 u60 60) u91 91) u124 124),Z228,Z228⟩,⟨Z1349,(R (R Z5811 u60 60) u124 124),Z1349,Z1349⟩,⟨Z2240,(R Z6790 u80 80),Z2240,Z2240⟩,⟨(R u57 Z2953 57),(R (R Z7402 u80 80) u95 95),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4661 u60 60) u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1763,Z6092,Z1763,Z1763⟩,⟨Z2428,Z6919,Z2428,Z2428⟩,⟨Z3333,(R (R Z7567 u88 88) u92 92),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z840 65),Z5189,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1964,(R (R Z6316 u80 80) u95 95),Z1964,Z1964⟩,⟨Z2660,(R (R Z7078 u46 46) u80 80),Z2660,Z2660⟩,Z3620⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4134,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1129,(R (R (R Z5503 u60 60) u91 91) u124 124),Z1129,Z1129⟩,⟨Z2166,(R Z6719 u88 88),Z2166,Z2166⟩,⟨(R u117 Z2836 117),Z7266,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z328 u79 79),Z4476,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u94 Z1479 94),(R (R Z5844 u60 60) u124 124),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R Z2289 u124 124),(R (R Z6825 u46 46) u88 88),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R u57 Z3014 57),(R (R Z7429 u80 80) u88 88),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 (R u14 Z603 14) 15),(R (R Z4684 u60 60) u124 124),(R u15 (R u14 Z603 14) 15),(R u15 (R u14 Z603 14) 15)⟩,⟨(R u4 Z1828 4),Z6158,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2481,(R Z6944 u80 80),Z2481,Z2481⟩,⟨Z3385,(R (R Z7719 u46 46) u92 92),Z3385,Z3385⟩⟩,⟨⟨Z901,(R (R Z5232 u60 60) u124 124),Z901,Z901⟩,⟨(R u103 Z2008 103),(R Z6358 u92 92),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2698,(R Z7123 u92 92),Z2698,Z2698⟩,Z3694⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4218,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1186,(R (R Z5578 u60 60) u124 124),Z1186,Z1186⟩,⟨Z2185,(R Z6744 u46 46),Z2185,Z2185⟩,⟨(R u128 Z2893 128),(R (R Z7298 u80 80) u95 95),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨Z387,Z4556,Z387,Z387⟩,⟨Z1566,Z5958,Z1566,Z1566⟩,⟨Z2330,Z6866,Z2330,Z2330⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7459 u80 80) u95 95),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R (R (R u14 Z676 14) u30 30) u46 46),(R (R Z4721 u60 60) u124 124),(R (R (R u14 Z676 14) u30 30) u46 46),(R (R (R u14 Z676 14) u30 30) u46 46)⟩,⟨(R u68 Z1864 68),Z6214,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7031 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3496,Z7801,Z3496,Z3496⟩⟩,⟨⟨(R Z964 u91 91),(R (R Z5307 u60 60) u124 124),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u103 Z2028 103),(R (R Z6458 u88 88) u95 95),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u53 Z2735 53),Z7164,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3828,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1023,(R (R Z5409 u60 60) u124 124),Z1023,Z1023⟩,⟨Z2070,Z6610,Z2070,Z2070⟩,⟨(R u53 Z2756 53),(R Z7194 u80 80),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u1 Z176 1),Z4290,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1280 121),(R (R Z5780 u60 60) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2225,(R Z6775 u46 46),Z2225,Z2225⟩,⟨(R u121 Z2937 121),(R Z7367 u95 95),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z490,Z4616,Z490,Z490⟩,⟨Z1735,Z6040,Z1735,Z1735⟩,⟨(R Z2400 u78 78),Z6904,(R Z2400 u78 78),(R Z2400 u78 78)⟩,⟨(R u128 (R u96 Z3294 96) 128),(R Z7486 u80 80),(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨(R u15 Z724 15),Z5114,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R Z1946 u46 46),(R Z6278 u46 46),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2623,Z7063,Z2623,Z2623⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3877,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1076,(R Z5453 u91 91),Z1076,Z1076⟩,⟨(R u121 Z2123 121),Z6677,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2788 117),(R (R Z7227 u88 88) u92 92),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z264,Z4374,Z264,Z264⟩,⟨Z1367,Z5816,Z1367,Z1367⟩,⟨(R Z2263 u60 60),(R Z6797 u95 95),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u121 Z2977 121),(R (R Z7407 u46 46) u80 80),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4667,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1788 u39 39),Z6114,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2439,Z6929,Z2439,Z2439⟩,⟨Z3351,(R Z7599 u95 95),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5205 u60 60) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1968,(R Z6324 u80 80),Z1968,Z1968⟩,⟨Z2666,(R Z7084 u92 92),Z2666,Z2666⟩,Z3642⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4164,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1137,(R (R Z5529 u60 60) u124 124),Z1137,Z1137⟩,⟨Z2173,(R Z6727 u46 46),Z2173,Z2173⟩,⟨(R u117 (R u103 Z2846 103) 117),Z7275,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4488,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 (R u94 Z1528 94) 96),Z5852,(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,⟨(R Z2293 u124 124),(R (R Z6835 u46 46) u92 92),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u121 Z3039 121),(R (R (R Z7435 u80 80) u92 92) u95 95),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z645,(R (R Z4697 u60 60) u124 124),Z645,Z645⟩,⟨(R u4 Z1836 4),Z6172,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u128 Z2486 128),(R Z6976 u88 88),(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3418,(R Z7730 u92 92),Z3418,Z3418⟩⟩,⟨⟨Z914,(R (R Z5274 u60 60) u124 124),Z914,Z914⟩,⟨(R u103 Z2012 103),Z6378,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2715,(R Z7139 u95 95),Z2715,Z2715⟩,Z3719⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4228,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1204 u32 32),(R (R Z5585 u60 60) u124 124),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2189,(R Z6749 u80 80),Z2189,Z2189⟩,⟨(R u128 Z2902 128),(R Z7302 u80 80),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u65 Z418 65),Z4574,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u15 Z1570 15),Z5974,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2344,Z6875,Z2344,Z2344⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R Z7464 u46 46) u80 80),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u15 Z708 15),(R (R Z4725 u60 60) u124 124),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u53 Z1881 53),Z6224,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2582,(R Z7038 u80 80),Z2582,Z2582⟩,⟨Z3505,(R Z7819 u46 46),Z3505,Z3505⟩⟩,⟨⟨(R Z969 u91 91),Z5312,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2046,(R Z6482 u88 88),Z2046,Z2046⟩,⟨(R u117 Z2739 117),(R Z7173 u80 80),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3835,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u53 Z1033 53),(R (R Z5415 u60 60) u124 124),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z2082,Z6634,Z2082,Z2082⟩,⟨(R u53 Z2760 53),(R (R Z7198 u46 46) u80 80),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4303 u60 60) u124 124),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1313 u30 30),Z5789,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2232,(R (R Z6781 u80 80) u88 88),Z2232,Z2232⟩,⟨(R u121 Z2941 121),Z7385,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u15 Z512 15),Z4636,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1744,Z6050,Z1744,Z1744⟩,⟨(R u15 Z2405 15),Z6909,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R u128 (R u96 Z3305 96) 128),(R (R Z7508 u46 46) u88 88),(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5162 u60 60) u124 124),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1952,Z6286,Z1952,Z1952⟩,⟨Z2644,(R Z7069 u80 80),Z2644,Z2644⟩,Z3589⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3881,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1101 u30 30),(R (R (R Z5478 u60 60) u91 91) u124 124),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2136,(R Z6690 u46 46),Z2136,Z2136⟩,⟨(R u53 Z2807 53),(R Z7242 u92 92),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z279 u78 78),Z4398,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R (R Z1420 u32 32) u60 60),(R (R Z5825 u60 60) u124 124),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R Z2267 u60 60),(R Z6802 u46 46),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u121 Z2981 121),(R (R Z7414 u80 80) u95 95),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4672,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u103 Z1803 103),(R Z6134 u95 95),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2454,(R (R Z6935 u80 80) u92 92),Z2454,Z2454⟩,⟨Z3357,(R (R Z7641 u88 88) u92 92),Z3357,Z3357⟩⟩,⟨⟨Z882,(R Z5210 u91 91),Z882,Z882⟩,⟨Z1972,(R Z6332 u80 80),Z1972,Z1972⟩,⟨Z2673,(R Z7098 u95 95),Z2673,Z2673⟩,Z3651⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4178 u60 60) u124 124),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1155,(R (R Z5556 u60 60) u124 124),Z1155,Z1155⟩,⟨Z2177,Z6734,Z2177,Z2177⟩,⟨Z2869,Z7284,Z2869,Z2869⟩⟩,⟨⟨(R u4 Z347 4),Z4499,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u94 Z1535 94),(R (R Z5860 u60 60) u124 124),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R Z2318 u46 46),(R Z6851 u95 95),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7441 u80 80) u92 92),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4704,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u68 Z1851 68),Z6182,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u128 Z2494 128),(R Z6989 u92 92),(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3456,(R Z7784 u95 95),Z3456,Z3456⟩⟩,⟨⟨Z935,Z5284,Z935,Z935⟩,⟨(R u103 Z2018 103),(R Z6402 u88 88),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u53 Z2721 53),(R Z7143 u95 95),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3730⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4241 u60 60) u124 124),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1235,(R (R Z5690 u60 60) u124 124),Z1235,Z1235⟩,⟨Z2200,Z6758,Z2200,Z2200⟩,⟨(R u57 Z2918 57),(R Z7323 u95 95),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4579 u60 60) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1575 u32 32),Z5998,(R Z1575 u32 32),(R Z1575 u32 32)⟩,⟨Z2375,(R Z6886 u80 80),Z2375,Z2375⟩,⟨Z3211,(R (R Z7470 u46 46) u80 80),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z712 15),Z4730,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u117 Z1903 117),(R Z6236 u80 80),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2599,Z7047,Z2599,Z2599⟩,⟨Z3539,Z7835,Z3539,Z3539⟩⟩,⟨⟨(R u4 Z978 4),(R Z5325 u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z2054 u39 39),(R Z6510 u92 92),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u117 Z2743 117),(R Z7179 u95 95),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3854,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1058 117),(R Z5422 u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u57 Z2095 57),Z6654,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2780 117),(R Z7203 u88 88),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4338 u91 91),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1334,Z5801,Z1334,Z1334⟩,⟨Z2236,(R Z6786 u80 80),Z2236,Z2236⟩,⟨(R u121 Z2945 121),(R Z7393 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z543 u91 91),Z4651,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1755,Z6078,Z1755,Z1755⟩,⟨Z2413,(R Z6913 u46 46),Z2413,Z2413⟩,⟨Z3317,(R (R Z7518 u46 46) u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),(R (R Z5175 u60 60) u124 124),(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨Z1959,(R (R Z6304 u80 80) u88 88),Z1959,Z1959⟩,⟨Z2648,(R Z7074 u80 80),Z2648,Z2648⟩,Z3595⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3885,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u94 Z1120 94),(R (R (R Z5491 u60 60) u91 91) u124 124),(R u94 Z1120 94),(R u94 Z1120 94)⟩,⟨(R Z2161 u46 46),Z6714,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u53 Z2819 53),(R Z7260 u95 95),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z310,Z4418,Z310,Z310⟩,⟨(R Z1471 u30 30),(R (R Z5836 u60 60) u124 124),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2272,(R (R Z6820 u88 88) u95 95),Z2272,Z2272⟩,⟨(R u57 Z3010 57),(R (R (R Z7425 u80 80) u88 88) u95 95),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4680,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1818,Z6148,Z1818,Z1818⟩,⟨Z2472,(R Z6940 u80 80),Z2472,Z2472⟩,⟨Z3375,(R Z7675 u88 88),Z3375,Z3375⟩⟩,⟨⟨Z890,(R (R (R Z5219 u60 60) u91 91) u124 124),Z890,Z890⟩,⟨Z1976,(R Z6340 u80 80),Z1976,Z1976⟩,⟨(R Z2692 u60 60),(R Z7112 u88 88),(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3677⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4194 u91 91),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R Z1178 u88 88),Z5565,(R Z1178 u88 88),(R Z1178 u88 88)⟩,⟨Z2181,(R Z6739 u95 95),Z2181,Z2181⟩,⟨(R Z2880 u64 64),(R Z7293 u80 80),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z361 68),Z4506,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u94 Z1544 94),(R (R Z5867 u60 60) u124 124),(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨Z2322,Z6857,Z2322,Z2322⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7455 u80 80) u95 95),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u14 Z654 14),(R (R Z4711 u60 60) u124 124),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u68 Z1859 68),Z6202,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7006 u95 95),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3488,(R (R Z7791 u46 46) u95 95),Z3488,Z3488⟩⟩,⟨⟨Z942,Z5297,Z942,Z942⟩,⟨(R u103 Z2024 103),Z6422,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u53 Z2728 53),(R Z7159 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3737⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4250,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u57 Z1250 57),(R (R Z5699 u60 60) u124 124),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2215,(R Z6764 u80 80),Z2215,Z2215⟩,⟨(R u57 Z2929 57),(R Z7338 u88 88),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z436,Z4593,Z436,Z436⟩,⟨(R u65 Z1694 65),(R Z6014 u46 46),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2380,(R Z6892 u95 95),Z2380,Z2380⟩,⟨(R Z3235 u64 64),(R (R Z7475 u46 46) u80 80),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u15 Z716 15),Z5072,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z6258 u95 95),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2604,Z7051,Z2604,Z2604⟩,⟨Z3547,(R Z7844 u46 46),Z3547,Z3547⟩⟩,⟨⟨(R u4 Z986 4),(R (R Z5379 u60 60) u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u103 Z2058 103),(R Z6570 u95 95),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u117 Z2748 117),(R Z7184 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3823,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1006 68),Z5402,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u103 Z2064 103),(R Z6594 u95 95),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2753,(R (R Z7190 u80 80) u88 88),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z173 68),Z4274,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 Z1270 121),(R (R Z5765 u60 60) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2222,Z6772,Z2222,Z2222⟩,⟨(R u121 Z2934 121),(R Z7364 u95 95),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z476,(R (R Z4609 u60 60) u124 124),Z476,Z476⟩,⟨Z1724,Z6034,Z1724,Z1724⟩,⟨(R Z2397 u78 78),Z6899,(R Z2397 u78 78),(R Z2397 u78 78)⟩,⟨(R Z3263 u95 95),(R Z7481 u80 80),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R u15 Z721 15),(R Z5100 u91 91),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1931,Z6272,Z1931,Z1931⟩,⟨Z2610,(R Z7059 u95 95),Z2610,Z2610⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3874,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1067 117),(R Z5445 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 Z2117 121),Z6664,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u117 Z2785 117),Z7220,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u14 Z243 14),(R (R (R Z4359 u60 60) u91 91) u124 124),(R u14 Z243 14),(R u14 Z243 14)⟩,⟨Z1353,Z5812,Z1353,Z1353⟩,⟨Z2241,(R Z6791 u80 80),Z2241,Z2241⟩,⟨(R u57 Z2954 57),(R Z7403 u80 80),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4662 u60 60) u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1764,Z6106,Z1764,Z1764⟩,⟨(R u103 Z2429 103),(R Z6923 u95 95),(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3335,(R Z7576 u88 88),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5190 u60 60) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1965,(R Z6318 u80 80),Z1965,Z1965⟩,⟨Z2661,(R Z7079 u80 80),Z2661,Z2661⟩,Z3633⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4142,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1131,(R Z5505 u91 91),Z1131,Z1131⟩,⟨Z2167,(R Z6720 u92 92),Z2167,Z2167⟩,⟨(R u117 Z2843 117),Z7269,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z334,Z4478,Z334,Z334⟩,⟨(R u94 Z1481 94),(R (R Z5847 u60 60) u124 124),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2290,(R Z6826 u88 88),Z2290,Z2290⟩,⟨(R u57 Z3015 57),(R (R (R Z7430 u46 46) u80 80) u88 88),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u14 Z609 14),Z4688,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u4 Z1831 4),Z6160,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2482,Z6952,Z2482,Z2482⟩,⟨Z3412,(R (R Z7723 u46 46) u92 92),Z3412,Z3412⟩⟩,⟨⟨Z908,Z5234,Z908,Z908⟩,⟨(R u103 Z2009 103),(R Z6366 u95 95),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2699,(R (R Z7124 u46 46) u92 92),Z2699,Z2699⟩,Z3696⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4219,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1195,(R (R Z5581 u60 60) u124 124),Z1195,Z1195⟩,⟨Z2186,Z6745,Z2186,Z2186⟩,⟨(R u128 Z2896 128),(R Z7299 u80 80),(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u1 Z389 1),Z4564,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u15 Z1567 15),Z5962,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2334,(R Z6870 u46 46),Z2334,Z2334⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z7461 u80 80),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),(R (R Z4722 u60 60) u124 124),(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨Z1871,(R Z6218 u46 46),Z1871,Z1871⟩,⟨Z2560,(R Z7032 u46 46),Z2560,Z2560⟩,⟨Z3498,Z7803,Z3498,Z3498⟩⟩,⟨⟨Z966,Z5309,Z966,Z966⟩,⟨(R u103 Z2029 103),(R Z6462 u88 88),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u53 Z2736 53),(R Z7167 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3829,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u53 Z1027 53),Z5411,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2071,(R Z6614 u46 46),Z2071,Z2071⟩,⟨(R u53 Z2757 53),(R Z7195 u80 80),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u1 Z180 1),Z4298,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1282 u91 91),(R (R Z5783 u60 60) u124 124),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2226,Z6776,Z2226,Z2226⟩,⟨(R u121 Z2938 121),(R Z7368 u95 95),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z491 u78 78),Z4620,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1736,(R Z6042 u80 80),Z1736,Z1736⟩,⟨Z2401,(R Z6905 u88 88),Z2401,Z2401⟩,⟨(R u128 (R u96 Z3299 96) 128),(R Z7490 u92 92),(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨(R u15 Z725 15),(R (R Z5135 u60 60) u124 124),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R Z1948 u46 46),(R Z6280 u46 46),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2634,(R Z7064 u46 46),Z2634,Z2634⟩,Z3583⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3878,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1088,(R (R (R Z5470 u60 60) u91 91) u124 124),Z1088,Z1088⟩,⟨(R u121 Z2125 121),Z6678,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2789 117),(R (R Z7229 u88 88) u95 95),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z270,Z4382,Z270,Z270⟩,⟨Z1396,(R (R Z5820 u60 60) u124 124),Z1396,Z1396⟩,⟨Z2264,Z6798,Z2264,Z2264⟩,⟨(R u121 Z2978 121),(R Z7408 u80 80),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4668,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1789,Z6118,Z1789,Z1789⟩,⟨(R u103 Z2441 103),(R Z6932 u80 80),(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3352,Z7615,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z854 65),Z5206,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1969,(R Z6326 u80 80),Z1969,Z1969⟩,⟨Z2667,Z7087,Z2667,Z2667⟩,Z3644⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4166,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1138,Z5531,Z1138,Z1138⟩,⟨Z2174,Z6728,Z2174,Z2174⟩,⟨(R u117 Z2847 117),Z7278,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4490,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 (R u94 Z1530 94) 96),(R (R Z5854 u60 60) u124 124),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R Z2294 u124 124),(R Z6836 u92 92),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R (R Z3050 u91 91) u124 124),(R (R Z7438 u80 80) u92 92),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4698 u60 60) u124 124),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u4 Z1837 4),(R Z6174 u80 80),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u128 Z2488 128),(R Z6979 u88 88),(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3422,(R Z7779 u95 95),Z3422,Z3422⟩⟩,⟨⟨Z915,Z5275,Z915,Z915⟩,⟨(R u103 Z2013 103),(R Z6386 u46 46),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R Z2716 u124 124),(R Z7140 u95 95),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3722⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4230,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1205,(R (R Z5677 u60 60) u124 124),Z1205,Z1205⟩,⟨Z2194,Z6750,Z2194,Z2194⟩,⟨(R Z2908 u88 88),(R (R Z7303 u46 46) u80 80),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u65 Z421 65),Z4576,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1571,(R Z5982 u88 88),Z1571,Z1571⟩,⟨Z2345,(R Z6878 u46 46),Z2345,Z2345⟩,⟨(R u128 (R u94 Z3197 94) 128),(R Z7465 u80 80),(R u128 (R u94 Z3197 94) 128),(R u128 (R u94 Z3197 94) 128)⟩⟩,⟨⟨(R u15 Z709 15),(R (R Z4726 u60 60) u124 124),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u53 Z1888 53),Z6226,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2585,(R Z7042 u92 92),Z2585,Z2585⟩,⟨Z3530,Z7821,Z3530,Z3530⟩⟩,⟨⟨Z970,(R Z5319 u91 91),Z970,Z970⟩,⟨(R Z2051 u39 39),(R (R Z6498 u92 92) u95 95),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u117 Z2740 117),Z7175,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3837,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1038 53),(R (R Z5416 u60 60) u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2083,(R Z6638 u46 46),Z2083,Z2083⟩,⟨(R u53 Z2761 53),(R Z7199 u80 80),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4304 u60 60) u124 124),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u94 Z1319 94),(R (R Z5793 u60 60) u124 124),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2233,(R (R Z6782 u80 80) u92 92),Z2233,Z2233⟩,⟨(R u121 Z2942 121),(R Z7388 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z517,(R (R Z4637 u60 60) u124 124),Z517,Z517⟩,⟨Z1746,(R Z6054 u88 88),Z1746,Z1746⟩,⟨Z2407,Z6910,Z2407,Z2407⟩,⟨(R u128 (R u96 Z3306 96) 128),(R Z7510 u88 88),(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨(R u15 Z731 15),Z5163,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1954,(R Z6294 u80 80),Z1954,Z1954⟩,⟨Z2645,(R (R Z7070 u80 80) u88 88),Z2645,Z2645⟩,Z3591⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3882,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u94 Z1107 94),(R Z5479 u91 91),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2150,(R Z6692 u46 46),Z2150,Z2150⟩,⟨(R u53 Z2808 53),(R (R Z7244 u46 46) u92 92),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z280 u78 78),Z4406,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1447,(R (R Z5829 u60 60) u124 124),Z1447,Z1447⟩,⟨(R Z2268 u60 60),Z6803,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u121 Z2982 121),(R (R Z7419 u46 46) u80 80),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4676,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1805,Z6138,Z1805,Z1805⟩,⟨Z2459,(R (R Z6937 u80 80) u95 95),Z2459,Z2459⟩,⟨Z3359,(R (R (R Z7656 u46 46) u88 88) u95 95),Z3359,Z3359⟩⟩,⟨⟨Z885,(R Z5212 u91 91),Z885,Z885⟩,⟨Z1973,(R (R Z6334 u46 46) u80 80),Z1973,Z1973⟩,⟨Z2678,(R Z7103 u46 46),Z2678,Z2678⟩,Z3671⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4182,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1167,Z5558,Z1167,Z1167⟩,⟨Z2178,Z6735,Z2178,Z2178⟩,⟨Z2872,Z7285,Z2872,Z2872⟩⟩,⟨⟨(R u4 Z351 4),Z4500,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 (R u94 Z1537 94) 96),(R (R Z5861 u60 60) u124 124),(R u96 (R u94 Z1537 94) 96),(R u96 (R u94 Z1537 94) 96)⟩,⟨(R Z2319 u46 46),(R (R Z6852 u46 46) u95 95),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7442 u80 80) u92 92),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z650 u78 78),Z4708,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u68 Z1853 68),(R Z6186 u88 88),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u128 Z2497 128),(R Z7003 u95 95),(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3460,(R (R Z7787 u46 46) u95 95),Z3460,Z3460⟩⟩,⟨⟨Z938,Z5288,Z938,Z938⟩,⟨(R u103 Z2021 103),(R Z6406 u92 92),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u53 Z2722 53),Z7146,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4242 u60 60) u124 124),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u57 Z1239 57),Z5692,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2204,(R Z6760 u46 46),Z2204,Z2204⟩,⟨(R u57 Z2921 57),Z7329,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4584,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u1 Z1663 1),Z6002,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2376,Z6887,Z2376,Z2376⟩,⟨(R Z3232 u64 64),(R Z7471 u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u15 Z713 15),(R Z5058 u91 91),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u117 Z1905 117),Z6238,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2600,Z7048,Z2600,Z2600⟩,⟨Z3540,(R Z7837 u46 46),Z3540,Z3540⟩⟩,⟨⟨(R u4 Z980 4),Z5332,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z2055 u39 39),(R Z6514 u92 92),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u117 Z2744 117),Z7181,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1059 117),(R Z5423 u91 91),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u57 Z2100 57),Z6656,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2781 117),(R Z7206 u95 95),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4344 u91 91),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1338 u92 92),(R (R Z5804 u60 60) u124 124),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2237,(R Z6787 u80 80),Z2237,Z2237⟩,⟨Z2946,Z7395,Z2946,Z2946⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4655,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1760,Z6082,Z1760,Z1760⟩,⟨(R u15 Z2414 15),Z6914,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3321,(R Z7520 u92 92),Z3321,Z3321⟩⟩,⟨⟨Z811,Z5177,Z811,Z811⟩,⟨Z1961,(R (R Z6306 u80 80) u92 92),Z1961,Z1961⟩,⟨Z2649,(R Z7075 u80 80),Z2649,Z2649⟩,Z3596⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3886,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1121,(R Z5493 u91 91),Z1121,Z1121⟩,⟨(R Z2162 u46 46),(R Z6716 u80 80),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u53 Z2821 53),(R (R Z7261 u46 46) u95 95),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u103 Z311 103),Z4419,(R u103 Z311 103),(R u103 Z311 103)⟩,⟨(R Z1472 u30 30),Z5837,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2273,(R Z6821 u88 88),Z2273,Z2273⟩,⟨(R u57 Z3011 57),(R (R Z7426 u80 80) u88 88),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z595 u80 80) u92 92),(R (R Z4681 u60 60) u124 124),(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨(R u4 Z1822 4),Z6150,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6941 u80 80),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3378,(R (R Z7678 u46 46) u88 88),Z3378,Z3378⟩⟩,⟨⟨Z894,(R Z5220 u91 91),Z894,Z894⟩,⟨(R u103 Z2004 103),(R Z6342 u80 80),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2693,(R (R Z7114 u46 46) u88 88),Z2693,Z2693⟩,Z3690⟩⟩,⟨⟨⟨(R u4 Z150 4),Z4198,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R (R Z1179 u88 88) u95 95),(R (R Z5569 u60 60) u124 124),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2182,Z6740,Z2182,Z2182⟩,⟨(R Z2881 u64 64),(R Z7294 u80 80),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z367 68),Z4508,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u94 (R Z1551 u78 78) 94),(R (R Z5869 u60 60) u124 124),(R u94 (R Z1551 u78 78) 94),(R u94 (R Z1551 u78 78) 94)⟩,⟨Z2323,(R Z6859 u46 46),Z2323,Z2323⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7456 u80 80) u95 95),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u14 Z657 14),(R (R Z4712 u60 60) u124 124),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u68 Z1860 68),Z6206,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7023 u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3489,(R Z7794 u95 95),Z3489,Z3489⟩⟩,⟨⟨Z944,(R (R Z5300 u60 60) u124 124),Z944,Z944⟩,⟨(R u103 Z2025 103),(R Z6434 u46 46),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u53 Z2729 53),Z7160,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3738⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4251,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u57 Z1251 57),(R (R Z5702 u60 60) u124 124),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2216,Z6766,Z2216,Z2216⟩,⟨(R u121 Z2930 121),(R (R Z7339 u46 46) u88 88),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z440,Z4596,Z440,Z440⟩,⟨(R u65 Z1700 65),(R Z6016 u46 46),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2382,Z6894,Z2382,Z2382⟩,⟨Z3237,(R Z7476 u80 80),Z3237,Z3237⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z5085 u60 60) u124 124),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z6260 u95 95),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2606,(R Z7053 u80 80),Z2606,Z2606⟩,Z3548⟩,⟨⟨(R u4 Z987 4),(R (R Z5387 u60 60) u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u103 Z2059 103),(R Z6574 u95 95),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u117 Z2749 117),Z7185,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3799⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28921 ok28921)
