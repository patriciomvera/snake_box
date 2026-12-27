import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s29361 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3457387) (lf 122059079778374) (lf 155653)) (node (lf 1319065) (lf 9298077834343338311710) (lf 1319065) (lf 1319065)) (node (lf 5302231115) (lf 1022418279878557708) (lf 5302231115) (lf 5302231115)) (node (lf 16175194287) (lf 1153049057351761932) (lf 16175194287) (lf 16175194287))) (node (node (lf 1384601) (lf 1116979578067157022) (lf 1384601) (lf 1384601)) (node (lf 11745452195) (lf 9298122879135705120814) (lf 11745452195) (lf 11745452195)) (node (lf 14698569923) (lf 122055857823766) (lf 14698569923) (lf 14698569923)) (node (lf 16712114357) (lf 8560009907512451268628) (lf 16712114357) (lf 16712114357))) (node (node (lf 14027071633) (lf 963882479503720524) (lf 14027071633) (lf 14027071633)) (node (lf 1466531) (lf 9298077849736501100602) (lf 1466531) (lf 1466531)) (node (lf 17181573280) (lf 792724800526483494) (lf 17181573280) (lf 17181573280)) (node (lf 1148555360443678942) (lf 1153022669743390742) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 50031738707987) (lf 1144039658134208517) (lf 50031738707987) (lf 50031738707987)) (node (lf 1040431) (lf 1144050653250650190) (lf 1040431) (lf 1040431)) (node (lf 136904835899593) (lf 1044959921408114758) (lf 136904835899593) (lf 136904835899593)) (node (lf 3473717) (lf 8560181050895361425440) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1335431) (lf 3449251) (lf 936857580050448454) (lf 1335431)) (node (lf 12148088997) (lf 9150566932148176764958) (lf 12148088997) (lf 12148088997)) (node (lf 100344827885064449117683724) (lf 693632414584619022) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507191877809) (lf 6493947546356924235790) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11476885643) (lf 1116988373152940039) (lf 11476885643) (lf 11476885643)) (node (lf 12684927117) (lf 9298239972726016966702) (lf 12684927117) (lf 12684927117)) (node (lf 12618104419007622332438) (lf 1022425977399590938) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2040055) (lf 7674737328758622568468) (lf 2040055) (lf 2040055))) (node (node (lf 12013756563) (lf 119855827861582) (lf 12013756563) (lf 12013756563)) (node (lf 103915996881045) (lf 8855419042361449857082) (lf 103915996881045) (lf 103915996881045)) (node (lf 134705812644005) (lf 882802290632196144) (lf 134705812644005) (lf 134705812644005)) (node (lf 3547567) (lf 140747555405846) (lf 3547567) (lf 3547567))) (node (node (lf 10805797013) (lf 1144046255808168048) (lf 10805797013) (lf 10805797013)) (node (lf 14161600707) (lf 9371972930014716657754) (lf 14161600707) (lf 14161600707)) (node (lf 811083) (lf 17181925598) (lf 811083) (lf 811083)) (node (lf 3260743) (lf 1153018272636338212) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1613957) (lf 86870478536709) (lf 1044949469739319376) (lf 1613957)) (node (lf 15503515811) (lf 9372062969021915398174) (lf 15503515811) (lf 15503515811)) (node (lf 12322920481182758551622) (lf 124804099932174) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 958547) (lf 1153012773601722382) (lf 958547) (lf 958547))) (node (node (lf 43433863667727) (lf 1080962874132037637) (lf 43433863667727) (lf 43433863667727)) (node (lf 97318524510375) (lf 9150503893848021368884) (lf 97318524510375) (lf 97318524510375)) (node (lf 1794139) (lf 1022418281220735008) (lf 1794139) (lf 1794139)) (node (lf 141303956185273) (lf 6493947550754970746902) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1237015) (lf 1026938371845161046) (lf 1237015) (lf 1237015)) (node (lf 135251876954262) (lf 9298276008120105762874) (lf 135251876954262) (lf 135251876954262)) (node (lf 131407143297191) (lf 124806918537272) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244303) (lf 1153018271965249562) (lf 3244303) (lf 3244303))) (node (node (lf 1302559) (lf 8412499010814847860766) (lf 1302559) (lf 1302559)) (node (lf 1630279) (lf 9298240003512342544486) (lf 1630279) (lf 1630279)) (node (lf 2056363) (lf 7674512144379207122956) (lf 2056363) (lf 2056363)) (node (lf 3178841) (lf 8560226090190170095654) (lf 3178841) (lf 3178841)))) (node (node (node (lf 598021) (lf 837756401169678366) (lf 598021) (lf 598021)) (node (lf 12416524455) (lf 9150422825756193669166) (lf 12416524455) (lf 12416524455)) (node (lf 16174948553) (lf 140747421278228) (lf 16174948553) (lf 16174948553)) (node (lf 2056403) (lf 1153035863346249742) (lf 2056403) (lf 2056403))) (node (node (lf 3288473615) (lf 981886982408585274) (lf 3288473615) (lf 3288473615)) (node (lf 7583703057) (lf 9371972909123995729972) (lf 7583703057) (lf 7583703057)) (node (lf 17114587355) (lf 1130531060557086752) (lf 17114587355) (lf 17114587355)) (node (lf 2072701) (lf 8560009908611962896406) (lf 2072701) (lf 2072701))) (node (node (lf 5972893719) (lf 1117012562409111557) (lf 5972893719) (lf 5972893719)) (node (lf 11585104749883086422042) (lf 9371972922318135263308) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 66528037642341) (lf 16845865052) (lf 66528037642341) (lf 66528037642341)) (node (lf 3244321) (lf 792721501521838112) (lf 3244321) (lf 3244321))) (node (node (lf 122606352326799) (lf 7527109338470707314718) (lf 122606352326799) (lf 122606352326799)) (node (lf 4899528773) (lf 138002668740688) (lf 4899528773) (lf 4899528773)) (node (lf 1941733) (lf 792710506137124876) (lf 1941733) (lf 1941733)) (node (lf 3391845) (lf 1153030368069730352) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 155655) (lf 3441009) (lf 1044949475376562256) (lf 155655)) (node (lf 11208532131) (lf 1116979577060179998) (lf 11208532131) (lf 11208532131)) (node (lf 14698520779) (lf 1022425976460066828) (lf 14698520779) (lf 14698520779)) (node (lf 1974385) (lf 1153002877996924942) (lf 1974385) (lf 1974385))) (node (node (lf 1138699) (lf 1144001175226662917) (lf 1138699) (lf 1138699)) (node (lf 12550758539) (lf 9150566940944269787182) (lf 12550758539) (lf 12550758539)) (node (lf 16376283332) (lf 140747555495958) (lf 16376283332) (lf 16376283332)) (node (lf 2007269) (lf 7305703368091958116372) (lf 2007269) (lf 2007269))) (node (node (lf 1543675923) (lf 1035940071326973957) (lf 1543675923) (lf 1543675923)) (node (lf 1482805) (lf 1035930175722340410) (lf 1482805) (lf 1482805)) (node (lf 811043) (lf 882796793074057254) (lf 811043) (lf 811043)) (node (lf 17249067249) (lf 999906879482658838) (lf 17249067249) (lf 17249067249))) (node (node (lf 10671579283) (lf 1080990361923141639) (lf 10671579283) (lf 10671579283)) (node (lf 8523309087) (lf 9298185951520720978006) (lf 8523309087) (lf 8523309087)) (node (lf 9150666052579048063176) (lf 1044959922079203408) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3359035) (lf 8560226086891635212320) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597579) (lf 3391869) (lf 122059078959174) (lf 1597579)) (node (lf 1368103) (lf 8855464062964560855070) (lf 1368103) (lf 1368103)) (node (lf 114912724082829) (lf 738668410858405902) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507057660081) (lf 1153006176531857422) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1206973497100812292) (lf 1144009971924451374) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1062952877965000868) (lf 9372080992216517935150) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 135804116066455) (lf 137999044804634) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781975) (lf 1153030366190682132) (lf 16577781975) (lf 16577781975))) (node (node (lf 1243006692703223812) (lf 131950321729614) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 9002857884217955877012) (lf 8486529196882861523002) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003074085041039229092) (lf 122057602654256) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3227913) (lf 1044957169407819798) (lf 3227913) (lf 3227913))) (node (node (lf 12684845205) (lf 1144050653250650119) (lf 12684845205) (lf 12684845205)) (node (lf 11953832472922519257092) (lf 9298276025712291807322) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1958125) (lf 5903597691702104670220) (lf 1958125) (lf 1958125)) (node (lf 3408207) (lf 1153030367264423972) (lf 3408207) (lf 3408207)))) (node (node (node (lf 319495) (lf 117656804573189) (lf 1153049061915164752) (lf 319495)) (node (lf 2751782949) (lf 8486313017503677579310) (lf 2751782949) (lf 2751782949)) (node (lf 62127843434573) (lf 720657310883774484) (lf 62127843434573) (lf 62127843434573)) (node (lf 679987) (lf 7305739393590442262542) (lf 679987) (lf 679987))) (node (node (lf 87420906365067) (lf 1116991671687872519) (lf 87420906365067) (lf 87420906365067)) (node (lf 131403519221903) (lf 1116991671688085556) (lf 131403519221903) (lf 131403519221903)) (node (lf 104576584816600607743361050) (lf 891800693793931296) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1121531563521933496) (lf 693636812161368086) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10256777031044749778950) (lf 1117010364392734806) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 8120639541) (lf 981896874993238092) (lf 8120639541) (lf 8120639541)) (node (lf 9076843046387410583718) (lf 1044959920468590648) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3195157) (lf 1153035864151556122) (lf 3195157) (lf 3195157))) (node (node (lf 18144022421519) (lf 9297942726354516951070) (lf 18144022421519) (lf 18144022421519)) (node (lf 56630687948871) (lf 9372081023002843512934) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584194661) (lf 6493929530858903093260) (lf 7584194661) (lf 7584194661)) (node (lf 3293529) (lf 1044926379995136038) (lf 3293529) (lf 3293529)))) (node (node (node (lf 335897) (lf 86870478929950) (lf 335897) (lf 335897)) (node (lf 15637749925) (lf 8043699246124900122670) (lf 15637749925) (lf 15637749925)) (node (lf 6107619411) (lf 1022405086409916438) (lf 6107619411) (lf 6107619411)) (node (lf 1728691) (lf 140747018567694) (lf 1728691) (lf 1728691))) (node (node (lf 5435957261) (lf 1035930177937129530) (lf 5435957261) (lf 5435957261)) (node (lf 16174686383) (lf 9371981916323250487348) (lf 16174686383) (lf 16174686383)) (node (lf 17114587295) (lf 828752498033885220) (lf 17114587295) (lf 17114587295)) (node (lf 1711436586065690716) (lf 747680007421476886) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 3825475609) (lf 1144034160575987717) (lf 3825475609) (lf 3825475609)) (node (lf 1126002723126591642) (lf 9372081008709192351820) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 66528037642313) (lf 17181728956) (lf 66528037642313) (lf 66528037642313)) (node (lf 3227941) (lf 846777895753285664) (lf 3227941) (lf 3227941))) (node (node (lf 122606218043535) (lf 8412553054010376405022) (lf 122606218043535) (lf 122606218043535)) (node (lf 5436416069) (lf 675616916563476492) (lf 5436416069) (lf 5436416069)) (node (lf 1957999) (lf 1153029266142167052) (lf 1957999) (lf 1957999)) (node (lf 3408231) (lf 140752387964976) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 548875) (lf 3391859) (lf 17181409372) (lf 548875)) (node (lf 1351717) (lf 8412679154799943008286) (lf 1351717) (lf 1351717)) (node (lf 981896882577490058) (lf 137998105280524) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 13577312605488510795824) (lf 6789077437138304417806) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5033385995) (lf 810743599498428462) (lf 5033385995) (lf 5033385995)) (node (lf 12684976293) (lf 8855464071760653877294) (lf 12684976293) (lf 12684976293)) (node (lf 134154513055892) (lf 1022407285701640218) (lf 134154513055892) (lf 134154513055892)) (node (lf 8121147495) (lf 1153018271562596372) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812127763) (lf 1080976069815566412) (lf 1812127763) (lf 1812127763)) (node (lf 11363716797751741530132) (lf 1144016568389845050) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1859747) (lf 124805710544934) (lf 1859747) (lf 1859747)) (node (lf 1157564759124410608) (lf 8560181045397803286550) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 12550627475) (lf 1135033558995271782) (lf 12550627475) (lf 12550627475)) (node (lf 401441) (lf 9371981935014948159574) (lf 401441) (lf 401441)) (node (lf 9150666052579047833768) (lf 14898978904) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3547567) (lf 140748226494496) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 3506557) (lf 140750776664134) (lf 7158066364012550996100)) (node (lf 10847144907794660253702) (lf 8855473070163815612446) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 130306155323533) (lf 828740403405979662) (lf 130306155323533) (lf 130306155323533)) (node (lf 141303419117745) (lf 7674566188674247294990) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1155211) (lf 963869282075574277) (lf 1155211) (lf 1155211)) (node (lf 1062952877964951692) (lf 8043618184630142189620) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 1108003719927611542) (lf 738678306463055904) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 66527500640313) (lf 1153035863748902932) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10268876947) (lf 136348502523982) (lf 10268876947) (lf 10268876947)) (node (lf 16577405079) (lf 9371972912422530613306) (lf 16577405079) (lf 16577405079)) (node (lf 57731273252903) (lf 103366441852984) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178765) (lf 6789122479731647971354) (lf 3178765) (lf 3178765))) (node (node (lf 12684894349) (lf 1144052852273938439) (lf 12684894349) (lf 12684894349)) (node (lf 13490495683) (lf 9371981942711529554020) (lf 13490495683) (lf 13490495683)) (node (lf 1941675) (lf 639588118806249484) (lf 1941675) (lf 1941675)) (node (lf 3178833) (lf 1153018272770555942) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1368199) (lf 131950455947269) (lf 17181687896) (lf 1368199)) (node (lf 3288670245) (lf 9371756733043346669614) (lf 3288670245) (lf 3288670245)) (node (lf 12396576851988690042896) (lf 882786897469407252) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007267) (lf 140750105985038) (lf 2007267) (lf 2007267))) (node (node (lf 6420178585566483398790) (lf 1144013269854748677) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1071953480082866342) (lf 9150548929844295155764) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1126021967331868874) (lf 87967574720544) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1024123) (lf 6493974572352735019030) (lf 1024123) (lf 1024123))) (node (node (lf 10671546515) (lf 1144031962157006934) (lf 10671546515) (lf 10671546515)) (node (lf 12416622745) (lf 9150548943038434689100) (lf 12416622745) (lf 12416622745)) (node (lf 66527500755045) (lf 108864268427334) (lf 66527500755045) (lf 66527500755045)) (node (lf 3326229) (lf 1044957169676255258) (lf 3326229) (lf 3326229))) (node (node (lf 2080595991) (lf 810734799580200990) (lf 2080595991) (lf 2080595991)) (node (lf 127008023060679) (lf 9372081032898448162936) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315693645) (lf 8559964867118130970636) (lf 7315693645) (lf 7315693645)) (node (lf 3440987) (lf 999900284157624368) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1187975) (lf 981871589245796382) (lf 1187975) (lf 1187975)) (node (lf 1400875) (lf 1035923578652573742) (lf 1400875) (lf 1400875)) (node (lf 6107586579) (lf 828744801452490774) (lf 6107586579) (lf 6107586579)) (node (lf 8121131109) (lf 5903633724897170210836) (lf 8121131109) (lf 8121131109))) (node (node (lf 9731956877) (lf 1116994971229945914) (lf 9731956877) (lf 9731956877)) (node (lf 1080961229026295952) (lf 9372080995515052818484) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1144036915530088606) (lf 891802892817186852) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 1139548161054703804) (lf 792716003695263766) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10805780631) (lf 1035953267681312868) (lf 10805780631) (lf 10805780631)) (node (lf 16980091067) (lf 1080983764853276750) (lf 16980091067) (lf 16980091067)) (node (lf 136904835916005) (lf 122058944831556) (lf 136904835916005) (lf 136904835916005)) (node (lf 3211559) (lf 828750298540867616) (lf 3211559) (lf 3211559))) (node (node (lf 999887088878043278) (lf 9297996769550045495326) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 7047159881) (lf 720652912837263372) (lf 7047159881) (lf 7047159881)) (node (lf 7584210991) (lf 1153030365653811212) (lf 7584210991) (lf 7584210991)) (node (lf 3178857) (lf 882806688208945208) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 8560226106682844512324) (lf 1138821)) (node (lf 88255274414891845003001860) (lf 9298122870339612098590) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 59929625501773) (lf 140754333827084) (lf 59929625501773) (lf 59929625501773)) (node (lf 132507192074449) (lf 999881590177972238) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 13624254603) (lf 981880385338818606) (lf 13624254603) (lf 13624254603)) (node (lf 15906250917) (lf 9150620984139798331438) (lf 15906250917) (lf 15906250917)) (node (lf 65426915254343) (lf 1022418280818081818) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986798679) (lf 122058408362004) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161191059) (lf 1135019265344110668) (lf 14161191059) (lf 14161191059)) (node (lf 101716973740197) (lf 9150548933142830039098) (lf 101716973740197) (lf 101716973740197)) (node (lf 107598678076773038304280612) (lf 828759095103651888) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260675) (lf 8560226081394077073430) (lf 3260675) (lf 3260675))) (node (node (lf 14698373275) (lf 1135039056553410672) (lf 14698373275) (lf 14698373275)) (node (lf 4765294659) (lf 9298276023513268551766) (lf 4765294659) (lf 4765294659)) (node (lf 893003) (lf 127558583386204) (lf 893003) (lf 893003)) (node (lf 3260741) (lf 1044957170078908448) (lf 3260741) (lf 3260741)))) (node (node (node (lf 565253) (lf 3408255) (lf 122059750047824) (lf 565253)) (node (lf 127005338443943) (lf 9150666011339979096094) (lf 127005338443943) (lf 127005338443943)) (node (lf 1062963875027697804) (lf 882783598934523918) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 9445818464107209818288) (lf 1153009475066789902) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 13758505101) (lf 1026919677798285317) (lf 13758505101) (lf 13758505101)) (node (lf 26941189316623) (lf 9150422829054728552500) (lf 26941189316623) (lf 26941189316623)) (node (lf 1549287205854838808) (lf 792721501991600160) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 141303956299961) (lf 1044957169273602068) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 12147957909) (lf 139647037456462) (lf 12147957909) (lf 12147957909)) (node (lf 135252279705766) (lf 9371981919621785370682) (lf 135252279705766) (lf 135252279705766)) (node (lf 135805726957799) (lf 1022425979412856888) (lf 135805726957799) (lf 135805726957799)) (node (lf 3293453) (lf 999887088541499418) (lf 3293453) (lf 3293453))) (node (node (lf 103364831690900) (lf 7527055295275178770462) (lf 103364831690900) (lf 103364831690900)) (node (lf 125907840344261) (lf 9298276031209849946212) (lf 125907840344261) (lf 125907840344261)) (node (lf 1958059) (lf 6124985642184786214924) (lf 1958059) (lf 1958059)) (node (lf 3342673) (lf 140750106181670) (lf 3342673) (lf 3342673)))) (node (node (node (lf 335879) (lf 139646903238663) (lf 140753059430504) (lf 335879)) (node (lf 7046832169) (lf 8043618181331607306286) (lf 7046832169) (lf 7046832169)) (node (lf 132505178579145) (lf 124804502618132) (lf 132505178579145) (lf 132505178579145)) (node (lf 2023651) (lf 8560181040999756775438) (lf 2023651) (lf 2023651))) (node (node (lf 783713206178758790) (lf 102263641718842) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1071952929991475342) (lf 9150566944242804670516) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 68725718605901) (lf 122056528912416) (lf 68725718605901) (lf 68725718605901)) (node (lf 2072827) (lf 7674566193072293806102) (lf 2072827) (lf 2072827))) (node (node (lf 1253401) (lf 1035947767908483077) (lf 1253401) (lf 1253401)) (node (lf 136901614280873) (lf 8855419052257054507084) (lf 136901614280873) (lf 136901614280873)) (node (lf 62129454243913) (lf 12617277528) (lf 62129454243913) (lf 62129454243913)) (node (lf 3277079) (lf 6789149504627947126816) (lf 3277079) (lf 3277079))) (node (node (lf 88521357615247) (lf 8855247890182446678046) (lf 88521357615247) (lf 88521357615247)) (node (lf 8486466154191170060422) (lf 137999715950628) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175177933) (lf 846766899294666764) (lf 16175177933) (lf 16175177933)) (node (lf 3244381) (lf 103365904891952) (lf 3244381) (lf 3244381)))) (node (node (node (lf 1253509) (lf 1035914782559158279) (lf 1253509) (lf 1253509)) (node (lf 1433771) (lf 1144009971320078382) (lf 1433771) (lf 1433771)) (node (lf 1728659) (lf 1022425977131155478) (lf 1728659) (lf 1728659)) (node (lf 7852564533) (lf 8559964871516177481748) (lf 7852564533) (lf 7852564533))) (node (node (lf 10805715085) (lf 112155421147141) (lf 10805715085) (lf 10805715085)) (node (lf 12550840499) (lf 8412634134196832010298) (lf 12550840499) (lf 12550840499)) (node (lf 17248690337) (lf 124805576327204) (lf 17248690337) (lf 17248690337)) (node (lf 141304358887647) (lf 7305739397988488773654) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 12416458905) (lf 1117018059967332359) (lf 12416458905) (lf 12416458905)) (node (lf 483375) (lf 1117024657037197390) (lf 483375) (lf 483375)) (node (lf 136904835915945) (lf 1130517868967493702) (lf 136904835915945) (lf 136904835915945)) (node (lf 3211569) (lf 122058408460320) (lf 3211569) (lf 3211569))) (node (node (lf 1297054836638023696) (lf 8412634118803669221406) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 14027399365) (lf 747674510601535500) (lf 14027399365) (lf 14027399365)) (node (lf 8523735087) (lf 1044912086343942156) (lf 8523735087) (lf 8523735087)) (node (lf 3309929) (lf 140749837140024) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 286725) (lf 3285391) (lf 1044943977818423366) (lf 286725)) (node (lf 1319057) (lf 9371864810638310735902) (lf 1319057) (lf 1319057)) (node (lf 6107537483) (lf 103363489062924) (lf 6107537483) (lf 6107537483)) (node (lf 17114718439) (lf 6493920524759159963662) (lf 17114718439) (lf 17114718439))) (node (node (lf 1646745) (lf 1134993975837704197) (lf 1646745) (lf 1646745)) (node (lf 12550791339) (lf 9371909855430677545006) (lf 12550791339) (lf 12550791339)) (node (lf 14698569875) (lf 124809469149206) (lf 14698569875) (lf 14698569875)) (node (lf 16980549861) (lf 7674584206371291693076) (lf 16980549861) (lf 16980549861))) (node (node (lf 14027202705) (lf 981896874993221637) (lf 14027202705) (lf 14027202705)) (node (lf 1466515) (lf 9371864826031473524794) (lf 1466515) (lf 1466515)) (node (lf 827491) (lf 828753597545512998) (lf 827491) (lf 827491)) (node (lf 17249067261) (lf 936852086653059094) (lf 17249067261) (lf 17249067261))) (node (node (lf 50031738707979) (lf 1144039658604183652) (lf 50031738707979) (lf 50031738707979)) (node (lf 1040415) (lf 1144052852273938510) (lf 1040415) (lf 1040415)) (node (lf 136904835899561) (lf 140750776721478) (lf 136904835899561) (lf 136904835899561)) (node (lf 3522869) (lf 1153030366995988512) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597575) (lf 3187075) (lf 999913479773749318) (lf 1597575)) (node (lf 15369314469) (lf 9298140884738121613342) (lf 15369314469) (lf 15369314469)) (node (lf 100344827939109294114947084) (lf 1022401787338113038) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057856689) (lf 6789095451536813932558) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 13624369291) (lf 1116988374160179246) (lf 13624369291) (lf 13624369291)) (node (lf 15906152589) (lf 9372026949020989390894) (lf 15906152589) (lf 15906152589)) (node (lf 122609976631447) (lf 1022431474957811738) (lf 122609976631447) (lf 122609976631447)) (node (lf 17114783975) (lf 891794095985967124) (lf 17114783975) (lf 17114783975))) (node (node (lf 14161240211) (lf 125353386082382) (lf 14161240211) (lf 14161240211)) (node (lf 9002857885867424759972) (lf 9150566947541339553850) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 128108474179749) (lf 891809489886953520) (lf 128108474179749) (lf 128108474179749)) (node (lf 3383707) (lf 122055857766422) (lf 3383707) (lf 3383707))) (node (node (lf 10805797005) (lf 1135043453861691397) (lf 10805797005) (lf 10805797005)) (node (lf 14161633475) (lf 9371981937213971415130) (lf 14161633475) (lf 14161633475)) (node (lf 811051) (lf 140753059471464) (lf 811051) (lf 811051)) (node (lf 3342663) (lf 103365099618340) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1105927) (lf 98965106622469) (lf 140751447752784) (lf 1105927)) (node (lf 15503581351) (lf 9372080983420424912926) (lf 15503581351) (lf 15503581351)) (node (lf 12322920481182758551566) (lf 1044959917650018318) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 974931) (lf 7674638246268285353998) (lf 974931) (lf 974931))) (node (node (lf 81604190059559036492267526) (lf 1080962875676033076) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 97318524510351) (lf 9371864822732938641460) (lf 97318524510351) (lf 97318524510351)) (node (lf 51133398212635) (lf 103364831240224) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153058410315284712) (lf 6789095455934860443670) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10256524826167014998022) (lf 1035945571099918422) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1515577) (lf 9372062984415078187066) (lf 1515577) (lf 1515577)) (node (lf 135805189808295) (lf 122058139525176) (lf 135805189808295) (lf 135805189808295)) (node (lf 3260687) (lf 140750106083354) (lf 3260687) (lf 3260687))) (node (node (lf 18144022454295) (lf 8486285987109820284958) (lf 18144022454295) (lf 18144022454295)) (node (lf 47834058006599) (lf 9372026979807314968678) (lf 47834058006599) (lf 47834058006599)) (node (lf 1663147) (lf 666609716570521612) (lf 1663147) (lf 1663147)) (node (lf 3211609) (lf 1153035864956862502) (lf 3211609) (lf 3211609)))) (node (node (node (lf 204817) (lf 918821190502694917) (lf 204817) (lf 204817)) (node (lf 15637749927) (lf 9297996778346138517550) (lf 15637749927) (lf 15637749927)) (node (lf 16174948497) (lf 140752723279892) (lf 16174948497) (lf 16174948497)) (node (lf 2056371) (lf 122055320862734) (lf 2056371) (lf 2056371))) (node (node (lf 5435957263) (lf 1026922976333217797) (lf 5435957263) (lf 5435957263)) (node (lf 11216124826914795094032) (lf 8855473082258443518004) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14967070879) (lf 140752723378208) (lf 14967070879) (lf 14967070879)) (node (lf 14020088513050675347548) (lf 1153009475603660822) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 2214797333) (lf 1117012563415990362) (lf 2214797333) (lf 2214797333)) (node (lf 1126003273486450858) (lf 9371981929517390020684) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 62129454227529) (lf 14899708003) (lf 62129454227529) (lf 62129454227529)) (node (lf 3277089) (lf 999895885037305888) (lf 3277089) (lf 3277089))) (node (node (lf 87421577519247) (lf 837756397344473118) (lf 87421577519247) (lf 87421577519247)) (node (lf 5436416071) (lf 16845135960) (lf 5436416071) (lf 5436416071)) (node (lf 16980484301) (lf 8560081960708442816524) (lf 16980484301) (lf 16980484301)) (node (lf 3424613) (lf 1153035865627951152) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 548871) (lf 3457393) (lf 140751448539216) (lf 548871)) (node (lf 11476967587) (lf 1134993975838097438) (lf 11476967587) (lf 11476967587)) (node (lf 13758980235) (lf 76972458442764) (lf 13758980235) (lf 13758980235)) (node (lf 62129454063665) (lf 5682272792713718054926) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1006739467) (lf 1144001175697211422) (lf 1006739467) (lf 1006739467)) (node (lf 11879669925) (lf 9298140893534214635566) (lf 11879669925) (lf 11879669925)) (node (lf 14094467220) (lf 720660609418657818) (lf 14094467220) (lf 14094467220)) (node (lf 16443547829) (lf 7674638249566820237332) (lf 16443547829) (lf 16443547829))) (node (node (lf 1812111379) (lf 1035940073541779532) (lf 1812111379) (lf 1812111379)) (node (lf 31339638579237) (lf 1080966172667134010) (lf 31339638579237) (lf 31339638579237)) (node (lf 1876195) (lf 1022425978204897318) (lf 1876195) (lf 1876195)) (node (lf 17249050873) (lf 7674737329858134196246) (lf 17249050873) (lf 17249050873))) (node (node (lf 10671579275) (lf 1080990363466727526) (lf 10671579275) (lf 10671579275)) (node (lf 8523210783) (lf 9371972927815693402198) (lf 8523210783) (lf 8523210783)) (node (lf 9150666052579048063144) (lf 1130531063778312272) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3522875) (lf 1153035864554209312) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1335443) (lf 3416479) (lf 1044943972181147718) (lf 1335443)) (node (lf 10846892702916925472774) (lf 9150611968144450551838) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 112713566560397) (lf 1022407284896333838) (lf 112713566560397) (lf 112713566560397)) (node (lf 141303419314385) (lf 6493974567954688507918) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 9887797105876965343236) (lf 918833285130780677) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1062946280492531852) (lf 7527109350565335220276) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 1108007568553951430) (lf 122056126259226) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2023655) (lf 936830092259754004) (lf 2023655) (lf 2023655))) (node (node (lf 10182836929063844724740) (lf 131948912164871) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12416606375) (lf 8855464078357723643962) (lf 12416606375) (lf 12416606375)) (node (lf 9003056068993060733092) (lf 1044931877553332272) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3260681) (lf 140752387751958) (lf 3260681) (lf 3260681))) (node (node (lf 12684845197) (lf 1144050653854679160) (lf 12684845197) (lf 12684845197)) (node (lf 97926681079912863791333380) (lf 9372063002007264231514) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1941731) (lf 6493893502061884063756) (lf 1941731) (lf 1941731)) (node (lf 3440975) (lf 936838888352776228) (lf 3440975) (lf 3440975)))) (node (node (node (lf 581639) (lf 119855827861509) (lf 14898921560) (lf 581639)) (node (lf 3288670247) (lf 8855247898978539700270) (lf 3288670247) (lf 3288670247)) (node (lf 62127843434513) (lf 738671709393289236) (lf 62127843434513) (lf 62127843434513)) (node (lf 111830139851395718072385586) (lf 999900281875922958) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 96216999387275) (lf 1116991672695062580) (lf 96216999387275) (lf 96216999387275)) (node (lf 96218744414351) (lf 1135006070466002996) (lf 96218744414351) (lf 96218744414351)) (node (lf 12765696388194831515674) (lf 1022425977802244128) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1153058410315186360) (lf 999883789738131478) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 87421443301523) (lf 1135024762163740677) (lf 87421443301523) (lf 87421443301523)) (node (lf 66524279119913) (lf 1144026463994495052) (lf 66524279119913) (lf 66524279119913)) (node (lf 9076870067985174806694) (lf 140749837197368) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3227925) (lf 1044919782925336602) (lf 3227925) (lf 3227925))) (node (node (lf 2214846487) (lf 9371729702649489375262) (lf 2214846487) (lf 2214846487)) (node (lf 98530627489893313900199942) (lf 9298276037806919712880) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8389533805) (lf 7674521151578461880332) (lf 8389533805) (lf 8389533805)) (node (lf 3342681) (lf 140752387883046) (lf 3342681) (lf 3342681)))) (node (node (node (lf 598041) (lf 963857187447488517) (lf 598041) (lf 598041)) (node (lf 12416589993) (lf 8486421103894734667822) (lf 12416589993) (lf 12416589993)) (node (lf 5839151171) (lf 738672808904917014) (lf 5839151171) (lf 5839151171)) (node (lf 9224480056518695862450) (lf 1044957168870948878) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3288604689) (lf 1080966172666970117) (lf 3288604689) (lf 3288604689)) (node (lf 132503030849681) (lf 9372026952319524274228) (lf 132503030849681) (lf 132503030849681)) (node (lf 140202699612375) (lf 1022418281489170468) (lf 140202699612375) (lf 140202699612375)) (node (lf 14020088513050675347548) (lf 999890386807996438) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 5972959257) (lf 1144034160575987719) (lf 5972959257) (lf 5972959257)) (node (lf 12685107381) (lf 1135024762163740750) (lf 12685107381) (lf 12685107381)) (node (lf 66528037642281) (lf 17181925564) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260709) (lf 7305739403486046912544) (lf 3260709) (lf 3260709))) (node (node (lf 720663361889681550) (lf 8486340030305348829214) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 5973286981) (lf 1022399588180606988) (lf 5973286981) (lf 5973286981)) (node (lf 7584211047) (lf 7674737324360576057356) (lf 7584211047) (lf 7584211047)) (node (lf 3424615) (lf 1153049059767681072) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 286739) (lf 3424627) (lf 17181687996) (lf 286739)) (node (lf 55528894308389) (lf 8486466131094915432478) (lf 55528894308389) (lf 55528894308389)) (node (lf 1679437) (lf 124809469067276) (lf 1679437) (lf 1679437)) (node (lf 13577312605488242360368) (lf 7305586271203111387150) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 9597722763) (lf 837765192095219719) (lf 9597722763) (lf 9597722763)) (node (lf 12684976269) (lf 9150611976940543574062) (lf 12684976269) (lf 12684976269)) (node (lf 16376168596) (lf 747682207182929946) (lf 16376168596) (lf 16376168596)) (node (lf 8121147479) (lf 936852086518841364) (lf 8121147479) (lf 8121147479))) (node (node (lf 10134659219) (lf 1117004865827602437) (lf 10134659219) (lf 10134659219)) (node (lf 11363716796102272647188) (lf 8043744288718243676218) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1876069) (lf 138003608813606) (lf 1876069) (lf 1876069)) (node (lf 3162371) (lf 1153030366324899862) (lf 3162371) (lf 3162371))) (node (node (lf 14698111123) (lf 1144040758115811430) (lf 14698111123) (lf 14698111123)) (node (lf 3825606689) (lf 9150666042126304673878) (lf 3825606689) (lf 3825606689)) (node (lf 9150666052578913616040) (lf 127550328954968) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3178821) (lf 122056528855072) (lf 3178821) (lf 3178821)))) (node (node (node (lf 106501) (lf 3539325) (lf 1044957172629045318) (lf 106501)) (node (lf 10847144907794593103878) (lf 9150620975343705309214) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1062963875027697860) (lf 1022418280012775438) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 9445818464107210014928) (lf 720654011879129102) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 13758472331) (lf 963869285364187188) (lf 13758472331) (lf 13758472331)) (node (lf 1433647) (lf 8412553066105004310580) (lf 1433647) (lf 1433647)) (node (lf 1108007568553853078) (lf 1022407286104293408) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 13872496543863466164312) (lf 1044916484390453268) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12147925139) (lf 138546787237893) (lf 12147925139) (lf 12147925139)) (node (lf 12013854871) (lf 8855473085556978401338) (lf 12013854871) (lf 12013854871)) (node (lf 108203214782563847118798918) (lf 124807187726392) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3195149) (lf 7305631313796454940698) (lf 3195149) (lf 3195149))) (node (node (lf 12684796045) (lf 1144052852877934716) (lf 12684796045) (lf 12684796045)) (node (lf 13758931139) (lf 9150666049822886068324) (lf 13758931139) (lf 13758931139)) (node (lf 1958115) (lf 1152999579327774732) (lf 1958115) (lf 1958115)) (node (lf 3211601) (lf 999900283486535718) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1630343) (lf 136348502523909) (lf 140753058463832) (lf 1630343)) (node (lf 3825541157) (lf 7527109347266800336942) (lf 3825541157) (lf 3825541157)) (node (lf 101553901283135817486237712) (lf 891794096724164628) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007251) (lf 1153029266276384782) (lf 2007251) (lf 2007251))) (node (node (lf 711647915559436422) (lf 1144013269854748679) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 8781442908838841073806) (lf 9298122882434240004148) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1126021967331868826) (lf 124805307891744) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1040507) (lf 6789122477532624715798) (lf 1040507) (lf 1040507))) (node (node (lf 14429642899) (lf 1026940568519524357) (lf 14429642899) (lf 14429642899)) (node (lf 16711622837) (lf 9298122895628379537484) (lf 16711622837) (lf 16711622837)) (node (lf 57731273498697) (lf 124807858847814) (lf 57731273498697) (lf 57731273498697)) (node (lf 3162391) (lf 140752387784730) (lf 3162391) (lf 3162391))) (node (node (lf 2080595983) (lf 8043591150937750011934) (lf 2080595983) (lf 2080595983)) (node (lf 127008023044291) (lf 137998105337868) (lf 127008023044291) (lf 127008023044291)) (node (lf 8389501005) (lf 1153003977374351372) (lf 8389501005) (lf 8389501005)) (node (lf 3473755) (lf 8560118009296671146032) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1253511) (lf 1026907583170199557) (lf 1253511) (lf 1253511)) (node (lf 3959808043) (lf 1080959575597367342) (lf 3959808043) (lf 3959808043)) (node (lf 1761491) (lf 103364160151574) (lf 1761491) (lf 1761491)) (node (lf 8121131061) (lf 6493929535256949604372) (lf 8121131061) (lf 8121131061))) (node (node (lf 10805715087) (lf 1144016568389681157) (lf 10805715087) (lf 10805715087)) (node (lf 1466419) (lf 918836583800078394) (lf 1466419) (lf 1466419)) (node (lf 17248805073) (lf 1022425978070679588) (lf 17248805073) (lf 17248805073)) (node (lf 2089087) (lf 999895884366217238) (lf 2089087) (lf 2089087))) (node (node (lf 12416393367) (lf 1080989262411497477) (lf 12416393367) (lf 12416393367)) (node (lf 1548469) (lf 1135026961187029070) (lf 1548469) (lf 1548469)) (node (lf 132506789404873) (lf 1044942872669610052) (lf 132506789404873) (lf 132506789404873)) (node (lf 3227943) (lf 999900283083882528) (lf 3227943) (lf 3227943))) (node (node (lf 999887088878010510) (lf 9371783745845017919518) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 13490512069) (lf 1022405085738827788) (lf 13490512069) (lf 13490512069)) (node (lf 8523735143) (lf 936825694213242892) (lf 8523735143) (lf 8523735143)) (node (lf 3211625) (lf 999907981276004408) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1204357) (lf 3375481) (lf 1153035866970128452) (lf 1204357)) (node (lf 11342749859) (lf 9371909846634584522782) (lf 11342749859) (lf 11342749859)) (node (lf 51132727140365) (lf 666610816820346894) (lf 51132727140365) (lf 51132727140365)) (node (lf 132507192074417) (lf 8559964868217642598414) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10403045515) (lf 1035923578652311557) (lf 10403045515) (lf 10403045515)) (node (lf 12685025421) (lf 9298194936729743179822) (lf 12685025421) (lf 12685025421)) (node (lf 48934106488855) (lf 103364428587034) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114800375) (lf 1044938477575929876) (lf 17114800375) (lf 17114800375))) (node (node (lf 10403111059) (lf 1144026463994478597) (lf 10403111059) (lf 10403111059)) (node (lf 103916265447589) (lf 9298122885732774887482) (lf 103916265447589) (lf 103916265447589)) (node (lf 107598382910851810972958756) (lf 1022418282294476848) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3293443) (lf 1153035863883120662) (lf 3293443) (lf 3293443))) (node (node (lf 102815008776339) (lf 1144046255204073477) (lf 102815008776339) (lf 102815008776339)) (node (lf 13356277955) (lf 9372062999808240975958) (lf 13356277955) (lf 13356277955)) (node (lf 892971) (lf 17180680284) (lf 892971) (lf 892971)) (node (lf 3293509) (lf 1153049058693939232) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1155205) (lf 3441023) (lf 1044949469739286608) (lf 1155205)) (node (lf 15503532199) (lf 9298239963929923944478) (lf 15503532199) (lf 15503532199)) (node (lf 1062962225558880396) (lf 1022425976594284558) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9445818464106941382832) (lf 1153011674090078222) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1679501) (lf 1026919680147488820) (lf 1679501) (lf 1679501)) (node (lf 3288719375) (lf 9297996781644673400884) (lf 3288719375) (lf 3288719375)) (node (lf 12691900403601495359512) (lf 1022413883174158368) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 136905775456441) (lf 140752387735572) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1253525) (lf 981902372551442437) (lf 1253525) (lf 1253525)) (node (lf 135252279705750) (lf 9150666026733141884986) (lf 135252279705750) (lf 135252279705750)) (node (lf 131407277777095) (lf 1022431476971077688) (lf 131407277777095) (lf 131407277777095)) (node (lf 3326221) (lf 1153009475872096282) (lf 3326221) (lf 3326221))) (node (node (lf 103364831690892) (lf 783713201815928862) (lf 103364831690892) (lf 103364831690892)) (node (lf 15369576645) (lf 9372063007504822370404) (lf 15369576645) (lf 15369576645)) (node (lf 1859787) (lf 6493920523659648335884) (lf 1859787) (lf 1859787)) (node (lf 3424599) (lf 999907980068044838) (lf 3424599) (lf 3424599)))) (node (node (node (lf 598023) (lf 783713205641134110) (lf 598023) (lf 598023)) (node (lf 7046897705) (lf 8412553062806469427246) (lf 7046897705) (lf 7046897705)) (node (lf 16174948557) (lf 122055723606036) (lf 16174948557) (lf 16174948557)) (node (lf 2023635) (lf 1153030365788028942) (lf 2023635) (lf 2023635))) (node (node (lf 1187857) (lf 963872580610506757) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 9371927873127721943092) (lf 1450033) (lf 1450033)) (node (lf 191321265094732) (lf 138003608764448) (lf 191321265094732) (lf 191321265094732)) (node (lf 2089211) (lf 720658409657204758) (lf 2089211) (lf 2089211))) (node (node (lf 1677910037) (lf 1035947770123173978) (lf 1677910037) (lf 1677910037)) (node (lf 1116994424494424216) (lf 9150566957436944203852) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 62129454243881) (lf 15235252312) (lf 62129454243881) (lf 62129454243881)) (node (lf 3162395) (lf 7305658338692754096160) (lf 3162395) (lf 3162395))) (node (node (lf 122606352326811) (lf 9150395795362336374814) (lf 122606352326811) (lf 122606352326811)) (node (lf 1035945575462789254) (lf 138000521257008) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1974509) (lf 8560027917512914272268) (lf 1974509) (lf 1974509)) (node (lf 3318163) (lf 1044938479454978096) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1253521) (lf 1035914784774340638) (lf 1253521) (lf 1253521)) (node (lf 1400995) (lf 8486466139891008454702) (lf 1400995) (lf 1400995)) (node (lf 14698602707) (lf 1022431474689376278) (lf 14698602707) (lf 14698602707)) (node (lf 16980582645) (lf 7674539170375017906196) (lf 16980582645) (lf 16980582645))) (node (node (lf 11879456909) (lf 112159246368844) (lf 11879456909) (lf 11879456909)) (node (lf 12148170915) (lf 8486421110491804434490) (lf 12148170915) (lf 12148170915)) (node (lf 17181688016) (lf 1044925280483565604) (lf 17181688016) (lf 17181688016)) (node (lf 9445881521099734106334) (lf 7674674279463350894614) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1269787) (lf 1117018060974129252) (lf 1269787) (lf 1269787)) (node (lf 483359) (lf 1135039055815114830) (lf 483359) (lf 483359)) (node (lf 136905372803301) (lf 108858295648326) (lf 136905372803301) (lf 136905372803301)) (node (lf 3309873) (lf 140750106132512) (lf 3309873) (lf 3309873))) (node (node (lf 10805829785) (lf 8486421095098641645598) (lf 10805829785) (lf 10805829785)) (node (lf 15638012101) (lf 792710506875322380) (lf 15638012101) (lf 15638012101)) (node (lf 7449731119) (lf 140746884317196) (lf 7449731119) (lf 7449731119)) (node (lf 3342697) (lf 140752388030520) (lf 3342697) (lf 3342697)))))) (node (node (node (node (node (lf 548869) (lf 3375473) (lf 140750777450566) (lf 548869)) (node (lf 1335331) (lf 963857187447881758) (lf 1335331) (lf 1335331)) (node (lf 6107553867) (lf 882782499422896140) (lf 6107553867) (lf 6107553867)) (node (lf 16040911023) (lf 7674512145478718750734) (lf 16040911023) (lf 16040911023))) (node (node (lf 1646761) (lf 1134993975837704199) (lf 1646761) (lf 1646761)) (node (lf 11745452171) (lf 8486484154289517969454) (lf 11745452171) (lf 11745452171)) (node (lf 14161584277) (lf 138003608682518) (lf 14161584277) (lf 14161584277)) (node (lf 2072821) (lf 8560027921910960783380) (lf 2072821) (lf 2072821))) (node (node (lf 7674638256168252850316) (lf 981896878013235276) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12550824099) (lf 963872580610670650) (lf 12550824099) (lf 12550824099)) (node (lf 843875) (lf 1022418281623388198) (lf 843875) (lf 843875)) (node (lf 141304358969585) (lf 122058408378390) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 10404224882845061103626) (lf 1144039658738401380) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 3959808031) (lf 8855419057754612645974) (lf 3959808031) (lf 3959808031)) (node (lf 136905372803273) (lf 140754334302278) (lf 136905372803273) (lf 136905372803273)) (node (lf 3277113) (lf 936836689329520672) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1204363) (lf 3219847) (lf 8560226107782356140102) (lf 1204363)) (node (lf 15369412773) (lf 9371927861033094037534) (lf 15369412773) (lf 15369412773)) (node (lf 100344827939107644646129676) (lf 720654012348891150) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 141303419347153) (lf 7305604285601620901902) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 7453250302387237781643) (lf 1135002772669693998) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15906349197) (lf 9298276001523035996206) (lf 15906349197) (lf 15906349197)) (node (lf 118211661586583) (lf 84669039837210) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114783959) (lf 999907978860085268) (lf 17114783959) (lf 17114783959))) (node (node (lf 7748434236364146507923) (lf 126450682937349) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759956) (lf 9298140900131284402234) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 130307497435301) (lf 96763667742768) (lf 130307497435301) (lf 130307497435301)) (node (lf 3178761) (lf 1044917583902113814) (lf 3178761) (lf 3178761))) (node (node (lf 12684894363) (lf 1135043454599921784) (lf 12684894363) (lf 12684894363)) (node (lf 8338874188302428700867) (lf 9150666044325327929434) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 614443) (lf 5460875833932270125068) (lf 614443) (lf 614443)) (node (lf 3440973) (lf 140750106165284) (lf 3440973) (lf 3440973)))) (node (node (node (lf 122887) (lf 112159246352389) (lf 1044957173300133968) (lf 122887)) (node (lf 8486285992611741450374) (lf 6862999539014284247086) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12322920480632667160590) (lf 140752723230734) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 974899) (lf 1153018271159943182) (lf 974899) (lf 974899))) (node (node (lf 81605370651179753903570950) (lf 1116991671687872517) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 97318524477583) (lf 963869282075787316) (lf 97318524477583) (lf 97318524477583)) (node (lf 12765696388745191374922) (lf 124807187529760) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 9445854497302812360888) (lf 7305604289999667413014) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 84023517438318590189256710) (lf 1080981567373705302) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3825639465) (lf 9372080998813587701818) (lf 3825639465) (lf 3825639465)) (node (lf 9076870068535266394310) (lf 138003608961080) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3326223) (lf 999907979262738458) (lf 3326223) (lf 3326223))) (node (node (lf 18144022454287) (lf 8855220868584682405918) (lf 18144022454287) (lf 18144022454287)) (node (lf 56630151028807) (lf 9298276032309361573990) (lf 56630151028807) (lf 56630151028807)) (node (lf 9224444023323630321834) (lf 999880490532110348) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3227993) (lf 122056931475494) (lf 3227993) (lf 3227993)))) (node (node (node (lf 335889) (lf 918821194462494750) (lf 335889) (lf 335889)) (node (lf 11879653541) (lf 9371783754641110941742) (lf 11879653541) (lf 11879653541)) (node (lf 1080978823225868432) (lf 693636812631130134) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1859795) (lf 140747018534926) (lf 1859795) (lf 1859795))) (node (node (lf 2214731789) (lf 1026922978682372154) (lf 2214731789) (lf 2214731789)) (node (lf 11879702697) (lf 9150620987438333214772) (lf 11879702697) (lf 11879702697)) (node (lf 17114587351) (lf 1022408385884373028) (lf 17114587351) (lf 17114587351)) (node (lf 1711436586065756268) (lf 6789149499130388987926) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 3825410069) (lf 1135026961187028997) (lf 3825410069) (lf 3825410069)) (node (lf 1126003273486385306) (lf 9372026965513663807564) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 62129454227497) (lf 127555966140515) (lf 62129454227497) (lf 62129454227497)) (node (lf 3178789) (lf 8560081971703559094304) (lf 3178789) (lf 3178789))) (node (node (lf 122606218076311) (lf 7896044219945569435678) (lf 122606218076311) (lf 122606218076311)) (node (lf 5973286983) (lf 639588119544446988) (lf 5973286983) (lf 5973286983)) (node (lf 2072813) (lf 1153018271025725452) (lf 2072813) (lf 2072813)) (node (lf 3457381) (lf 140749300236336) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 155659) (lf 3482023) (lf 14899707992) (lf 155659)) (node (lf 12013838499) (lf 1144001175227056158) (lf 12013838499) (lf 12013838499)) (node (lf 14698504387) (lf 124803965714444) (lf 14698504387) (lf 14698504387)) (node (lf 13577312605488510992464) (lf 5903633721598635327502) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1812045835) (lf 1144001175226662919) (lf 1812045835) (lf 1812045835)) (node (lf 12685025451) (lf 9371927869829187059758) (lf 12685025451) (lf 12685025451)) (node (lf 16376283284) (lf 1022405086678351898) (lf 16376283284) (lf 16376283284)) (node (lf 2007221) (lf 792714904183635988) (lf 2007221) (lf 2007221))) (node (node (lf 3422724115) (lf 1080976068271767557) (lf 3422724115) (lf 3422724115)) (node (lf 31339638464533) (lf 1116994970222968890) (lf 31339638464533) (lf 31339638464533)) (node (lf 1892579) (lf 1022431475763118118) (lf 1892579) (lf 1892579)) (node (lf 17249050865) (lf 891795195497594902) (lf 17249050865) (lf 17249050865))) (node (node (lf 12550660251) (lf 1117019160485757030) (lf 12550660251) (lf 12550660251)) (node (lf 466993) (lf 9150621006130030886998) (lf 466993) (lf 466993)) (node (lf 8855486620552901755048) (lf 140754334384208) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3350935) (lf 122056528822304) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 3441021) (lf 140750776631366) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 9298185920734395400222) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130306155323589) (lf 747675610113163278) (lf 130306155323589) (lf 130306155323589)) (node (lf 141303419314353) (lf 6789122473134578204686) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1207006482449645572) (lf 918833289090400308) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1062952877965000844) (lf 837768491972378676) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 999917328870719638) (lf 1044919782925426714) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2023639) (lf 999913476418306068) (lf 2023639) (lf 2023639))) (node (node (lf 1243022085866012676) (lf 131950455947342) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 12416606359) (lf 9150611983537613340730) (lf 12416606359) (lf 12416606359)) (node (lf 9003074083391570215076) (lf 1044959919931719728) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293449) (lf 1153049058022850582) (lf 3293449) (lf 3293449))) (node (node (lf 10805747853) (lf 1144052852273938437) (lf 10805747853) (lf 10805747853)) (node (lf 11953940559313576148996) (lf 9372081016405773746266) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 2056429) (lf 7305550241306580729868) (lf 2056429) (lf 2056429)) (node (lf 3457359) (lf 8560226089090658467876) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1171591) (lf 126452897726469) (lf 127550328897624) (lf 1171591)) (node (lf 3825541159) (lf 9150395804158429397038) (lf 3825541159) (lf 3825541159)) (node (lf 62127843418185) (lf 792714904921833492) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023669) (lf 1153022669206519822) (lf 2023669) (lf 2023669))) (node (node (lf 96217938927759) (lf 1135006070465789957) (lf 96217938927759) (lf 96217938927759)) (node (lf 131403384938639) (lf 1144013269854961716) (lf 131403384938639) (lf 131403384938639)) (node (lf 122610245066955) (lf 1022431475360464928) (lf 122610245066955) (lf 122610245066955)) (node (lf 1153058410180968632) (lf 8559982887014198624278) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10671562903) (lf 1135024762902249558) (lf 10671562903) (lf 10671562903)) (node (lf 8120639529) (lf 8486466156383682871372) (lf 8120639529) (lf 8120639529)) (node (lf 1908841) (lf 140752723574840) (lf 1908841) (lf 1908841)) (node (lf 3277077) (lf 122056126201882) (lf 3277077) (lf 3277077))) (node (node (lf 2214846479) (lf 6862999530218191224862) (lf 2214846479) (lf 2214846479)) (node (lf 98531217821732469624815622) (lf 9372063014101892137072) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584194637) (lf 675616915825278988) (lf 7584194637) (lf 7584194637)) (node (lf 3359067) (lf 1153049059096592422) (lf 3359067) (lf 3359067)))) (node (node (node (lf 598057) (lf 963857187447488519) (lf 598057) (lf 598057)) (node (lf 15637815465) (lf 9371864819434403758126) (lf 15637815465) (lf 15637815465)) (node (lf 5839151123) (lf 747680008159674390) (lf 5839151123) (lf 5839151123)) (node (lf 2007157) (lf 140752387686414) (lf 2007157) (lf 2007157))) (node (node (lf 5436088337) (lf 1080966174210916410) (lf 5436088337) (lf 5436088337)) (node (lf 16174686377) (lf 9298276004821570879540) (lf 16174686377) (lf 16174686377)) (node (lf 122610245099679) (lf 103365099675684) (lf 122610245099679) (lf 122610245099679)) (node (lf 1153060609606975724) (lf 1153012774138593302) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 5973155865) (lf 1144034161180262490) (lf 5973155865) (lf 5973155865)) (node (lf 12685107381) (lf 1144031961552699470) (lf 12685107381) (lf 12685107381)) (node (lf 108807751456828358694338600) (lf 891820485003231300) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3309861) (lf 7674674284960909033504) (lf 3309861) (lf 3309861))) (node (node (lf 8191075032088930599054) (lf 8855274911780210950174) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 5973352521) (lf 693631315072991244) (lf 5973352521) (lf 5973352521)) (node (lf 8523751535) (lf 891789697939456012) (lf 8523751535) (lf 8523751535)) (node (lf 3457383) (lf 103366441795640) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 548883) (lf 3473779) (lf 140753059151976) (lf 548883)) (node (lf 10773132748219717271556) (lf 8855401012569777553438) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 51132727140421) (lf 1044912086344032268) (lf 51132727140421) (lf 51132727140421)) (node (lf 13577312604388730732592) (lf 7674521152677973508110) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10403029131) (lf 837765197262700590) (lf 10403029131) (lf 10403029131)) (node (lf 12685025445) (lf 9371972905825460846638) (lf 12685025445) (lf 12685025445)) (node (lf 1761367) (lf 792718203456716826) (lf 1761367) (lf 1761367)) (node (lf 8523800679) (lf 103364025843732) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403094675) (lf 1117004866834595916) (lf 10403094675) (lf 10403094675)) (node (lf 11363716797751741415444) (lf 8486466146488078221370) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 57731139018789) (lf 1044926379995193382) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195139) (lf 936831191771381782) (lf 3195139) (lf 3195139))) (node (node (lf 12550627467) (lf 1144040758250029158) (lf 12550627467) (lf 12550627467)) (node (lf 175925618933792) (lf 9298239994716249522262) (lf 175925618933792) (lf 175925618933792)) (node (lf 909421) (lf 127558583386200) (lf 909421) (lf 909421)) (node (lf 3195205) (lf 1044923081460252704) (lf 3195205) (lf 3195205)))) (node (node (node (lf 172037) (lf 3359103) (lf 140752388145222) (lf 172037)) (node (lf 11342766243) (lf 9298194927933650157598) (lf 11342766243) (lf 11342766243)) (node (lf 936861435992506508) (lf 103363623280654) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 9445818464107210014896) (lf 999887087736193038) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 13758472331) (lf 981883680853491717) (lf 13758472331) (lf 13758472331)) (node (lf 26941189349391) (lf 8486340042399976734772) (lf 26941189349391) (lf 26941189349391)) (node (lf 9076798001593970114710) (lf 747685505717813280) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872496543863466164280) (lf 1044916484390486036) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1220755) (lf 138547525812302) (lf 1220755) (lf 1220755)) (node (lf 16577257623) (lf 9150620990736868098106) (lf 16577257623) (lf 16577257623)) (node (lf 108203214782563847118798886) (lf 882806688678707256) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244301) (lf 7674566195271317061658) (lf 3244301) (lf 3244301))) (node (node (lf 846764701211852940) (lf 6641611579735509680158) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 15369543875) (lf 9298240002412830916708) (lf 15369543875) (lf 15369543875)) (node (lf 2056431) (lf 5534689831825006821388) (lf 2056431) (lf 2056431)) (node (lf 3244369) (lf 1153022670817132582) (lf 3244369) (lf 3244369)))) (node (node (node (lf 139271) (lf 138547525812229) (lf 17181687900) (lf 139271)) (node (lf 7046766629) (lf 837765193437495342) (lf 7046766629) (lf 7046766629)) (node (lf 12396716465226405969936) (lf 1022425976996937748) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2007219) (lf 7674737325460087685134) (lf 2007219) (lf 2007219))) (node (node (lf 783705509597364358) (lf 1144013270459334708) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1071953480082866318) (lf 9371909858729212428340) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 1126021967331803290) (lf 124805307924512) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1007707) (lf 846764700942467094) (lf 1007707) (lf 1007707))) (node (node (lf 14429708439) (lf 1026940570734198874) (lf 14429708439) (lf 14429708439)) (node (lf 16711622825) (lf 9371909871923351961676) (lf 16711622825) (lf 16711622825)) (node (lf 57731273498665) (lf 114361826566224) (lf 57731273498665) (lf 57731273498665)) (node (lf 3211543) (lf 1153049058291286042) (lf 3211543) (lf 3211543))) (node (node (lf 2080563215) (lf 8412526032412612132894) (lf 2080563215) (lf 2080563215)) (node (lf 963880284776317062) (lf 137998642208788) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16175177957) (lf 7674566187574735667212) (lf 16175177957) (lf 16175177957)) (node (lf 3490139) (lf 1153022671488221232) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1384583) (lf 1026907583170199559) (lf 1384583) (lf 1384583)) (node (lf 3959775267) (lf 1116988373153202222) (lf 3959775267) (lf 3959775267)) (node (lf 1794259) (lf 882787996981035030) (lf 1794259) (lf 1794259)) (node (lf 8389566565) (lf 7674521155976508391444) (lf 8389566565) (lf 8389566565))) (node (node (lf 11879456911) (lf 1144016568389681159) (lf 11879456911) (lf 11879456911)) (node (lf 3959857203) (lf 7896125300132025040954) (lf 3959857203) (lf 3959857203)) (node (lf 14966988961) (lf 1022431475628900388) (lf 14966988961) (lf 14966988961)) (node (lf 1720444884832141422) (lf 1153018271696814102) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 10805780629) (lf 1080989263955099748) (lf 10805780629) (lf 10805780629)) (node (lf 16980091061) (lf 1144034160575987790) (lf 16980091061) (lf 16980091061)) (node (lf 132506789404841) (lf 140750642503748) (lf 132506789404841) (lf 132506789404841)) (node (lf 3309863) (lf 1153022670414479392) (lf 3309863) (lf 3309863))) (node (node (lf 1318945) (lf 7896125284738862252062) (lf 1318945) (lf 1318945)) (node (lf 14027399367) (lf 738667311346778124) (lf 14027399367) (lf 14027399367)) (node (lf 7449927759) (lf 8560226075896518934540) (lf 7449927759) (lf 7449927759)) (node (lf 3228009) (lf 1153030368606601272) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1138823) (lf 3408249) (lf 140750642413636) (lf 1138823)) (node (lf 12148056227) (lf 8412697169198452523038) (lf 12148056227) (lf 12148056227)) (node (lf 51132458639373) (lf 675618016075104270) (lf 51132458639373) (lf 51132458639373)) (node (lf 141303419363537) (lf 1153003977508569102) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 11476787339) (lf 1035923580867362862) (lf 11476787339) (lf 11476787339)) (node (lf 15906349233) (lf 9371981913024715604014) (lf 15906349233) (lf 15906349233)) (node (lf 47834326425623) (lf 882790196004290586) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130791) (lf 140750106034196) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013723795) (lf 1144026464598868044) (lf 12013723795) (lf 12013723795)) (node (lf 103916265447573) (lf 9371909862027747311674) (lf 103916265447573) (lf 103916265447573)) (node (lf 107598678058756990325784612) (lf 103365904982064) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3416479) (lf 122055857733654) (lf 3416479) (lf 3416479))) (node (node (lf 102815008776331) (lf 1144046255673950320) (lf 102815008776331) (lf 102815008776331)) (node (lf 13624713411) (lf 9372081014206750490710) (lf 13624713411) (lf 13624713411)) (node (lf 909387) (lf 17181925468) (lf 909387) (lf 909387)) (node (lf 3342661) (lf 8560036937906308562980) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1220741) (lf 3473791) (lf 140751447720016) (lf 1220741)) (node (lf 11745419427) (lf 9372026940224896368670) (lf 11745419427) (lf 11745419427)) (node (lf 1062963875027648652) (lf 1022431474152505358) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 9445818463007429755056) (lf 6789149494732342476814) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1171471) (lf 1035926877187244037) (lf 1171471) (lf 1171471)) (node (lf 25841409253391) (lf 9371783757939645825076) (lf 25841409253391) (lf 25841409253391)) (node (lf 12691900403601495359512) (lf 1130500274231050272) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 141303956283577) (lf 1153049057888632852) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12147957909) (lf 981902375571374166) (lf 12147957909) (lf 12147957909)) (node (lf 1107986675349635222) (lf 9298239979323086733370) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 131407277777063) (lf 101161714253880) (lf 131407277777063) (lf 131407277777063)) (node (lf 3162383) (lf 8560027925209495666714) (lf 3162383) (lf 3162383))) (node (node (lf 103364428988556) (lf 7895990176750040891422) (lf 103364428988556) (lf 103364428988556)) (node (lf 15369609413) (lf 9372081021903331885156) (lf 15369609413) (lf 15369609413)) (node (lf 1859755) (lf 846758103201513484) (lf 1859755) (lf 1859755)) (node (lf 3473751) (lf 1153030367398641702) (lf 3473751) (lf 3473751)))) (node (node (node (lf 139269) (lf 810734803405406238) (lf 139269) (lf 139269)) (node (lf 11342766245) (lf 8486340039101441851438) (lf 11342766245) (lf 11342766245)) (node (lf 14027432081) (lf 1044959918052671508) (lf 14027432081) (lf 14027432081)) (node (lf 2023603) (lf 936826793724870670) (lf 2023603) (lf 2023603))) (node (node (lf 1140973581) (lf 963872583899070522) (lf 1140973581) (lf 1140973581)) (node (lf 7583703087) (lf 8486529193584326639668) (lf 7583703087) (lf 7583703087)) (node (lf 191323345494092) (lf 1044923081460310048) (lf 191323345494092) (lf 191323345494092)) (node (lf 2056411) (lf 720658409925640214) (lf 2056411) (lf 2056411))) (node (node (lf 2214797335) (lf 1080983764853276677) (lf 2214797335) (lf 2214797335)) (node (lf 1531963) (lf 9371927886321861476428) (lf 1531963) (lf 1531963)) (node (lf 66527500755017) (lf 12617277532) (lf 66527500755017) (lf 66527500755017)) (node (lf 3178785) (lf 999890387479085088) (lf 3178785) (lf 3178785))) (node (node (lf 88521357582479) (lf 9297969747952281223198) (lf 88521357582479) (lf 88521357582479)) (node (lf 1035945575395639430) (lf 138001058127928) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16980484325) (lf 747674509863337996) (lf 16980484325) (lf 16980484325)) (node (lf 3514795) (lf 140750106263600) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1384593) (lf 1080950779503951877) (lf 1384593) (lf 1384593)) (node (lf 1532075) (lf 8855401021365870575662) (lf 1532075) (lf 1532075)) (node (lf 14430134467) (lf 82470016581654) (lf 14430134467) (lf 14430134467)) (node (lf 16712114405) (lf 7674566191972782178324) (lf 16712114405) (lf 16712114405))) (node (node (lf 14026940557) (lf 963882476215304197) (lf 14026940557) (lf 14026940557)) (node (lf 12148170899) (lf 8855355991966666555450) (lf 12148170899) (lf 12148170899)) (node (lf 14899871904) (lf 1044959919126413348) (lf 14899871904) (lf 14899871904)) (node (lf 1153061709118619886) (lf 999900282412793878) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 50029859659787) (lf 1135032458745249797) (lf 50029859659787) (lf 50029859659787)) (node (lf 1040443) (lf 1144046255204073550) (lf 1040443) (lf 1040443)) (node (lf 132506789388489) (lf 124807858028614) (lf 132506789388489) (lf 132506789388489)) (node (lf 3375413) (lf 7674737335355692335136) (lf 3375413) (lf 3375413))) (node (node (lf 10805829777) (lf 8855355976573503766558) (lf 10805829777) (lf 10805829777)) (node (lf 15638077641) (lf 1022413881831981068) (lf 15638077641) (lf 15638077641)) (node (lf 16175194343) (lf 140746884349964) (lf 16175194343) (lf 16175194343)) (node (lf 3359083) (lf 1153049060304551992) (lf 3359083) (lf 3359083)))))) (node (node (node (node (node (lf 90119) (lf 3408241) (lf 114361826476112) (lf 90119)) (node (lf 2617548835) (lf 1080950779504345118) (lf 2617548835) (lf 2617548835)) (node (lf 13758980291) (lf 891789698677653516) (lf 13758980291) (lf 13758980291)) (node (lf 17114718383) (lf 999880490666328078) (lf 17114718383) (lf 17114718383))) (node (node (lf 7379454317793767374980) (lf 1134993976576671774) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12550758563) (lf 8855419035764380090414) (lf 12550758563) (lf 12550758563)) (node (lf 16443285653) (lf 1044917583902171158) (lf 16443285653) (lf 16443285653)) (node (lf 16980549813) (lf 999890386673778708) (lf 16980549813) (lf 16980549813))) (node (node (lf 1204243) (lf 1026932871938015237) (lf 1204243) (lf 1204243)) (node (lf 12550824083) (lf 981886979388588090) (lf 12550824083) (lf 12550824083)) (node (lf 811075) (lf 103365233893414) (lf 811075) (lf 811075)) (node (lf 17249067257) (lf 140750106050582) (lf 17249067257) (lf 17249067257))) (node (node (lf 10404368998033136959498) (lf 1080990361923141637) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 8523309103) (lf 9371927891819419615318) (lf 8523309103) (lf 8523309103)) (node (lf 136905372803241) (lf 124808529117264) (lf 136905372803241) (lf 136905372803241)) (node (lf 3309881) (lf 999913477223612448) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1335435) (lf 3375485) (lf 1153035867104346182) (lf 1335435)) (node (lf 8412526037914533249156) (lf 8486529181489698734110) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 114912724082885) (lf 1022405085873045518) (lf 114912724082885) (lf 114912724082885)) (node (lf 141303419347121) (lf 999883789201260558) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1155085) (lf 1144009971319816197) (lf 1155085) (lf 1155085)) (node (lf 846773498378748044) (lf 9372062977818008420398) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 122609976533143) (lf 124804905238554) (lf 122609976533143) (lf 122609976533143)) (node (lf 2089207) (lf 8560181044298291658772) (lf 2089207) (lf 2089207))) (node (node (lf 1220629) (lf 126452897726542) (lf 1220629) (lf 1220629)) (node (lf 9002839869819446395028) (lf 9371927876426256826426) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003074085041039229124) (lf 124806381633584) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3211529) (lf 140747555438614) (lf 3211529) (lf 3211529))) (node (node (lf 10403094669) (lf 1144050653250650117) (lf 10403094669) (lf 10403094669)) (node (lf 1613893) (lf 9372026973210245202010) (lf 1613893) (lf 1613893)) (node (lf 109412288176133264657432618) (lf 5534662810227242549260) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3457357) (lf 999907979933827108) (lf 3457357) (lf 3457357)))) (node (node (node (lf 188423) (lf 9060335621) (lf 140752388227152) (lf 188423)) (node (lf 1384489) (lf 810743595673223214) (lf 1384489) (lf 1384489)) (node (lf 1712209) (lf 140754333843470) (lf 1712209) (lf 1712209)) (node (lf 811091) (lf 846777894545326094) (lf 811091) (lf 811091))) (node (node (lf 81605370723237347941498886) (lf 1116991672560844852) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 131403519221927) (lf 1080962874132250676) (lf 131403519221927) (lf 131403519221927)) (node (lf 12765696388745191309338) (lf 882793494539173920) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 1153058410315284664) (lf 7674539171474529533974) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10256777027746147745798) (lf 1117010363385823237) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 3825639449) (lf 963882476215320652) (lf 3825639449) (lf 3825639449)) (node (lf 9076870068535266394278) (lf 1044936275599843384) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3178773) (lf 8560226083593100328986) (lf 3178773) (lf 3178773))) (node (node (lf 2214846491) (lf 9150368773764572102686) (lf 2214846491) (lf 2214846491)) (node (lf 47834057990211) (lf 9372063008604333998182) (lf 47834057990211) (lf 47834057990211)) (node (lf 1941613) (lf 8559955859918876213260) (lf 1941613) (lf 1941613)) (node (lf 3277145) (lf 1044926379995103270) (lf 3277145) (lf 3277145)))) (node (node (node (lf 598033) (lf 86866653331461) (lf 598033) (lf 598033)) (node (lf 12416524453) (lf 7896125293534955274286) (lf 12416524453) (lf 12416524453)) (node (lf 1728595) (lf 720658410395402262) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 122055320895502) (lf 1859763) (lf 1859763))) (node (node (lf 3288473613) (lf 1035930177802911802) (lf 3288473613) (lf 3288473613)) (node (lf 11879702673) (lf 9298194940028278063156) (lf 11879702673) (lf 11879702673)) (node (lf 14967038111) (lf 792723701014855716) (lf 14967038111) (lf 14967038111)) (node (lf 1711436586065756252) (lf 7305658333195195957270) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 5972893717) (lf 1135026961925505114) (lf 5972893717) (lf 5972893717)) (node (lf 9224218816401005428890) (lf 9372062994310682837068) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 66527500738601) (lf 127558584074344) (lf 66527500738601) (lf 66527500738601)) (node (lf 3195173) (lf 1153018272367902752) (lf 3195173) (lf 3195173))) (node (node (lf 122606218076303) (lf 8043618172535514284062) (lf 122606218076303) (lf 122606218076303)) (node (lf 7047028807) (lf 1022395190134030348) (lf 7047028807) (lf 7047028807)) (node (lf 1941709) (lf 140750105968652) (lf 1941709) (lf 1941709)) (node (lf 3359079) (lf 140749300269104) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 286731) (lf 3359091) (lf 17181409368) (lf 286731)) (node (lf 8338730055520019054755) (lf 8043744273325080887326) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14698504331) (lf 124803965747212) (lf 14698504331) (lf 14698504331)) (node (lf 13577312605488510992432) (lf 6493929531958414721038) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1812062219) (lf 1144001175831429150) (lf 1812062219) (lf 1812062219)) (node (lf 11879669901) (lf 8486529190285791756334) (lf 11879669901) (lf 11879669901)) (node (lf 134154513055892) (lf 738675007928172570) (lf 134154513055892) (lf 134154513055892)) (node (lf 8523817079) (lf 792714904452071444) (lf 8523817079) (lf 8523817079))) (node (node (lf 5570207763) (lf 1080976068271767559) (lf 5570207763) (lf 5570207763)) (node (lf 11363716797751741530148) (lf 1135009369000886330) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1859779) (lf 1130517866820010022) (lf 1859779) (lf 1859779)) (node (lf 17249018097) (lf 999907978994302998) (lf 17249018097) (lf 17249018097))) (node (node (lf 14698143899) (lf 1135033558256893957) (lf 14698143899) (lf 14698143899)) (node (lf 466977) (lf 9298194958719975735382) (lf 466977) (lf 466977)) (node (lf 9150634525732254580904) (lf 16845078616) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3522881) (lf 1044923081460219936) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597603) (lf 3473789) (lf 122059078991942) (lf 1597603)) (node (lf 10847144904496058220550) (lf 9371972897029367824414) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 114912724033677) (lf 792711606386950158) (lf 114912724033677) (lf 114912724033677)) (node (lf 132506789224625) (lf 7305631307199385174030) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1207006482650996740) (lf 98965106835508) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 1062952877562298508) (lf 7896044232040197341236) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 1108007568553951382) (lf 1044959918455324698) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2039929) (lf 8560226080294565445652) (lf 2039929) (lf 2039929))) (node (node (lf 1243022086067363844) (lf 136347495546885) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 12416508055) (lf 9298185936127558189114) (lf 12416508055) (lf 12416508055)) (node (lf 1892455) (lf 140754334122032) (lf 1892455) (lf 1892455)) (node (lf 3326217) (lf 6493974574551758274586) (lf 3326217) (lf 3326217))) (node (node (lf 12684894357) (lf 1144052852743716988) (lf 12684894357) (lf 12684894357)) (node (lf 11953940561512800755716) (lf 9298194966416557129828) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1941707) (lf 7674485122781442850828) (lf 1941707) (lf 1941707)) (node (lf 3490127) (lf 999895885439959078) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1237127) (lf 126452763508743) (lf 17180622936) (lf 1237127)) (node (lf 7046766631) (lf 9297969756748374245422) (lf 7046766631) (lf 7046766631)) (node (lf 62127843418129) (lf 103364025933844) (lf 62127843418129) (lf 62127843418129)) (node (lf 2056437) (lf 122058408312846) (lf 2056437) (lf 2056437))) (node (node (lf 96217938911371) (lf 1135006071204577332) (lf 96217938911371) (lf 96217938911371)) (node (lf 792729753094504590) (lf 8855401024664405458996) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 122610245001371) (lf 1130517866417356832) (lf 122610245001371) (lf 122610245001371)) (node (lf 2056315) (lf 1153006177068728342) (lf 2056315) (lf 2056315))) (node (node (lf 14429659287) (lf 1144031961552699397) (lf 14429659287) (lf 14429659287)) (node (lf 11511308765289616048152) (lf 8855401037858544992332) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 62129454243941) (lf 107764756799556) (lf 62129454243941) (lf 62129454243941)) (node (lf 3293461) (lf 140747823874074) (lf 3293461) (lf 3293461))) (node (node (lf 17044242358287) (lf 7527082316872943042590) (lf 17044242358287) (lf 17044242358287)) (node (lf 127007083520195) (lf 9372081028500401651824) (lf 127007083520195) (lf 127007083520195)) (node (lf 8389501029) (lf 999881590043754508) (lf 8389501029) (lf 8389501029)) (node (lf 3391835) (lf 828759094633889840) (lf 3391835) (lf 3391835)))) (node (node (node (lf 79791760605869320014184452) (lf 963857190736281630) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 15637881001) (lf 981880382318821422) (lf 15637881001) (lf 15637881001)) (node (lf 6107586627) (lf 792716004433461270) (lf 6107586627) (lf 6107586627)) (node (lf 8389599349) (lf 1153049057485979662) (lf 8389599349) (lf 8389599349))) (node (node (lf 5436219409) (lf 1116994970222804997) (lf 5436219409) (lf 5436219409)) (node (lf 16174686353) (lf 9372062981116543303732) (lf 16174686353) (lf 16174686353)) (node (lf 140202699579551) (lf 882795693562429476) (lf 140202699579551) (lf 140202699579551)) (node (lf 9445872513900345131196) (lf 846773497035620374) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10268893333) (lf 1035953265466703877) (lf 10268893333) (lf 10268893333)) (node (lf 1548475) (lf 1035947767908483150) (lf 1548475) (lf 1548475)) (node (lf 132506789404901) (lf 107758784020548) (lf 132506789404901) (lf 132506789404901)) (node (lf 3162407) (lf 828750298272432160) (lf 3162407) (lf 3162407))) (node (node (lf 999887088878043286) (lf 9150422816960100646942) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 7047094345) (lf 1022401787203895308) (lf 7047094345) (lf 7047094345)) (node (lf 7584211023) (lf 999907978323214348) (lf 7584211023) (lf 7584211023)) (node (lf 3506535) (lf 140750106329144) (lf 3506535) (lf 3506535))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539315) (lf 1153030369411907652) (lf 77978150488493595035746308)) (node (lf 10773348921001831055364) (lf 9150548917749667250206) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 44535388872717) (lf 1044959917515800588) (lf 44535388872717) (lf 44535388872717)) (node (lf 141303419363561) (lf 675618015605342222) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 11476770955) (lf 95666571952174) (lf 11476770955) (lf 11476770955)) (node (lf 11879620749) (lf 8855473078959908634670) (lf 11879620749) (lf 11879620749)) (node (lf 48934106587207) (lf 828747000475746330) (lf 48934106587207) (lf 48934106587207)) (node (lf 8523800663) (lf 103364025876500) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013707411) (lf 1135019264605519877) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447603) (lf 8855401027962940342330) (lf 103916265447603) (lf 103916265447603)) (node (lf 107598678076773038304280644) (lf 1044959919260631078) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227907) (lf 999913476552523798) (lf 3227907) (lf 3227907))) (node (node (lf 14698111115) (lf 1135039055815114757) (lf 14698111115) (lf 14698111115)) (node (lf 1597507) (lf 9372026971011221946454) (lf 1597507) (lf 1597507)) (node (lf 893027) (lf 17181925464) (lf 893027) (lf 893027)) (node (lf 3227973) (lf 140748226527264) (lf 3227973) (lf 3227973)))) (node (node (node (lf 303109) (lf 3383707) (lf 1153049061244076102) (lf 303109)) (node (lf 11745435815) (lf 9371981904228622581790) (lf 11745435815) (lf 11745435815)) (node (lf 8707800064226900869260) (lf 124807187382286) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8892402629997261095088) (lf 8560009904213916385294) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1187981) (lf 981883683873701940) (lf 1187981) (lf 1187981)) (node (lf 3288719399) (lf 8855274923874838855732) (lf 3288719399) (lf 3288719399)) (node (lf 66526426882073) (lf 1022408385615937568) (lf 66526426882073) (lf 66526426882073)) (node (lf 13872496543863466033208) (lf 140747421220884) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12147925139) (lf 139646433083397) (lf 12147925139) (lf 12147925139)) (node (lf 101167016493206) (lf 9298194943326812946490) (lf 101167016493206) (lf 101167016493206)) (node (lf 108203214782563297027211302) (lf 891813887933464632) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3260685) (lf 720660608948895770) (lf 3260685) (lf 3260685))) (node (node (lf 87971266199692) (lf 6862972508620426952734) (lf 87971266199692) (lf 87971266199692)) (node (lf 13758963909) (lf 9372026978707803340900) (lf 13758963909) (lf 13758963909)) (node (lf 1958091) (lf 6051198665889813790732) (lf 1958091) (lf 1958091)) (node (lf 3260753) (lf 122058408509478) (lf 3260753) (lf 3260753)))) (node (node (node (lf 204807) (lf 139647037456389) (lf 140753058463836) (lf 204807)) (node (lf 3825606697) (lf 7896044228741662457902) (lf 3825606697) (lf 3825606697)) (node (lf 14027432137) (lf 81370504953876) (lf 14027432137) (lf 14027432137)) (node (lf 2056439) (lf 999907978457432078) (lf 2056439) (lf 2056439))) (node (node (lf 783713206245908614) (lf 918836587625283642) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1071953480082833550) (lf 8855419039062914973748) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1126020317460381850) (lf 137999447457824) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1007675) (lf 7305631311597431685142) (lf 1007675) (lf 1007675))) (node (node (lf 7895918115861830975622) (lf 1026940570868416602) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16711622809) (lf 8486484170782192386124) (lf 16711622809) (lf 16711622809)) (node (lf 66528037642343) (lf 124808529936464) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227927) (lf 8560027928508030550048) (lf 3227927) (lf 3227927))) (node (node (lf 88521357615255) (lf 8486313008707584557086) (lf 88521357615255) (lf 88521357615255)) (node (lf 1035937878814244998) (lf 137999447515168) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16980517101) (lf 1153009474932572172) (lf 16980517101) (lf 16980517101)) (node (lf 3539291) (lf 891816092124102704) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1646727) (lf 1026907585519583262) (lf 1646727) (lf 1646727)) (node (lf 3959775243) (lf 1135002771931119662) (lf 3959775243) (lf 3959775243)) (node (lf 1728707) (lf 891795196235792406) (lf 1728707) (lf 1728707)) (node (lf 8389566517) (lf 675621313871790100) (lf 8389566517) (lf 8389566517))) (node (node (lf 14026940559) (lf 1144016568994218042) (lf 14026940559) (lf 14026940559)) (node (lf 1482931) (lf 8043699252721969889338) (lf 1482931) (lf 1482931)) (node (lf 17248805025) (lf 90166597976100) (lf 17248805025) (lf 17248805025)) (node (lf 141304358953183) (lf 846777895082197014) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 12416393365) (lf 1117018059967332357) (lf 12416393365) (lf 12416393365)) (node (lf 2072765) (lf 1144040757645852750) (lf 2072765) (lf 2072765)) (node (lf 136904835915977) (lf 1022431477910601798) (lf 136904835915977) (lf 136904835915977)) (node (lf 3326247) (lf 103364831150112) (lf 3326247) (lf 3326247))) (node (node (lf 2214846481) (lf 8043699237328807100446) (lf 2214846481) (lf 2214846481)) (node (lf 15638012103) (lf 1022407284762116108) (lf 15638012103) (lf 15638012103)) (node (lf 8523735119) (lf 1153035863212032012) (lf 8523735119) (lf 8523735119)) (node (lf 3260777) (lf 122058139435064) (lf 3260777) (lf 3260777))))) (node (node (node (node (lf 1204359) (lf 3424633) (lf 140750642446404) (lf 1204359)) (node (lf 15369281699) (lf 8855419026968287068190) (lf 15369281699) (lf 15369281699)) (node (lf 100344827939109294114947140) (lf 1022399588314824718) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 141303419363505) (lf 5903651735997144842254) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 13624270987) (lf 1080959577141149742) (lf 13624270987) (lf 13624270987)) (node (lf 15906250893) (lf 9150666020136072118318) (lf 15906250893) (lf 15906250893)) (node (lf 12618104419557713788998) (lf 891797395259047962) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16712130775) (lf 1153029266679037972) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161207443) (lf 117656804573262) (lf 14161207443) (lf 14161207443)) (node (lf 101716973625493) (lf 8486484160886587736122) (lf 101716973625493) (lf 101716973625493)) (node (lf 107598678076771388835266596) (lf 124807187660848) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3514795) (lf 1044917583902081046) (lf 3514795) (lf 3514795))) (node (node (lf 8043618172539877081226) (lf 1144046255204073479) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 13624729795) (lf 8855464095949909688410) (lf 13624729795) (lf 13624729795)) (node (lf 909355) (lf 127558247841891) (lf 909355) (lf 909355)) (node (lf 3162439) (lf 846773497975144484) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1351813) (lf 3506559) (lf 122059750080592) (lf 1351813)) (node (lf 127005338427555) (lf 9298275992726942973982) (lf 127005338427555) (lf 127005338427555)) (node (lf 44535523106831) (lf 78071970070542) (lf 44535523106831) (lf 44535523106831)) (node (lf 974965) (lf 999890386271125518) (lf 974965) (lf 974965))) (node (node (lf 43432789811215) (lf 1035926879402246196) (lf 43432789811215) (lf 43432789811215)) (node (lf 3154436111) (lf 7896125296833490157620) (lf 3154436111) (lf 3154436111)) (node (lf 1549304248486395928) (lf 828750299010629664) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 136905641238713) (lf 5903651740395191353366) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1482901) (lf 1026938369496236037) (lf 1482901) (lf 1482901)) (node (lf 135252279607446) (lf 9372026955618059157562) (lf 135252279607446) (lf 135252279607446)) (node (lf 128108608413863) (lf 124806918504504) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211535) (lf 999890387076431898) (lf 3211535) (lf 3211535))) (node (node (lf 103364831641740) (lf 8043564129339985739806) (lf 103364831641740) (lf 103364831641740)) (node (lf 8412634141899923931268) (lf 9150666050922397696102) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2056395) (lf 7305577262904345001996) (lf 2056395) (lf 2056395)) (node (lf 3490135) (lf 999913477626265638) (lf 3490135) (lf 3490135)))) (node (node (node (lf 335877) (lf 837756396002066437) (lf 335877) (lf 335877)) (node (lf 11879653543) (lf 8855274920576303972398) (lf 11879653543) (lf 11879653543)) (node (lf 132505178579089) (lf 1130531059751780372) (lf 132505178579089) (lf 132505178579089)) (node (lf 2056419) (lf 8560226076996030562318) (lf 2056419) (lf 2056419))) (node (node (lf 2214731791) (lf 981886979388424197) (lf 2214731791) (lf 2214731791)) (node (lf 7583703081) (lf 9298185932829023305780) (lf 7583703081) (lf 7583703081)) (node (lf 14967070935) (lf 1044959918857977888) (lf 14967070935) (lf 14967070935)) (node (lf 2056379) (lf 999887088273063958) (lf 2056379) (lf 2056379))) (node (node (lf 3825410071) (lf 1080983766396960858) (lf 3825410071) (lf 3825410071)) (node (lf 32439015923739) (lf 9298185946023162839116) (lf 32439015923739) (lf 32439015923739)) (node (lf 66527500754985) (lf 15235252316) (lf 66527500754985) (lf 66527500754985)) (node (lf 3211553) (lf 8560036935707285307424) (lf 3211553) (lf 3211553))) (node (node (lf 122606352326807) (lf 9371756724247253647390) (lf 122606352326807) (lf 122606352326807)) (node (lf 1646665) (lf 16845865059) (lf 1646665) (lf 1646665)) (node (lf 15906676941) (lf 7674638245168773726220) (lf 15906676941) (lf 15906676941)) (node (lf 3375461) (lf 1153029268558086192) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1646737) (lf 1080950781048127518) (lf 1646737) (lf 1646737)) (node (lf 1400971) (lf 9150548926545760272430) (lf 1400971) (lf 1400971)) (node (lf 14430134419) (lf 124804636803094) (lf 14430134419) (lf 14430134419)) (node (lf 2040053) (lf 720657310145576980) (lf 2040053) (lf 2040053))) (node (node (lf 11879587985) (lf 963882476215304199) (lf 11879587985) (lf 11879587985)) (node (lf 1532083) (lf 9150503897146556252218) (lf 1532083) (lf 1532083)) (node (lf 17181687968) (lf 140752723410980) (lf 17181687968) (lf 17181687968)) (node (lf 1153061709118619870) (lf 8560117995003019984918) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 50031738740763) (lf 1135032459483644004) (lf 50031738740763) (lf 50031738740763)) (node (lf 385055) (lf 1135043453861691470) (lf 385055) (lf 385055)) (node (lf 132506789388457) (lf 1044943972181237830) (lf 132506789388457) (lf 132506789388457)) (node (lf 3424565) (lf 999907979665391648) (lf 3424565) (lf 3424565))) (node (node (lf 1319071) (lf 9150503881753393463326) (lf 1319071) (lf 1319071)) (node (lf 1663051) (lf 828739303894351884) (lf 1663051) (lf 1663051)) (node (lf 17114734831) (lf 140752387670028) (lf 17114734831) (lf 17114734831)) (node (lf 3391851) (lf 140750643232836) (lf 3391851) (lf 3391851)))))))
set_option maxRecDepth 524288 in
private def p29361 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21a8a6d13d0d8d45063e0875390461d4a89ec1792299204641588110c951cae395806e8e9307e489e87568d9f1f0c32fc8250e910bae32f914105d61534367516185ea0c428afc3eb097d457603780a92297453c39346cf8cea173c28186cf0cc2193c24483a70a2e1b963f18821105a1b9285dc10902890bae32b864f05d61b1a399d0bb0e650bae2da82eb0c7245042c3914b0b8245741ab808701ee0b5436d86df22a22d141c08a62a2a30df48a8515d8cc6195c8adc04f00a20d028acc67910272084409864aa2af118c043515590321f128a9c8230e7944fe3e2913d90321d82175d1412296195c32786c706ae161c32b864f0d8e44f4175913ea27b161c32b864f0d8e44f417780870702229289ec6db13660d5c89e515186f22aa23d9c7b3229f2094399514d81fe021a8a5c6570c9e16143614d8d8202021a32fcd6b0cbe195c32786c692ab255c4aa808698331d9c393465fa2821614137865f183236328a4c6610c9e1232395c72b0252200c3a650c5897e367603790c50f8d36362da86390cc217043278489091a0c740bb804103660aac113802f00420efc22f80869833198432790cd0cbe45043178d8d0b7e306421c8d9ca287450c394514787da05ac25f8455228b1f148a1c8190f6936768a1841b1b39450e36d86df15f20df45b051418cae193c361513f8b8216d48528087009a0b623b4c8190ed1197e32f85b50c9e15ec31a82950a5144f61778086a2770ba489bc60105a943c61a08339023605cc0ab449384a20852245c48b0ca6124a867c6dd09aa134c2db9136860f0e841cd8488860b0c1c18290fe95a31b6c35186030df91ff636c90ce8f7720843dd45a78b4e183487887fc8f5f1f743d7478b8f221e2a564cac1106a2b223f6c80d0fd90d965688aef06ca0df455c51398c1e0b6c16851378cb61c0286ec5ad0b52162a568d103157216b42d4837b13b613a42c547cf8e061bba38ec50521b90d9656485f706ca1f3c38e883915a144d634a85f30de944ce07a80d2a22316ec33284d6918f0f24299436586de0d940bd913315da0e0452682830da61b7c46588c7032206640ca8ad92222131c26584d908ce2b041b18655060a12241d98030a2670dc41c08a4d22630a0c83943658702293414186df06c94406135835aa0c70fec04350618812418282fc6df20be0d9c8318305060e44023adc8230eb544be862806ea0bf1b7c2e182870512417a3c3c7db0f0d44b62ec8632a25717b437a48019002169a894c5ff0df5449e30082d0a24b11d426851238d4a1bea890c3c9206920a638e8828a23f1124308511d85fe4392837c6df20dd446e2ed845b087143be36a84030ba643ba88cc2830b89445e1de8432a22b1b8438851138caa19a42464ae58bce2b9283dc27d06de2b9605d82ac8f9b20dc3e64ad195ca1bd41c1869713b6442456846ef86e21b7c377468586e21b7c342907aa2231014564510f88e612ba836c6df20d94436342848ca21711dc23c8030a2130bfc259c6ad02aa0d02256c4b30cb612b229bc5050a6d441e286851104891c8e39187fd0b4d1f562d38827106e1ff238fc71f0fa920d62e986e389b21b4c32086e30f1f209c39187cd106a1e3a320c4050bee1b4c31f86410dea4234262510590561f3a881c36f04fa41ca880c40f081a00c287fc40b080e00c2846d08d0f9d0e8e05183a3024600c287ed0df107543b6287851100612b9637a8695070243b457250fb8d2e1bd287cc82f0f4f20343d350f7905220ac40350f5a0ce2012879c473096143c641b8804a1df20e438e87cf106a1c8c41384d90dc6190426250ed84862932875c2ff21971b7c14190caa1d3142c34185dd0a51439e13e82ff0dbe432a872c6ad02aa0cea871c0bb0555431e8638834a1c31c8c41386e4896b19a425a50df90421faa3ffc7ff0b4d43761e48536a1b703ec17850d98b4e1f4c4068800a1af02ec15750d58fce1c8c41390d38b96434636886e48deb1b4c37a50cf8d0a1bb2866c1b30919432e0c68368a1931f34863c837104d4316401872aa1870c0c335811f067543061cd83d68a7b014429e82c7048942fe01f825d0412089a85ec749217720943af411988f6134a08bc119022e19aa85cc2f906c542de3568156a0bb1aac82e50b587ea1192859d0b31f1e0fbc7c250b387e20fb47c450b1807a05dc04350af8a1a15042e250ad8d1a0c92855c053073e0f52854d05b07b60fcc1fa8432a14f1b7c13e85c4a13b09e484e4f5f849609647af50a580a2098404350a3899e1712850c2790bce427e20485c4a13b1814169509b80a60fdc043509987a62c1284bc3fd0d8218ac2c84767904a1d9a3cfc8230f3d425622b8086a12707fc27484fea1230ff4043508f906e1e22846c71d1071422e0aa84aea1131a1484346f18db21bc2843c5e5210b1b641bb86f0a107142c29350818d5a19aa83fc6dd0812135a83ec13f03711e3e36985f7080a1bd432184c48e431c843c7507b8bca1bc283cc22520ef142c1de852ca0eb1b7c13e8366a0e71b7c17f83628ddf179434286eea0e31b7c0bd906f84fa41b61b782ff06cd1ffe41587fea0d719bc2e986e4a0d319cc1a486b6a0cf20dc41a5065827e0c92831c4d70cd20d9a830c47509ad417e26b8481090600c282ec50d0c0a090c2a5505b873e0f722c5c6a70e0116262c480850b15) (ReplayFast.packedGroup 6 0x483e78e81c91cc54836112920b8bc214b282fc19920bd482620491fca287179c05d843c88a7450c22940a7814e1092903c09d01b142e613e90b8850f0a1c144910aa40b04fc2455203843a0aa2900c409224943c62b890f0a3ff1a8c30186faa3fb179c05d8438a3f7068424651f98b2a1bd28fbd067098a167437a4ff58a9a0f042a24f019fea126c78051f588ea1222863d0c721a147ce3028544a3e30e6c1ea51ef8c061a8c2a5854504c6164a8f6c2030a0147ae239848881970a1406582d4a3d30efc2444f839f163e0c21f8e38a3cf1e441d751e5a20a13128f1c3a90f1a01ba8f0c6710a2d477e3f3881aa3bb3e447c1849b1dc50ee62ef83b921050c8e1a18322a3b7026c06851d9905220723f7c26f0b191efe33885510d691ebe20284690fd21fbc88287af0f7e132c22281cf0941475e8de84c6a3ab3e3c0e58f1ea3a7026c06c50f18bbe43c28e8c2250645473e1de8488a39b1a0419251cb877a11cc3448488a393177c88b51c78136034a8e2c40909a1470e2e986eaa27b177c89e51c18cde46fe2e984d9234e46f686486eaa37703dc06b51b78f5a1f4a8d5c5e30dd9469e234919d89b2465e20184c4a2e738e40e58e1ca2d309b42c65147880a131289ec68921e30ef484150d789be11ec26850bb89363cb2854c26d0b21422e3d5849f8f76127a463c0f501ad20de1cd83d8905700cc8b946e58da21b92412c04d236d208e285919c9043456c878481f81da451a40cc699118d205e02990a8902b14148d5480f8d5a422a406c6dd232d202e02390ba900714148b447f784d644f2249c03709251fd62f390d68a2f140c28b45338a0a14ca10bc037042d086601b8218842b00dc10a43ab80720eaa1d4c03907510eb601c83ac815b00cc05640a9806602a2055c033015502be01980ae828f011c0a34145808e05120a4c0470291050e0238142825700d409540c3808a030a063c045018d031602280c4845b0124116422f809208ba115c049045508ce0248232825f00d409743af80720eba118c049046104b601a812c825300d409443cd80960f321e5c04b079514d628285348fc320ac3f0472d906e1cb23f3c8370fcd005e40180168f33200c3cc476b90061daa39bc8030e6d1f7640187f68e87200c3a147b790061eda3d0c8030f411c5e40c87168f2f20643fa479190321e5a3b9c8190ee51d5e40c87568e9720643a547838f221e0a3dfc7dd0f7d200640688008ff7203440547e39042207a3bfc8210efd1e7641087e28f1b1e343ce47f98f1a1fea3e5c78d0f951ee63c687b88f471e343d147db8fb61fe23bdc7db0ef51dd63ed87748edb1f6c3b64715904a1c523cac8250f291c4e41187128edf208c3b7464b902e192a397c8150c951cb6407864a80df1cbc03747278e5a01ba392c72700dd1c66392806e802f1c6400b471b8e36005a38bc717002d1c5638a801686c31b5c1b046eb8da21baa374c6d10dd141ae368906a898f1b5426344cb8daa132a262c6d50989132636a84c88a33140c28c451d8a06147228dc5030a35147e281851ea34b014c8d35187809a46928b8c6db230d45be36d9170a2670134899507b8a1a45ba36cc5e720f50bae36c82eaa27709e489d51298db644a2891c6db224542de02790b68a7b097c29e50c180a643028dcc5f721f5046636e8118a1731b7c85c509784de425a122c05104890f6602983d887bb014c1ee43d780a60f5a1eac05307a90f6e02983daa0b7014c82d46ff8db61bfa37ec6db0df91bee36d86fa8e031b6c380458b8db6162a26ac6dd09a9134e36e84d286d31b7c1b444d18dba134226bc6dd09ad449636e9124841f144410743a58a1e0e9206ac04d01a9036602680d88a9714342a54157809e055a06bc04d01ad034602680d081a7013406945298a1614a2295c50b0a55152628685488a8f14342a345458a1a1512113c03f044d0efe02083be86c71b7c1b143678dbe0d9a296c50b0a591bb636c86eca35301348d451a38da2468a8cfc6d1233d418636e9060a32300fc8c845278baa149a888c6dd2221441e02891068e271c4c00b51b781a202748dac09f0b8946ce55282dd179546c61ec850f074219aa8d7c47d08fe00c28d6c5bd0b76029487651ab8be614d28d4c0f72349469e1cf83d6a34b027c06951a38daa1b5c59251a18cfa15ec361519f8daa1b4c5d6519d8a2216f411382aa971f1a5434b8b8ea117139c845519586ae46528cdc69f233319fc36346cd84fa0dbc0d182ac8d971b2c32686cca32f19fc23a866aa32b0d5404351938d42161c1aa86c4a32301d40108226a31f3ab4703843f1d49463633f86c28f131b443c4518ba0ce1f7a8c4c6750b9e43428c3c69b22e1461601d803f055d06163ad81848dcf1b4437350e1851a17123d6c80d0f591e268708788a3070bd41875181855645fe2e1843aa2fb09e4155517b8b7218e28bcc6a10d8d45de01e8041091545d61f6914a9a2f092468b514ba29601ba8b9c06f229602ba8b8c5ff0df945be2fe8546a2db1a7c361516b8d421b0a293c50b0a4d1fae3f588210f55149e33e857b0a4d0bae175803d00821984327848e8fcb20343f251698be614ca394c8190e5201ba8a1d14300dd30660378c1904291b9633a85cf0a060c9c10886e50a31459e3f1882110591cf639e882322cb1d740fc47c590321f1425f516382e6)) (q (ReplayFast.packedGroup 6 0x4aa639487250e6a197c954535f863e48e29aec09301a94d6e072808d26a94d6603e807b06b54d5e041808506b545060a2914109714d5605487338e6607e29a9c50b0a1a09bc2c7808306b548e6285851124714d460ae8144a69f012c0238c78a69b1964332850d0a1e0f5c258534b8a1614441348226a6931f6c393534787f20efa696cd49072634b29a2d0bf05a14aee32c865107fa1b0a91cc267044d488617486349b3b020c040858c8d0720bc41387fb211e48e4306437786ee1a0c37849a9832e064c01848c98d1648823a7c0a30242067a252c047094a38722a1cd9d097114ae2d485b105a912a63d087c6894b012c0248e5b1c82129429f85430a561b0c73280491c820cbc72684a515a212a2295c04b1cb6012472084a50a7e39bc3a78689065e42fc72688c91c7512963a780491c82012c72d804f188e311419a8333065e393429584a5233626a2295ce4d009239040258e5b0a5619fc4d4c689217e38ec4d48e6f1193232473249a984c626a2295c04b1cb620dc72680491c82311c8d883f72332399429590bf12f31784841452b9cde394c71d852b12f126a61fb858e91931a2433f89790d62394c4648487061a38223a7c0491c82012c72d8c47188a1a343a7833309491d3e3a7868d009239040258e5b188e311419a83330cd611dc1ea474f827e012c72d83f71cde399418480491c82002402b80591c1204ac3a78787065e4aec72649798d6214544bc48a18f321f1a254c0491c82012c72d853f048639bc35889a907022282252c4a5095219aa9a1ce4507263932952d0b7254914b6296826921054d062f382aea5ff19c497f533f81e6476a99ec4690995490697a881a8647173c2a88322a18f11cc920483f89961c7c41f91b88c7b431c37a463b8c7a16a431d533b8bb2116c31948198a0a206299cc17102ad4cde86484c8a66b1bac8ec86b2a6671f9c4135331905e1fec306532f88f612aa996c82921a1490e3509242a657158435952438dbe490a945c27b04fe4a2a83bc68920ed4ca626f81188ef3137c8e242e385c6453c3bc5327a3be14ca992c7e310114c8e1a49182a64315bc2fe8632a63f17fc891531d86920bd4408881d0d691bee27086faa637196c23b86c326330fec1df53178ae21b2298ac3c9237220f4989c7ad08814c4636d86a7261f0bdc335530d877a149a985c54d22794c2638187fca0f3179c83c4323907a20ec3f287e30a321ad41088322a60f0c842455305844a178415453038fc2201a980d27b10754bfe2b08516a5fb0bf40998324a5670ac4156821d25654bee23a9216a5f3153c28b52f78cb61b2297ad0670de943d687a86f4a5e70ef424852218bc24882978d0f50c194bbe2c392eda2ee021a975c1cf25091e8e15f822a842b0c3410a411d823e04743354015802a003421f80c507961d163d18744a5d3181416840d181a21c6221ec109025510de2d485b7086d10d621e85af08694b261f0839902524b241d452e78a6208b2972c21f25c7178429452e1800e02aa96fc7a30eed03463a9876f028608ac0e082b301a14b7601980e90e3114ee29d83d6a5b716c42e18438a5b3012c0238f0ea5af180c380477b8e4e1dec17152d587524b4e3c6873aa4a70204929473f8e7e453c05452d185e209ac13686caa59f0fdc1ed52cd8c9a196c24652cb8b5216dc21c52318bce48c2964c78d0ea14b1e0b3929aa58b1a9c37f52c383620aaa960c3e70e514afe04282f0a57b172c25ac67721a112ce3568155096a12ca343c6ab0c0a090c2a3465d8d0e1bc219fc05102de08dc0434337867e197419b52bb8d620d3a95cc5e708754ade090866aa56b042409452b384fe00c2958c08901514abe1068226a55b148411352ab8a46164a954c12b001a02a2950c06b00ce003c00992a0a54f0cc4196866aa54b0ccc33552a3842e1ce63b68738a54302a494fd25502514a761038216a537042c094529980ce01b415c808b045a02ac8a78770a52f129c1ea529590161d54949c65f02514a463b78764a51f1db43a7528581164a12946d14f0e7d4a2e17e8030a513022c06352878eae1d02942c0c50e7e453c0555283812603c406952818cce196419e527f84ca089a831c04120c549f623d84aea4f71f8c35a5279a2ce145a93bc111028549d604780c48eaf1d5c0a1527384f20b4a938c6ab0a9549be1f68d8888a70924229526d840e08ba935cd7d1a2214c46ca483787e620da934c7e31075499e1038214a4cb1b7c17f9080a4c70bfc928526181e6035a92fc12b24bb197c3aa525b8efe0c4292cc255225d495e17f9245248d495639b874ca4a701ec178525185060da291bc6a1246d493e1218340a49b03a422a87b30155492e2e986e8a493046c0ab51cd86a64732923c6a70df949162dc8368a4870bfc33552378d0248da920c68d0cd5473617b91cca47f1a9c30386fca47b1a44409523b8602091291cc59b06c148de1a986c6898f131c1b0523584f20ab2919c27905a948c613c85c4a45f1a6c361522d8c0e1c02915c225065148a609f90aca44f09941785225880a17ec22251d18d164742911c69b0dfd46f62e991bca443089429444c78b4a131a83cc68920f1487e33b86e6a43b1cb4413521b8b860ab290cc405018217ec22152178d1a04fc2465215891a122c34483bea42711cc24652118766122283ac36f20e9) (ReplayFast.packedGroup 6 0x151aa31ca410692277aa30c56128ad517e02983d300614c9e99386b4a8bb153c5e4545b8fce2012a2cc24325d1493e355924ea8af155c5d85455809e01340f9545385a244cc16c54518052034aa27c52d0b22420aa26c6910bd6155c29a91df0d69512e2fa83c90f5e14da8f2d0fb08d2479441c544984de0fdc2c954478bb618e2901c27b24055116121942306820ce4016944382e6055aa20c2430d561a1c19c854d06861ad2a1fc11302ad50f62b091aaa87702ec0ff81baa8730a0411e820ea86f173c33a8518a35717c48d55435a85e26a426984d5090650ce2078030a8630904107542f8902103426852b9881202ec95c542d843a083aa15c18d28530be483a509588ba4252a13c26f0b2544e630286870486153489c542584f2176c2e25423a0ba1a1ca10c3f707a91de623d8778a4ff179c9a0927f0559475e20184d923ad455e2309156a74f14149d352ef8b0a4bba450c3eb114144fe0b5913ea76705749d9529382ce4a4a9c3c24f270d4db603a936ca17b058c85e51b180a646c2a02c3f1280946ae2e591aa85af073c16b53bb82224eea118c24f04614f4e07193d2a0731a3c81c53ad81ca4eb29cdc08f27354bae06e92ea802b038c00a53158bee4c5219fc03d067d208e2d58822a7ff0fc49ff52a182ca4a829fdc3f927f536360278d8ca73b038c9ce538d82c24e329cbc0e3272d4dce07a9372a80f058c094528581ba4a12973c24f25cd085612982148f7f1a443df522f8e0e48ba9e4c26927914e8613494068a770fdc29d452587f2149232ec3750cb94ab613492ac8633099c18c52ab84d24aaa97fc3fb2741499e12492668bbb172497f43778bba0dda9b5c5ab26d520662fa8818a6431754990529787ea4a5a944c0dd251143c633e90f0902b1a5440a480b82b6202a401c6951005507e353916e8cf71c2c33d45d78e1a175a252c04509494d76078935ca5af1a8c96b520d8d1648329fbc3f523490bae2d682eaa1830fcc8604e4b8392392a17ec2fd27ed0c1687f830503220d9a991c673264548d61f8937e83fb0ba491a41fb83fa07ec043541d87fa18bc1368592a8370fb40778718a8331f743e353c987f64f22a0bc485090e19aaa0ac1e3238d12a625484b8a8271aa42a4541183d246eaa07c04702c21ca29bac24f0a2a4a72969c67d0a510eae07a80d526ea46d2032c06d00ca02bc96983aaa81b0a1416691b4a81703dca04c1e7238d501e2918226a80b096ca01c16d0e5150062ed8636a7ff05b435884bea7fb00e43c8872900160ea2950c30d025d34ce0e28d3280d701ac03392a0a7f7010407e842f010e008c1df509181ee0352051c26d2121028605180a10b894fe634493d8a7ef0bec0184525885a14941df53f58ba6100c26c841e9b1b05c46c648a191420ea29f9c349231247643df50a7a0ea429c0cac195032243b29f8c2c301ea20929f7c401083d4fb687b8610a3570b74307467b8cf646aa943c6530cb61b1a93ac3f507ad175e2eb87fc85af49d40889286859f0b5c2dc82cea7d714142f58722940b13a42728a04a7d319dc31e4e639cc6126c72b52f98b924be29f3c0f3238d4f9623d84eb09a140e6337863ca053398c81c843f20514f8e2fe85448eb71d6c3a34d178212345a95ac15b25694f8685b937d0cd54f7e2538156a7bb44bc25ec7c709794f6e8a793bca7b3175429452b782464ada9ebc41b27ab022c9ea50778bbe41da118c2bf04614f5606e80aa8e671ccc055539d811e4e729e9c1d327394f460f49282a79f077494153cd83c24a0a9e5d12f25ab1d8c0fc42318a6208c2158c41725aa4e52153c2a70b620ac2949c4bb25261f0a9e4c5230b1d228645084b8a78f0fd41ea53c581e6034a290c68d0a414f0e326833106494e560749394a78303a49dfc41b01554ef604680aaa77705740e1874902894ee61378086a76f11d426b4d1782b6345a9dac1d7249145c608e81569a2f04a43a387531a2d1c163829170a767042485e53b184d2426a9d6d14f0f2a4eb2447c47509a5222e447888b010d4ebe137835aa75b10741d4801101554b0602592c08037006c00f80868033006400e8086a757107405553a9873a0efa9d3c8110fd214da950c06d2542085c3b4876b0e6a1d34054800d02510c6618c8226a74b09bc2c753a382c64a6a04bc097013217129d0c523077d4e7e15f80c2a73b10fc062539b839e0ae40615275839e49d2395c0350e554e6601a816707da1caa9cbc08b272b105c0555393807603e404353918cde4342161c2c305921712964c10b25914e3e0f29248a71b126c0a2538b8102020c29f8590a7130fdc29f91a4a5570fec955513f83f244fc25c45218a4242fa9c3c04907ce14c49c2c7270eea08ba92cc03702c2011c1f89258a707057408881c30e92050a9c0c10b26ff059c09486cf09714df6251811f02ad4dee01480d4a6f309bc1338528891f11cc33f848ea6ef176421d5375813a0b0c06a50bd83f242f409451f187e647c2848c10321214dce1628245004e03529b8c03907d644ba699c08f0185347e68f83931a654dae2de936aa6df0d4c91c5281809e0144940536d809a01c416c82f0987b037c61e536b855e4d8415653698c163332842c5e50ca2421268bc109028533966728d1719f94d9e3a68128a6cb03949b1c08d01514d86285851124fd339612a824f19c9))) (q (q (ReplayFast.packedGroup 6 0x5636abe91bf1629562e584958b15f620d4a978b1eab171a241de85df0a5a122c47388e9027642548a155898e1e4682ac3c68f0de956163448528ab07422459b5581862a0844874557fa93e2c7aabec473101d54f6a9e91cf165155ee2a68561227a2ca2abcc69b0e0155de04580c2aaeb0e9c24555738bb2116c31b5571877a10d2182c5e704fa0dbc3fa80bb077a087c182843aaadf1a34194556d88d2451aab5c3eb07da4fd2983d077077a4c1a945c127092100068a080010a851e2e2ec878aa41b0dcc09f920d2ac648ac1da928aaad30424395550d8a1654328e8c6d523a1446636f9118a13f1b7484f53d3811e4f4a9cdc0e1273500561f180148a6f1a5429b527d89be49f20cdc5bd03352d7e2e58b5ea8630c04a18522f8cfe48ba376c7030dd90c66106831881a3012406843238cea0c8aab3c1ff2acb139c27f55638bc20dcc09f920d044a0abc91583b501620bf2ab0c07d0b25557e2b7913caabb176430080bb05d209e4155843527925002a58ca8115360f2453b46ed89c2557437694b10c9a16dc37d555d89c216a42d7955b8df6196c26855598bca1ff2a75c6a329d51f5e11c952a8f17116c31c45a38fa21f5c409878b0b460d828e2c4e12389555e041807b08c955562f5860ca63f1c2498f5553946a155c51d5551831e07b298fc4e5263d447e2e6911eaa9f0fc42a1554d85d25002aa5c39b077d55263448978a443176c3009220aa8f17b430650a18dba143430290a0aa8b0ef495c51cf8d12473a8bfd17f15c945060b09140a9a31834a688420aa871a24246413d8d1a122424683b70279550610493a094df17dc53754cd8ba65332a9fc5b7087554f62ee953b874e1222995c671265554e60bd81ecaa5f063ca97413d827a021aa9bc373149d54d613c860105d20b42a99c473242d16762ce84caaa63155c40c552f89c6223aa96c5af0b6e18d2a95c6a90c0a151a145c28b05321712a94c45b0c75549e2b986a90bfa0f442a242d5819e0b52a92c18b019e07c2a91c0b3081610e2a90c0c1244952c6a5886ecaa3f176c31a551d8b6e0b4aa8dc27b274154662e586eaaa2f09ac8585515809e01340f5525ba4b620b2a58c65309a13fd6200860d1fea1102275c4eb2961544e2ab8532aa231a3c895508da11a43eaa87c5ed21f5543628685891b45542e17a83128617146418586b4aa13170c16a5507817a0b62a82c54d0a69531e20294c6aa071aac9f1449f893e20eaa80c5b9055953fe2238442a9fb17e481c54fb8baa420aa7cc5db055550cea17943309a153de11e9452a9eb17dc37a54f38bb60ab229bc5f30a6d487617a921d096920062e48800a9e306e40df8095033d4dce12f9372a9330bfc0cc9074a7cb0c04a4c4119831e0462891d3e50b6e448aa53d00f202a1ac47f744ed84220c3a08cc4ed023150fe0b7943e8903444424084d6a0f71aac83d41f383e607bc04d80d4a233180488c54258c02509223ec4af095a11f41eb4ff99f2e3fe41c98fe6a3a3141420291d0a57f01fc95f512389d6448a240c4810906529c2e254ef86e60be413e90a70fea087418241438212056c0a1437186e244c2a76c2790fe904e617b813906a20c92a75c6030a8951a616e946889df1a9430384eea9d30b74a7444ef89de1c02a74c5f10c21539e35284aa904b03cc41254e588b64822a71c37b06f2272aa70c2792466514c9418209055511fe204843882a7054c23f8124a47b15bc343506d8a0a48f20cec7831065066e32c82ff20da06748ad819b21d9537e0b58732a9bb05cc88054db919218b434554d984b24f2aa6bca8d04862e8aa6ac16b26b549f634f927ca9a7050411483408d031a8434083530d913f3e7b08fcea5ef194c97b54d18a9a0e9c84154cf8d3a1512a66c4011001532e0e78e66a9931dcc11754c78bf62002a62c54d0d0d530e02880530a9553062e182aaa8db17aca3654bf810a0912a5ed487149952ee0cc9428a97305ec93147b38f661142a5bc36f20bd52d61048244a96717ac2ab86910a6952c6352932ea95f06649944733811a03943994143a4be050aa56c5570d221ad2922c2ff248a162aa55c5ef0c1d4d062829340a9531dd438d5439860250e2a53c285050200c2a52c44927dd528e0c784e309a93d861c78f60a9430dcc05d92db15c9527e0c784e309a5527623d866aa6f3137c99751d18bea1c8a345c3730d1648344648225245647449bc83fb054e02dc858549b89ce05540f75499860600c2a4bc6ab0a9152562f7948ea8931a4c35a465d8d0e512482e45e38bc61972a49c0830102164aa48c5c90ac21832a47c4490c194d0634c8812a19f063c867422181764d04110542d8a9a232217dc2fb2859523630186a30a8d1ebe1e487af1031522e05881baa6830dcc100813928e108862f385b925964d048c28221212950b613d942ca19f13848675489850208fc10754878c0e162a5afc5cd0b922d7aa3fd47f290b27c41bc89c8a90700b40cf5481a56e067aa3fc37b06fe298a915c68b245551f634886871791427e2ec909ea8f710042125479834e0aba208c21d055d0e761ce8410a8ef28ec16e89c8a8eb09841ad54739e0a07247274e4b9ee6392c77e5471817606fa85cc36b217151be20284caa23f17bc88f546d8aae183a5dacbcb176a15445e0546b8ac22f12a34c5f10c1d519e2b894658d3a) (ReplayFast.packedGroup 6 0x495c0a985890e021544ae74153a4ae0d4c9b7850b176e2bac33c89a1133a16ec33285bd0cce16ac288850f210a0aac5e780bb035602c40d984d716ca00c45d381532ba346fc5cb55cf8b7619942de85ab2b9e48e484282ab179e02ec0d58d9909ae2d9426c8ba6ab9f0d4c1ba95cd8e22543292bc50b176e14345e1925724f70d4c38085510b12359a92bc5bd0b5648e415446c58d8a1c042a88da2a4a316cc2de823705a53e8e1868fa2a23b142c88e46ff95de2b842a88ae8891f16c42dc86348513139437f4079891e01e4144511d88e61a249325109a4f620b229bd13521fa14da247c07903360986239925680f301e401e804122124474130942b091e0d6a144d109223a098435682ff22b60554a15818d26ae4d64928836903f60a2406a81eaab97496c37555c98e161ff2840d3e52101571e34d87070df557162e9866f0aae4cc48e1503f8b0a161c043502fa07e399c21f902ea60319bc9805047a08e40d421f8e6cab87014c02784acab0f100498a55078bee561a15ec2bd0ffd53fe30186a32985523e2e5866f291e4e420cec19d062551be05e94fea76300fc9d8412b8256004c10c4929925a24a401852578cfe49925e6c5b722492f2e350880c977f126c7954bb38452541a5d2c173271d2de682e830728452cee23493408e031c045bc8b3a8e0351bc3804b93874e049c2454b7997962de4380c70117992de6873837d16752a7e26c91c2947328e42db84e10b1528e627091248e031a9c3798ba52b862de43e98b930fda1c0459d8bb304521c745df824325ae2a7c274837f14711c06379870109d22f2e1bd8a389767571427495c30de61a9c5d2871f10621b6c17f8339068220840b9925706d2055c38185bd023a2f2c8c48bb2ab8b570c37986a70e022cec17f924521ce2082ae1c4e5290e55f4ae18a3897671a245d954b9880a55b48db8444a8df51bc1c08a9ea8df0e0c8758a38974b2f34a5c8b3b28de1c0427484e1147205fc5d247018e022f32a37d4b916762f34a3787018e02181c1bc8a9ea9732f34a5c906f2b86063451c55c386fe2a7aa5cd22d297251be27284e117262e945bc846928dd1c7634c871c8483180c12092709003140c40055c181ea0bc28e8c479221643fc059843a86bf11a436b934106be47423eac5030b9e1f548c447898f120d82adfc51f2b7b1e744169188ab771434285858eab73152c2a3839f284156de20393329def3c1c0e48e509c8f391c0e48ef68b3b419c3e684690b3a43ea38ec5f50e3956d634a863cab671a5c31e40a78ba6100c26c80a6a93b1b74a4e55b18a6e1fac22255af8422049c18954818a9652042a3468b8bc21a2a894c709225144b62ff912cab5b154440c55ab88d205fc26550e38bce438aad4c4e924594cae2f7932a83fb176c0fe55a78bb2116c219c409086556961708724ab3f07649f3548f8bda1a3c417882d0ff61f8c307838d0d694cae2b0948ea3ef1f348fb45f98bee17e452a52698d1e5444934932aab37073473354d3a9a61282a63c273298d4cd63849334ab33116c280516f8e1245ba92fc10902b6497a3c2c76b0f09562e2a78a32ab07153c40c47af8d321ebaabdc17b0995555695f953d82061192a77c54f2aa908862f38220a9030fdc13485928c47188c2e24221844253baa1ec04b009214da0c2c1850e8d4cd62ff86faa667176488c53018d22172c2ab9334a38b172ca5993330dd54326202943ca0971a3c9809510977317bc2f88a78967318243884b35a192132a599c5570a9e2ee2594c1cd1cd12c7e16e911e962b1a7c3644b0987664ae257dc0a129012ad60d7848c94bb495495a49eb804a055a474c09b033d239e09d848a88e313cc9044329ab06567c59489eb06522cd43839598865356945998329163e2c2423a86e12b3e1abc38884e1238a2bec2248471242e2ad2238c5cb257a20bc3fd94e908e113ae23a84e109a2223c27590c127ee122c0d084fc88e3521c52e4329ab3e562c59c8707166a19bcad4882f105a209c3d3877f0f9a0ca457d959b238213642018b15098a54cc324847120962ad4ab5834926fe0c42194d59f2b162ce43838b352b4e2074ad488070cde56945998329156a0d24abd91ab0d6a2974349948709ca2c52194d59f0e0e2cd426095a516662ca447388e90d1a54f4334847906e61a3409f8329064a53c413382010406021c1db848aab532cd4ad28b330b964e42ad3d5a51666172c88b55a5ab3e1c24ac58b38ab4710fc78d55a1888e1402acfcb2913d60e0c59c923f06fe2972acec49b1cc9566e59489eb234e2c54272959987062ce2acbc501085e122aacac689077a10d42969094ab27116cab8c0bb2ae156462e984d90dd1563e22d8434ab1b0dcc83e53b987fa4ee2ac5cb29070627aa984c5e5261155fe1a486730d6950f62fb91e4966f1a843644b29a1122cdcac58b3909d2563c384870716662cd42e58b2914ba181c380864d0cb650f457d93912a7b20bc3f2953ca87b562c59c958f09d22ca452e86070e02196cabf958f2b162ce43838b350cde5632594d58b16721c1c59a866f09d255f458a858b0b6e2ca457d91bf224a2c7a594d58b167213a43848b330e0e2cd42e5858b0b6e43745948807222f20a49c84b298b9653a4a1e8447222e2ca2ac7d58b21262ce2ac5cb092afa2c5434b958b165219d42e785f70c79)) (q (ReplayFast.packedGroup 6 0x199428585ab0ca200ec31b93fb091100ee01d80fb0f0e465226bc32502a600fc607813306aa05dc01d86650a16194424493fb06ce03ec14d903f2136013449c8d571aa610fc61b41338a16143426b826f26a6163c03b813289af199432884d7091104ce01d80b1026643b226bc17709ae04fc1ad44d78b66142c287808504d655cc1df43678b6616ac31b86c10c7100fe192850d007e0d9c26b831f0aaa4f244d74555864a00fc1b384d706361e146b344d7807e0d9c2de85ab06e60aba1b3c32502a619642de86670b5648e415584d7220205cc1a0403f82a60c9401f936f0de216f42d582ab05d21554192815306ce22a41bc88f68aab0c942d585bd26de054c15587870e1e45dc2aa46f185de31621b3c35725dd00fe1b783250cce16f41b3878502a616ec2d58199055e461401f81951b32446c4d9896d09b2247201fc50b0a1a00fc9b7819500ee4e92192c3251306267432886f10cca123269cc69127e531662de85ab05551bc637885bd0b563162696c26304892cee59d882c9a3f02c4157499384be441a4c1c1530a1a14444c989831a3d349e0d292629a3f19643338338932716ac19285bd0552347c192c78502a60c949b0934b1a4d0c960a986590cce0c9413282e91325349e6968cdf0b6616ac31a84f90c6d341668285311a71347e2de85ab258533fe21783be935f199432884909307097c17482448f0b1e144c1899d82a6196433382e905da264e88383389307054c2a685ab0b66260a3c2c54d0b56054c2d98785130718dc332850b0a1e1944ab9846123d11e163c287c9027e303a3e4c6650ca244040bb848c8f0b1e1c8bb87848f0f1964333915a8f0b054c2a6870f0aab16cc2d586332576040c8ca4553835a06848d644d78b7a16ac15582e905da441a109d45d1779054e285850d0426054c3f783fb02ff1994328848882a7084c0bf835302a6196428686510aa61b0c38584d70a9e2ba45e492bd105a1dfc1a9850d0a9e2ba433c8993132a0d0c2d985bb0cca199c2d58651091a049c18882f5214e0ca226bc6510cb2154c361870b0b920d4c332850d09ae2ba45e48679257a155441744d78aa6194432c86c30b920d4c2f584d70f0a183a26bc70b0cca194440487870f3a2bc433c84d68f0f20243ce86650ca219d426b455386a60d0c2d595c90aa51e162d5936f0cca16f432882db0552433415545538a162b845de92bd105a1dfc33b850b130a260c2d985bb0cca199c2d58651214e1234598812722c105fe0a9817f133914d6131910684274214109434f80fe01f42c642138a1a142c2a98cff2502054c32c86650b7a199c2d585110a1e194429a8213069e26bc16e878515510d3e0a9855319fe14d4109850d0a16154c67f928102a6196433285bd0cce16ac288850f0ca20b741a78983152a1e16246848907f61634134826324a20aac19e8093022600c21a7c5cb0a9a1994328834e8a6b1434285854d0cca19445d88bc90b920d3e33a8489074e56f428b42139a36143428585891a4e05b4357854d0cca19442f58213177a1724307880909121e7486f83a70a2e146c31f867904a614d41a7878524cd084e2f58d1b1a4e15342e5860f1012201c86f882921a618fc29983e502da143428585890d5e199432892bd097e1f243c3834f048e084c2c64cff8a1a142c2a986650ca2084c8b4499daa1a14344ce4cfd835204d40d991ac933b26742b08c638a9e2f1a4cec50b0a1a515c5dd45538cb219443648553210a1c444ce8c5d250200f408990ed0b7a16ac63180b1035e0aba631d0850e2235341c78ce298bb1964333833a98b306cc155499d8cce1944193850b0a1a368c67f8d4d18c60c3437f45538cb2199c2858553217e0ce22a9c3730aa50c96333865106e60c942de85ab055a06b4378cd1f19891b1666f93691975154e6b486510cb21b242d586510de21c420bfd0850e21054e4ce8153167e26842d985bb0cce16ac85341538a16143432c815302fe154c8cc858882ff142c5db817f0cf2054c32c86650ca242145e787110b9e4344364882f0a9a15563f284d7aa76145a0bfc1530cb21944575817f09ae154c36483750e21154e2858bb70a1a2f0c32c86510d89135e57581530ca2199c0bf84d7027e0c9a26bc50b0a9a2edc3338651064242143728bce82ff19440a9866720c9054e2858bb70a1a2f0c0a9817f24f62baa0bfd085179e0c240a9936b247226844ce85bd0a22143c3fa80b116ca00c46af84d9174e064c888415382a6495c1a9936f06ae42142858bb70a1a2f0c0bf85530aaa2bac14d826b179e135c0d78c0f8cca194424644d78a162edc2e782f50cf20d0c4cd89a1133e26742dd85110a1e135c0bd81a913522e9c62e8c0f0dd6316466a80e5104e058c847872906c21cd413b80a898bb26844ce8c5c89af142c5db85cf0cf226844ce85bb0cca06dc26b8127174e572c62ec4d916ca42548fe417f95d60a6c13589a1133a199432895cd010e0f7c0bf821387f612220bfc50b176e19e417a8343210a2f3c2e7899b133e16ec33285ab182e33f4109817f19be573c62e95cb062206a43c084d70fca2e9c28b84d9074e10ec5b2417f8b7619940d284d7195e2e9c0bf81ff1479573e0b180e50e5244bc39a874d01520034a0355cd85ce0de455152578a162edc2868bc30e02154484295cc82a7142c5db850d1786) (ReplayFast.packedGroup 6 0x5fc02681370d5e3006332921726ad1f1e0fa850082a705fc4c187c902a61f1a4c1c08500ea04da3e4c6650a16144490b82268f8f303c01e8367184e15540bf87c7188631046198c2b04b61ac401b89830f9230dc0d48c229307012c0218c3b07e604da3e4d12f27ba1d8c24a81f9038250fc4c147c7981e00f41b38c270aaa01143e48c01187a329c6578c9104b600dc89787c727fd30f62aa803d184e0d9c60787c9180201140d481a71ace2fcc12d912f0f8e4ffc6ad4c01808a34ec6a08d49193233ac12a81a7006e1c94600914f27ad309e0b581691a7d2fce01b803317ed1f26022803d02fe14340e284bb03f20acc3ae876322a64304362912f006e33d49ce8cf28d8b091c8838ce48977071439e8d3286cf03b461e4153981e0134287851102fe010409a8031012604dc0428665242e19640bf80410cce0ce46af8822826f0104332850b0b56143c32883bf091a548c09a90ec807b00f460781af035a199490b936a8263024c04d81bc81a304448a0403d82fe12ec01e8c27181e142c287815307f60efc02680410b7616ac2888cd306ce333421c83ed01e2024c0188107022604c409b8c6920c64d2c0b0824704c609b46598cb7197600dc10380ef01a10d9e287850b02a6334c1fd83bf0826143467f862b2182425c29a8bf30b1a332c6608cbb048e012c1f2816d06cd054e026815307f203dc3628c0f2a2e315466f46c599fe31620a9ccdf18f232cc12a8037009a01042de85ab199a0fbc6078cd302a632ec36280ef0f92503c634811321da024c15547c981de013402087b519aa04d422a90ed0836024c5f94153981e333402680410a22143c3e480e917e6024c018811318ba303c0268ccd0f9203a45f980931abe03d408a85bd0cce143413590b107e6054c06984fd09d200ec1b48c8d86fa0ca23e4cc791966357c65b820701ea303c669811519be33341f78255006e013402085110a1e1f245f980930062041c0898c6902c203423e4ccb70092334c66f8ccd07de32cc12a80370f9244bc3e38c8d27fe3302646ccdf196632dc01b87c9040e09ac85883f3270e332a3e4ccb7040e334c66f816d198209ac85883f3199632340468cd5083602ac09f87c90e0e1cd401d877307024b9a62ccc5918f3303c6628cc119be31e432c8651022a334c36486b119c60a5c14a81ba99c716cc2d586c50c6e1c02662d35f181d31e602680410cca142c28783f901ee0efc62a8267027a48e262accc10a16143c1fc83bf082633fc5f986650ca2334c2468115191a0234056873522aa4ffa25dc03d0976338a622c7370f8d2cee13790b08f634f2415544bb988a07fc94187b1181d00f60bf803d097605fc05e90f7181e05fc67f87b1835e362225dc50d2182332c21f8ccd0a16143c1fc83bf082633fc5f993d50e6a1994328848d22aa33fc5f980dd00660fe4020850b0a2204fc66983e50f6231a424d940f02c2091c25d82270d5e32ccadd825519bd1ec609f80bd009e2cea01ec17f0a1a00f43d890c119952cee67e936a8f6305fc285850f0f620fe467f83bf0826419460480bd0cca194459d8c79009e42142464b3ba7aa1cd43a592eb256a32840d08c549327062459d47b182fe02f487b40c78e6e02a201ec0bd02fe1ec40638cc521ee1994328848d02ea4614888850b0a1e0fe41df841327aa1cc48a99289056633fc1e080bd0082476c01e81a1026a04fc8d680750cb219441ad84f90d8500f62868d1b1a92264c6828135124e00f28edc4d72222142c28783f9077e104c9ea873122a64a24159914f0e6a03740198045008214448ed8d8d220e04fc1138ce50e4a08c40af8c7ea3b7011405e8075048e1c94118815f18fe044c01e5185a222142c28783f9077e104c9ea873122a60aec944516982b655a2888ccff09ea304a662c50b0a1e0fec1df8cc50cb2142c286865109f2116c2c487ef0d8d3316285850f07f60efc2dd91fc8a6b142c2868cc484630f94a0140c78a1614342878ccd07f233fc1df8bf3082600cc04580dd01561cd43989153018e0acc1188535196e0ae465d8cc58c5e45a2118ccdf19a60f9c3b980450cca1944a02848d19824d7c6598255281e31a41978231196d1ec63d88cd502fe02f422390f68f6302f422383e302fe1ec466290f7a1ee06b460750f78b76142c2d5850f08720efc03b8c0f210b04d401e4cc5991a331484250cd8c121632842c0e317e6022c20d87b3015533160d58cc48f6302f43d886650a1e142c2098651077e123403b804119fa04d401e8cc48f630f8c07184510f62454c9e950658a1a430267fc50b0a1e0fe467f503f82e24ed26d1c49b27753666027805309613656a3a83409b1304fc9b54115809a04526b4d14f26c5357e12f82c5220d355e32f92b49aa7039c9b14d4d883602ba68fc08b0151078e0f191da9a1b012412787249677062c87645538b7a16ac68f403d807a154a4d7c03d19f926762a8854f0e01260e0e181c5183d1e1e026805105b11e1630790f721a5045601e85110a1e026c08a80308de3172c2e78bb68d9f19dc59d4325864a35da0a9c153199515562aa83f107de361a2aad26f1b29135e1f383e51b290d9e073882a864b36242988d0c82a732dc2988cde82671074415403f8d9e12fa01dd085007e0c943c28153181e04cc26b803b08c20d9c14d8d6680770d540bb81530b66)))) (q (q (q (ReplayFast.packedGroup 6 0x10fc78b4c1f839a072c70c4c1780a601347c38e35087e3dfa2c7c45b0e1217fc3c5912d04da163c609c435182614022c7c3fb077a163a609c1ad0915021e8bb80b9010e2cec1009596864f1a341934c0f82d607e2606c17326fa4a9a604cc091be60f946f54c0987c60fb46f6474385ee1d0a3d0d17727711d0e35690c68977037c25d40c58e861e840628011079530061cc83e107592ff601980dd0e312fde239869f09552fce03f807d0b212fbe34985ef0792155c3f5c5330fd611025f5c47523f6223a5f3c33724760cea554d2db259610d41558523280126be33f848c933f17bc3fd87ad08923fd24c9c4010bde11024c4d0891551260e34f918c92570e441c68f74816b179c13f80b50555243e0eb93e6828b05840a24859854e0ab41058226909f1c3ca9448379eda38b421f8f6a904717542bd92d2903f45dc02791628faf15cc31947c98072105c1f491e28f6716a42dc82ae8ec720bc374473f9cde0afc7e646c582da150a332c4472a8d19662f6860e8ca3011c8b445bb8cfe1c3c36145b38bda172c31e45ab8a0645622a9c4e1290d15062e991d68a6b073c76f44ef8cfa482a1e8c5e705550e7e04580dd0e7e55da171c6ad0d1a0bdca4e42cd80a2013c334865b06810b2e028804d0b8616dc16c409da7aa10fc3d9405981ee42d2005c0591b9e002c0248eeb25b2179c2ed85e1046e3ca416683f505963c5c04e890e859b002c2f085db0bce011470c92d92a963c241668f1701ee1192166d2d900923bac00585db0bc208dc79485e700b2373c04e8417121d016602c804526ba386211bc26307ee14fc2c640599e0a002c02c82a51b9d01660248eeb046e090ca4380451c320b1477982b325b2001c02a805900860e441c68edf1dfa03cc0bc82cd010e426c1fa82cb1e523c5c055809d05c50b36024804b10b214dc42742cb87ea0fcc78b84171e11015e1f9954a8017011470c800b01e63b7c07a83911de5002e0228e1900923bac96c8c850016015a04ec5530c163bca02bc0d50052009c04e809f215e52fc1eb400b808a38640248eeb25b2321464182cb058a0b34a068ef30b8a034c9c48f290016015c31b868727ed015e96c839f07fe24ac02b83d12846416a1e8c0450092012c1e884ef1312267c2fa95b080af4e2434391a48017011470c80491dd64b640058057190a320c304860b1e2e0fd423284131e3a14d416582cd0b8a42ac213849511423c2229ac53501aa1504205809d0b89155616282f08aa718240248eeb008a3864162825f2b8114d607b83f526f60f5a1d5c2c526e615041d54511a1821f5c8f8450b87060dec53244d78f8212e2229d25527790d9e0e493b282ff0f8c897415387ce44ba09bc00d0e55045607a94088197003c115404184de418a01ec3ed08a2451425c403b807a05fc02086650a161434287865100760fec1df848d242e04ec209934b019633fc0d380b9130604dcadd858d2136013c026804300a21abc304876306ce04546c38cf91afa310468883e3006e10fc2294115903e328c6bb8da318f5032e01d8665242e4d2c0bf83fb0b56142c28783bf0b7610e429a85bd055500ee01e817f0082196433286670ca200ec1fc8cff091a04ec065804f0aa6045406d80eb01ca021c5f38bfd1abe09ac19c411582fe010401d8cff0cca19441fc848d026a032c2878511009e00c4044850b077e104c01e850d022a01a40b58c27181a4d7c19790c1015633e4688926b0e6a081ca64411582fe010401d8cff0cca19441fc848d027604d406585530a1e144402780310112142c1df8413242e054c08a8993188631045f3943f07e202ac24a833f988a12e20a9c50f0a2205fc020804f0062022428583f9077e104c3328651091a33fc01e86590b6616f4333850d235a03dc860808709ae091c0a9943f0956504419f833904d60b420a9c50b038207a40a990bf17e615540258ca10e6630220a9c6590cce0ce49af8bf302a61556392914f0156304a2a9c17f00761994328848d0196013c90b8cff017a26bc9b540cb82fe00ec1fc86650ca2123409a813b242e142c28783bf19fe01042de85110aa602f4065919119fa49fa065c03d01be14340bf83f9269a20dc26b8763269e33fc5f980cb182e30345f58c0917ee126c12a8542819705fc67f8bf3007a037c285850f07f20efc20980410b6614449ea87350e52091c67286c500a200c404381030195154e0bf803b0cca194424681350276485c67f855303524daa2a9c03d02fe33fc1fc86650ca21234286934d106e135c3e480410a1615542a991912359155601e80e5006614340bf83f9269a20dc9a7850b0a1e0efc2098cff0082144402680f70062021c04482470aa91f265f38c0d17d6302408a849b17de1f1e0e180d08aab1d8c2aa44d789ae35f41f88d808ec705ac0ae8c7e8aab44bc3928763229e07e40558beb03862fba2a9cbf3269e310c6208c2b17ce307c61d83f102d6095407283258936150a01dc17f13061f2401d80410b76142c28791fd077e303c03b813519fa154c876415380960124685403b807a054c0bf87c7009a04dc192803b0e0e3002192c32502fe013402085b30b76199c2d5850d214e3232192d135107a1fb4a1e8c2302fe419402689830f92155401e80410cca303c90b813521da024c5f988231abe3394192926b01da05ac8624c2382a6) (ReplayFast.packedGroup 6 0x527c484819d08fa13843be85eb0b96214c4258841109d214e458894f0cee56d2427c47d09c211d44d78909293e19fc425888906fa214a425c3831bda1a8449b89810d860f244ac477da5f6067423a89af02761df4421884f11811df60ce847d09c211d44d7813b0cee212c44d83790efa419c89a88571336229c2c792ef244111f633f847c909711d4a4f884b10ae0e0c420484b9212067423a89af293e00cc429838311e6253c425893690a700cc42f886b10ce212e68883c9036637c20cec475293e1c1c387819d133621f442883891a9223aa0cec67f23ea4bec01d8037006a37b45e582f3109619dc0ce92bc90970c0445c8843076a26a46af840f276d13ae33f803b09d6485c4d7813b10961c1c4b4837d2486237a425c8b50cee19fc01b80351096257495e882d0efe0c541a191789097212c427c58f25de1e9635085ba8b1f118c8f644eb909619fc426865b09d622d42c7813b0f4a257438791931a6616ec280820325dd1e9633b8037006a17ac2e592bd105e20b43fd877f062a0d0c97b854d071a183a2c7c677109a11cc49d86990916163c1de89030ba6434433b8037006a20b4413877f20ce0c541a192f7250e15ec383895d225625a2275c4eb0b1f37b44a944eb827e122c33483530d02148c193447d97d613fa212d0f90dd5108609e884d0842269c212896109c250bc2758947125e0f7423e44eb89d6269a23ec033006e0f248008fa7054237ba212c13d0842269c21289130bce02ec429813d0b1e11f46f6897688fb1a241de8d7d0106513a212c853006600e42e984d9080610943d287a70f3a20bc6d189771aee231433b86ea884311f44b08421125d1d8e2e984d90ec622f2210cded12ee214c41a8913060a108223ec8531a9210861be88ee827b42244d18933109a04f4427894b08fa1a84466867d0d861c1c38789ad132e46e441e87a7084244f448b48cd8d4225f42a788cc909f11f434f884f119b16ec4cb484f88fa2134499854f12fa19f48b68707135a1a54a7a883d0f4e10848e58916884300cc01c8359880217342248420827b11f4499884d006e00e409e899706b225f42e4851b0fbe419c4b289ad0d2a53d21acc84d126611f433e916b0e0e26b434a898f129653d441e87ed10060f044c3888309ce0554256413d8e1e04f44be86a1234104f6387813d0fbe1f9c40c894b22da261c329880f110504f638786cb10aa00dc01c851b0a3a17443368679122e1b0c466884f0cb60d64177813c88fb2134499854d08fa261c441447d994625f42a68933109a359c3ef87e71032252c34f84e702aa11f41fb84ac9acf153442a80370072146c2e485d1132e245c38785870b0a116c0fd850099471534499884d0b021a844b289ad130e220c23e894b131f206487e91b888fb139c0aa847c930f25941c189ac92cb1c1c8498883244613944a584e10f5e25924b7c4e1179a571a4acc0370072405c2918fa8924b44f443149098d3e4de245ec0330072100c26c8424913700dc01a950a909b2134844898e909b22f44848ded12de226c194884d060922f6426898711360ca46f6896f194622f433b89250ba6434441787a71b9e13644ac4ca384fa00cc01b836b05f2232411293051bb23e941368ca321b5226e4c383791135261e01b80351bd60ca46b388bd0cee0bd40ce89869acf37b44b782791acd37b62e7918922ce368a6b3c84d1acd25666a489589bd70dbc89849878cee43448c490d30ba625bc4c395931211373e019803928f51d8e3d387629b4700dc01c851f8cea147a352c2bb0d493636073824b1b13452c6a94d878d320f242fa840508d2422c2204195a2ee06520fdd17703f536068bb90809afb45dcaca4221a2ee0882182d177060935de8bb920c827b45dc09e4d67a2ee558a6afd17727c9356e8bb9432890345dc2404d49a2ee52da0cdd177033535068bb945e9a7f45dc84a4d3ba2ee50d2699d17722ad346e8bb8d8c85fb45dc17e4d11a2ee417a4d4d1771351028e8bb80a29a1745dc9594287a2ee0a1a682d177235d0e8e8bb83a299ff45dc8ca4cfda2ee45323fbd1770fed33e68bb90fe99eb45dc8854cf3a2ee4292675d177213500c68bb8030864b058419247e190321ebc3f489550fc250da672c967129a24d43d7899099c7181c301824499bf45cc0ea81cd1dc533560b0849b087e00f20bfc04b02fd0eae6af83aa8463012c11847d58da21f52669c5c92655333636a94c6932711244c94ccb8cee460a662c5b72b711ebe2fa87ae998319bc8e2443d82b610f2352c0df1a650a2635282888a1f143cadb4bb98bda2ee265dc0dd2aed04e63468138996f1a3497e4cb38d1a4c42005c047001507660ec933e995f1a3495643238d1a0c8a653c02729c1328e2ea94da99431aaca2246e58d1a1b9264cc6d129993246347947c990b0e347b04c8380a24db263fc65326351f262e694a48023105c9fe87350156001c00887c882ff03b40bf4c7b9ef60e3c7f74c798c0e48ca634c5e10d120ef483b8211043e0c4c9458c5da2ee0ef48e847bd88d2128491287ad0f7916f62de8368823f0d0419c811f288531667938e6903923e5a62acf27039e39a2622d51123161772621c473135d31062db91fc987b014c027869f21e530ee0e681d51db130de3268653096130ce90488fa9857126c8114c2782d605a435b4c239e1e)) (q (ReplayFast.packedGroup 6 0x68c16d813f1172371c62f8eb51d5e106c057873522aa1b3473c813f242e122c759847302c20fb425c849b23e23a9a366c03b0e8640fa1bacdd11a9a3c921a8c2672add05fe1708650820b4bec292881505b604fc18486092a6613f490b848b08f205fc305825906ea2e9436681bf06da238c0828a5d06a247c44ae8035072242cc49f899692bb25744d14a5d84b20b6c18483df07e6268c01a83911db2011c4cb49a3917237047558e7514ba3a821bad21708f219a4330813f091600ec28084fd2a6606e41ba831b134605cc5f549a393460e4476c90b31f0a3cd49c0849b23e23df24d1ce7b1cfa3aac74189811cea03ac92c81c325a91b360d58ba523e23a4c366825901d6401c4d18f028d9b3b647be90b31f0a042424d937e82ff485c23c813f0a4a13f4a9992fb102a05fc0df81b706da0c6c5d288e307221b32471c1e711d105fe2928ca3242e11e423b813f091613f4a9988150612359c18d907d012a35dc8f88ba511c63a6c01a843d02c61d3416f900902fe400a6bbc05105f9359e90b8669027e0dccab74ca381d603bc7c44beb8d1a4f8427483530e211b368598f5704a21b3221ec12f087a059c78f4b9d808a384a1a8c35119e514961b98524971b04240a34a71a3e20f541d0849094bb00cc19249a7a45a0352192c0470649268e1f886509337072479442fd85fa00c4104956e932f261c097874d225e1f7c0708da8930f059c0ad8eda930305740b58e7692bb0fc41f38ea291c73d7c7c78f8107ca25723f3c2fb016233d2366ce3701c22572292c13f102a238c4be81bd020205e416d87e725f6485c245866908ee11e41fc956f04ce149400c86cd033d25f609f9217091611dc1fc842f11920efa471c13f037e485c245866908ee0fe42178153a4560efa063c04b02a5001e0b383f1025e238c3a68007018d25de30582db1bee354c45349738392160a4b0c0e712c125966e88d531d99205617b881492c34d8c08587350e9604b24aece810ca23b82405c80b24ba4ad24acc03923c5254e20a92c8929f02344a5c3e907320ac24a3c2b9073d24fe02580491eb524ee7da824b1fa9133e2e284cf15f524de35484b09267074c0e381d11c1914d6497853503863862497cf390a6a38d2492ca5d01511c1615f8704923705943954917922e246c6fe84151bd1246e20b841b203d245e80d8df7083a410a489ce45087e3f82486cdb3087e37c2484c25304ae3e82483c3e90021240e1368cea909b09cc42648f9876600c2286c68d0a1a1aac98748f389fe13ec3d0c17902021e823eac4050bde1f52477c5c30b721384aad48eb8caa19a4244412b82ca0c3409548e3806a4aa246fc0f303c251441ea453d820618bc1fe84648517082429e805107f6148c1458cf92751047608e9338919b126c0849292918b1b4490e4535838a14d2460ce211e5e072476048bd81ea4bb245cc8b91b82039c74548b981d203bc6dd48b5809e014419b48b180a2098c97648ab8be217bc2f58a70914f3d047a4860b1ea922861e494b88f0f16c42d4878691373b2c0e48e2690fb4b3419c48678d1e55fa42fc70f246d214e206840f00612146abf9069246a0c42427d3130fa50c9e17b8353064d21362f8872290931814141824324c6514c04d82d8908f09a41378326908b0fac1d6484385ea16aa420c56f29f520561b99228900702c40de47e783fe06fa3f0c26b04ce0a9a3efc03301ce44ba3b1c16b11411cf607493bc8e0b074c1cf419580a2082469d4079a1ce41bc34b8695142621ec3478079032a0982363c1df287d160e06e873d197501e65198079171914b61a489cc8a4f100c54f84d9266d147e58d8379150110868448a1886d71ab4887423b84ba52d2112c23b0aea41ea0ced089173904f61b5942904fa0be491585e1044a51e2001c13d0842000c0ce40b98d3e5622002c0370072173c28f4003909a000c0028763098200dc05c854d0a4e16142c385830d2a1b1ca7a883d0a5a1f94a1b89068d8f1d8c260852d11f1160e3b184c10a5a1c1448d452d8e1e163c01b9599040207fc9768841187a21243f088468a4f000c0028ded12e502e600180b9245e266c1be910311d502e64268003000a1c3c05c845b18824cea05cc763120e173c6d187df20ce48bc4c1891b11fa17cc87d40058ec6001448688450e1e149c411857b2342163c36583bb259a099c85840058cfa0ef489e85df261a14b4245858110a204ec97680b91af9000e3b185cb0cfe000c3ef88271b464af40028087108622ac1de85df20ee0f2e10f8c5d0911021e1b99217027e19a49154005920e22e409f8033006a0dcc05d8dbc800721343048039006600d400280030e0e48bc11587ef07f63a7c6f481b31ffd000e3f390670bd6000c87d89812b0624da001c0031bda2602001c03b00060df42a788e304c224fa002d0670bd61d8c002922f227a246c1c190fb124a55f447e40058fce1d8c2a68003000a08ac38385810b06153401c8033010e206442388f9077a33fc05c8de8810f021c14488fc810f00cc01c83bd239637a44248086800717ac001422b8cfe1c1c34d86c6800b246c8e5894f103224da001c7e720ce0014001806100be1a54a7a90fb0702205440183cb25be08aa425c3f90efb03f423244eb9ba637ec24d8df088fb0fe4232419d884219fc09e884d09d611d497d91f52182) (ReplayFast.packedGroup 6 0x22f601388bc92c3012c5ce4133883a04ca4aec035006e00cc6db49338052520a466cf5103863ca2464ce3703aa3b8221ec8c91456155c513403f807e10f2464c5612b1522f6015819e914f11e423a94f08fdf1a9c5f3474b8d4e1d2a3f3c9d3069228823a5c0f10126269a2b2c2c7066d114661d8e1486a3011c1a8443d9266387c0ea8ebe82674ff4099873525c10dd6050803086a3012c0248ee6858f014412f92ec856339147a081cf1de90a669c78f408023105c9ca80110e6a15948f3421d81d20374730412d87d20ac2057c04d117901ae06d8847009a4bb201fc933039a072c705400780d60dcc09f87ef000e04044be88a70fc205e490b848b07f20b3497640078fde01ac4648373000e04fc184921709161f9c334847708e606f41a8956f245240fc10e81790406238c09680af007e0dd4a50896512c20efc3a680770e6e4ac467a40af827e0dcc90b86692ade087409683510fde182410181ff08e64bec17880af09f648fc278412d809a04c467a40af8fde182403588c9027e122c3f3921708ee0dcc33483512ade48a40bc84f7259a080c47182f123e60acc14c81ff043a11cc0de903f0cc24bec844868d00760c24228807707be42e467a8afb01120b1c30387110d5e000c057812d087a02a439891531c0e463c944443d81d22572096cdc31b6a37046dc8dc71b7e3694071824f064902be0578973119a249405487350e961dcc096843c919b113c06e8e151caa233472e4973930e265c09787470ea2454c3e584bf12e637346ee81d5273d11461df92ed059647f2057c97708a202bc39a874b0ee610f495a812d825e04b40b380131e1a4b9c77444519812261c09787510f9612fc2288df2932f369c6d888cd1b59261e0b3815b1b991146097874d0ea21edc3e58451097e40a24bbc06700c604bc3a687510e6e1f2c25f897327aa03a472e49739be6038c6d847ef80d623241b9813f037e1f9e05880bb06e604fc90b848b08ee11e46bb83bf00ee1f9a01fcdbb1bc6377c6f087ef12c20fbc0b3856b007d259606e80e91c85258695a812f02ce3bc23f7cdbb1b56378c6ef8dc901c61fba4aec0dd1c09229e9148669242d211e41588a7108d22e661d8e30914f03a40718da8908f375406e8e309057039407680df1b5d205679d8e39039e3b8a3f7c3ef0ca11e161c78fd28d9b39840e48f1a8c2b05744b94613809a03c497643759d1e3a2c6dd841b06e90d4609f835124510dd67468e8b117239cc7018cd51d1101ae304806b06e604fc30a81bf0d1a485c24592cd0c2619a41fd83bd108e48a43f783750d8233f407f82d325a118561b980bb0c2704fc90b848b0cd211dc97f956e8b1b3394443457188264f522b1c20104064bb2292c6150b2a184a249c5cb0cde1e12226cfd5071e3d9a003c81506a6001a1bac373027e485c245866908ee11e41fd956f24564bfc2c680bb15ca179c2dc94c31a150c6e1fd839b00ae15c41eb4007800e01ae304837300d50bf62d685bf08710b7e8c4867524f10b4e30294c282ff058c4c34105850a46d4169406b827e485c2458669255655ba007c59129fe4bb2003c2db027e0c24292800f000e229c03581050c163ac4085812d0e9a1cdc4bb4105861238044b08ebc80d701ac30580070a4a04140d8900a80d7001c08281b12029001e17e82df020a20540078525027e0c240de831b242e124c12c860b000e0dd40bf83f10ac637cc0358faa86eb011c12c82db117239ec6e08eab00660fc40b08d88800f096473a8dcb01ce001a17ec13f020a205417e80f903620b7c12c860b02f2149490b848b0cd255bc13388e306ea113401a815b256a1d34366902105c2031a366d2b50ea21f2c0ad83f109ee30ac25c444d827e13dc7564375902a04140bc80f9027e122c0d892170cd255bc13388e304b2182c00785251cea3b1c78a8f0b006a059c1f892c70096197cad242df85be0dd40828815001e04fc18481bd0636485c24980ef0d9a10f43a6873712ca113432882511e7a354c6ed444d87da11346fc873d1e951b360778dc71d6a39e47428eb30836011c128816107da20aa249c47908e607fc99c42df902a041400783750d9a0bf407c81b101de05e409f9217091619a423b84792ade099c47182df12ba01b4125899709263f1a4cbc10909ee4dfc24d903292bb04240238651273224fe1f1902a85bf238c0778ecd1e3e042c788804b05bd238e02983f325d91b3609f84f71d710dd60078525027e0c247a38eaf021604b43a6873706ea354c6fa437585c2149440a810505fa3c640d8813f1d5e485c245903b08ee11e423983750ca2092c7e08493816235da1bac3e523e2409217ec179242e11e423981ff02ad003e1ba800f0c16041417e81a30a4a04fc90b848b08e60b8412c8309000e19441f883e723e24082003cf15000e372a1bac00f04b2182c08282fd0a4a0b6c09f81a3242e122c23991f112b9003e40a8525020a003c07788e305fa068c0d2813f0612485c21e847708f21d3439b8375008e04242498df905bf0b7c9cc449381de24940578089083611346bb865104963f221bac0ef06e90bf6a99903e801f238c0d181a502f204fc34683091b1637d482086cd01ce3c6495a89250e9a0224007808b0e6e1dac2498e5f015e3eb402680f3083a099c976901907be12341d8865108f20bf41258fc091c7))) (q (q (ReplayFast.packedGroup 6 0x10ac1ce416582da059474a417f930205fa149c293054a1712000c047000105fe0bf8c2b02c239c22bfc57f0a7e2fca73bc16b1ced328ea32857719452a3e2ab8561151d3b7e1f685429dbb11d42464ed9a01a126c7824ed784ba0aaa42cc5e710b12a9e5a18379154d3b1e03a807306b622d275ec66908ce0f2434c87bb21be3af2276c4ed2b09160619486870bf1052e2a68ec6824b052c09243b98cfa16041dc45798af21b22768c7e5061538c62348e309d9f0e841ee4ecd86820cec9ab8cf287b300bc1ec4ecb8d321a4c5e34ec9860e0f72763d13d176916ae1e485aa976717d41e487ad0fda11145d9871c8d8b17d436243cb8cfe41dc1de83ca9d8b1814a674ec3861655fc9858a5a9d73477ca564eaba4a6028a5dac973176908e611c857928c91b161e4850508d2451ca5c8eb90fa602f413887ed1d560b622d5c71d0a670afc912421fa0ee473c10f85aa8927087c9ec43c58b9619bc2ab869121a6124c417882d0fda1fec3f194b30a661834a5686b304960f1422586c49d83209c833913498bb181411f854a8b57179c62e430b8fc619cc2e48561061616aa6f5c6051bd53afe339931c9d7b534c38e48318792264a38fc71f1062492a75cc40521b255b275ac6770a810a1e23b921083370bfc0cd82870d42456a759c40f081a0b2c018499f8b9a267a6f6c4492b0d1fae1e487ea8b470bd433986d70b4524ae1748ded12553abe34b85cf0c793aae114871c9d4f155c249450d8dba11d42864ea38cee56ca462c67711893a8634e867d262d199e30082e9288d16f614386670b7939fe2d785b70c6530ae4c0817f1cfd246e12682571f611f8612b80e112350a1e33f924305fe0a1a2bfc3f7271622c2143c28706d1086e10d8c2a863f1f84153831f06b515f62bf857d25d918a68d486290c424fc274fc5af0b6e18da052c28501493a6e02580451cad3a4e24583f924293a3e8f890ab26ed1e3e2ec878e9d1b0fec4584e8b85ee42b2713c1c7039a389a744c6bf0d7619aa742ca5d28013a0e2d885b90c6d3a0679d81d31c7139f61c88fdc8437071c0e58ec6841f086c1074e0599ea48440184c3b9c0a30ea73dc5cf0cea56fa3c4c67705ea1e2273bc1611ced39e612d92c09cef05b47694e75a09e3c9c24d90308cc7195c331833a907f11a4202883e9667196c24448f98bce2ccc572843b04fe09ec47c4e7388ea26ba72fc07f2ac139762ab83289cab0f9c8104e438ce638de34792410d6938ce33886b49c6317b484684ca90871b5c4214e2f86fa27b2715c67f23e9389617a8e238692496a710c6530cb61b0a70fd2ef0d85385e13d80309c2b4a9c59b4e138cfe4842312ce3503aa3b7a30ec61d0c49383e2d785b70c71321612c825104963e725f5cc8517d63dc2706cf2329963d32312c6250b89382e7898f2d0a623bb21bac8bd1266046c1ba492b84f24884300892a9c073b0c71181c91e610a7e701829e9c0b072c0e68e169c07072c0e38ec8886f176421b4dfb9cce07147a64df985da0bbc9764df586f60de44e24df386fa0e044db4ded8c0237ae06692328f1f4b2c31b4437886e18e2320c6410f1e1b9a6f4d1870585378e9ea928d197537863ac93509bbf0b244634ddd9f263c8c0e48e669bb7195419c42b7856e0aec72041d19bb607440e98e1c9bb738a40ea8ece9bb30e641f083cc925f1e7c1e6489b913638bc76b81cf1e65226e44d8e2503923b1244dc1c50386384a29ac535113624ba6ebc373217d3756aa98a3e9ba3453c9b24dcfa56a1d1c3a98b8c920f03a4483411f8cd2047a04ec3e3013908861b982209b9b51cc7bc4d4d81d2353229ac17b0a690b7e2e782de97fb01145fe4dcb8d32512a6e4c24924d92e360ad8b8c9303058c4c04be784924a7212ec25d17cd371e2e694d08003058400043238d220c8a554c5e115511fae2fa87ea813b03a404e4dc38bd65712597c3290a9e2cba6e0d59b1f2536fe7378e010e7e0e7a285c37f0a1516b62d685bf087524ae45882d0889b24ac2264dbd8bce46026ddcf0f1e5214c47754ce19c724a146eb445381d2114a240d5090901333e34492f28037006c7e883911ee5265e1118996997b0b9c17292ec90a7214c9db460b999e32f43058ce09b7343d43084c5f98be3e4a6dbc42f08f903be07180ef1c8936d633b8dae9337266c7cc48cd919a3e626d8c0e701d23f8a6d7c5cb27da434a6d6cef71ef536ae34485e115f536a60e58ef49b4f037c0728db29b4b3bd468b8e908d9b1b347c54cd59cc237dc0458cd49b4717ac2f889c29b17179c1564d89817606da6b3c5e704f60aaa672c5a92a7d338e7308f49039e3c6a62acc551e9d205640a8ce31c5207247674ce3838a070c70e48c19182338c0e281c31c1d338e71581cf1da1335678d8eb1124a37da651c57925d9317e7a681c31e4530ee76e81d51c6530ae76c81d11e69266e4cd8e6a814b102c05243a599f223e41d24961808e25820f9c60703e53026a17893297d70e447e74be78412338a5d7c29d21c12e7613680ae853f3b740e88f36851f0a3c14f85c4966716bc90d4a5d8b5254024d3c6db291a53ac85590ae8873179c21c49a3813e036200dc38d071e3d8a00cc01b0032067a4cbc68925c5261e2d794c0874b00c467a83a492fb0ad41cf47858f0a3d924bbc5cb26624af24b9cb3328d62eba4b2c26706b5) (ReplayFast.packedGroup 6 0x3a447448ef502224eec9c684951c0d3a2603d8dc51d123a8624a913e9d1305bc089816b00f607e43ae91531a5e055c0f48e45273e3ec419a83331e1138f61f593ac9c3312548f84e07a3e23f826d4ce450947037c89f407b9b523fa47f2807b092a129c7f081c71e82381c74880350f320f9402585670946150a3ccc0e501be37949e88e448947070403d84a30f3234bc70c8fd51236096c4848feb0a42053c77b4e1980f6128c0e08d2f02e63034197832d0d1a3ec41278feb1d124eba703c1a91cf937161f583e51fbe3f84611c39b252d01ee0e0879902ae01ec0e381cd1e825054722479982363d040e28e4503ea00940e080d301ee14022b3c16b1fc9020603980810106158a1d7c15b0212194409482470e9a1d4467588e30f321f2c7f58fdf075e159c8af47f584de33aa10ac2070fea085474847f583663f7204eceb11c123adc754841b01391b6678f8ff68d0b308c70c4305860a09f41b787f5041a0dbc13e87f50db2099405d86850402158c69f86f7876e10d2342c68506de09f43fa86d904ca02ec36f9471027634fc21a83b71e1237e427e85010dee1a84388430584fa0dbc05d830524fd2fce003870096ab24c444089490f5e258a175c369034a41ca05cc0b90b761c3c175867f08e62d4402b84b117ed2d4633f91ea8963139c25845bb96a216ec2c285870e1e158cacc4b5181761a84387845b16a213ec5f98c3d03fe45bc2784b538d421c3c8cc45bb96a21c3c22d8e7f223616ec0d692cc96a31c3cacc40cb9d4a3714756809d1c0d030e8a9876f0196030a5a7c4e112662d3627283d4965b155c2a78b2c893b3d6471e81c91dc90fce2398bf70cfe0fcc70a831b09110fce5fb84730b6a19fc183848907e643041df8ea1065e519a24bc49d092e3c82299c6990a652bd633a90d294cf1734a4a49f58422332a47fc0df01da110a407c5eb1d4d0dc60ff880e86a70d4c5a987cf16aa0df41c08af506e2299a47ec3532ab22d4a3e7c8fd15ea0d4c3e78b5291fb23f44fa435386a62bd447f89f586f627d25a3d3a909150d4e5a38b5506a62d3c55fc709283d0d4e5a38b5506a63ca45a84353800e2afc95e882d0fc60d4c47f89f5069252b45a6884906fe299a1a9cb4716aa19bc33b8b51157e0d4c1154b4791fe0e0c4fa48ffa1ce2bd447e837d16a923f647e8f2f16a123f684488fd14ce1a9cad448fd96a623fc47e8b470bf63cc430185ff169a0f145a74f3189d2162a797c70709d2488a4d1d20713453ca6383923f14ce424c1bf89f49cbf1a7c33f8b0988e619aa299c3c90a0a1b5c2348811274e1ea429945a78a0615842d3449f8d2e43ec234849e8e4717bc3914a93904e05ec2ce4a8f951e267454b856115312a3e5498a8f1521064e83081931612385e13f8e1688bf117c72f4f27885a109c2e240c581c610fc0624f2582c2042494a4f1f89363fca78ec0e5227d3b9e3338d059e1646a489d480f89ce203c33486ad02aa5494682823d0681026e04d90908f7b0f243de4ed99db24002257c47329cd11ee34c87ea87af11ec23086ad265e12bc1eb814f1dcd3c6e07b91c69277037c1f2913e807700ec49d461b8076186a04bc03b012d268e01d89a2904b00ec4124e71807639c2149c03b05253a2601d8e888c5300ec314428f80760a3a30ec03b0c390dd601d83749e3300ec8b84baf80762eba6d5c03b1b55133e01d84ce820b00ec082411d80760472145c03b0515303601d8c0c8e8700ec3a14f1780764cca78ac03b254d0b8e01d82e2979700ec5e54d8180763602788c03b29392bee01d8afa9e1f00ec88c40a180760282786c03b213d3c2e01d94249e1300eca0b42c380760b0a781c03b256d3bde01d92a49de700ec9184cb3807632ca778c03b24c9203601d880c822f00ec08b4eed8076430a2e2c03b0b8919ae01d866a9dd7172caa34ee7844a34ca130c03b04c13abe5528aa1153652c476f4e35879254825e2c5b10b7218ca5cccbc507922e626e1c6012a9935de3378eae8fbb38d451e44bd8fba12f22afc17319e512c601d869f2336260c606831b09610d36348834d0abe1ad2660c66f2a3220b43f1882f0ff6172c9808cc11b8651b4a5680490496113c6bb4eb99d723b7e3488ee69aef05b476f42fb9aee0bea6f4c8c7007603d46f44ee986fa279a773c5eb2a253b8e9078f8c9dc3285c8dc8a089db71a1c1944e1580763852769c68f0d2e285a755c68f0d6938d650184491419389e34791089c27389c79c81d31c69086e224821a9bd700ec35f8c0c8797179c1e54d8d8c5e3aaa43ec2e71bd50e7623b8e12823f196c08f409981320e7211cc605047114ae26c90ef2256131631f84030c8646f42624481a22621f21f4c52b090100461f480109afb00cc6c6432587ca0c922efc5df1af907ce37c81f28257094c095492f925e1c62311c41508a908ee11d83368c37186c3114e2d82d238b274accf5091924ee36e90a29237246c49d4e819d0207340e38e289347268c2e24e2d82be05b476d4e039c063a5471681cf1da53a560e281c31c21025e1498097073939c630f8bae9c8f391c7b44d2d8caa25e418c4c2b88ea48525f9c5d908fd260690a83fb091524fe1f783ed127d0cf6356833c855b0a9ca8d82ac856f0adc7d882bf1c8910de3c5845b0bfa10dc2d8917a886f18ec2ed87b1086d10ae29f8d2c873b)) (q (ReplayFast.packedGroup 6 0x13472b8161036206bc0658def0212381a3e2c05300a217f4938479980a60134027889a85331824038807505660b7414c475ba59a484c24584ab0eb31a2402b473d89f613fc0d0811a8e6f1c2489484ff03424b3238fca1f1442158450e46fb8aae3b7ca2d85248dcb0fc4a6c45678ace38ca310c5510f7e159e1a186e489ab19cc338800715bd134e23485051189114627084d509a616dc32d86fa88571734abf9325292910562ff8f0c87c31a9c99a43d98bde10042248442875f09ec0138bcd29ed0e5e1e48ad286cf188452e4365a34e136438f434b8696440c55c434b86964224576434b872e2b641b28aef06962b221b2c36703fe0e5c56c84e909fa111c1a58ac109b2492c1bc882f149a1e9cad4836527e90e5e1d7839715de54bc44789db03322ae41c294bc875f1384577839791960df46a48ab886cb0e9c063434b91960c1455c834b06fa2bba1a5c8cb060a2ae41b286db06f2293430382790b8a0d2c1b3c37b13b50d2e0ff95a909d2031c21384fc867f0e0c1bd8b02856322e40e5845084931ab412441059346041406942499b323602052c0b30149031e3268b3280cb39440298e5b009e387403281af034a38247148e6d09ea398473283e309364e02032ce51018e39340298e5b00a239040278e1d094a38e40ae821506960ac4704831d036606a46d98e29067e04b401980650eb238ec124912e8697369c075829b00110ac60278d171c3908560278cde828f1cd4056406580664644289804f1c3a05740298e5b00a2390425280651ca6148c7378e65049e126caa7406580a6396c19f8033094a0e6460087950e4a019420e8e68818f013c70e82b1018e051c10a8e08867f0f947324147827e031c158804f00a622cc35690f2818f0cfc71d80c705423942063c30900420cfc71d82b100a2013c720824d1c3a057c0298e5b094a36cc01981471c122e343ac8e51052a002407387df018e0f8473793a11ca5051e6d982b1009e38740af8e69069638e40d08e29022239b40a38755229e353427a8e608697394419f8e3b06860a549a1433f8562013c70e830d1c1239440d781b3035238e46d393bb1c510ac60278e1d00a6567472d429985e2002210ad25f1719075e1f6816d0e4d061e0c3875b025104be0849406825b057493b40ef87ee10ac29f83d880f7012c01c83e12795004606e803322ea4f5a004c0111dea00247f2816b1ece05b47ea81671d22044c03d8f4102b234bc7f484f503be4f7c6068fe31fc2121c0d68fdf129e379203dc07b025e3d9a03dc56700133f947f480111dea0024748807b03423d047f386c709ea12547f183ed035a12e46f287c3083636c49ed407b80223bd47b384ff0a0201ec3cc8dc51d423d9c0088ef509fe0024748816f287e4e3c0f48f411c8a12ec15f8fb1065e113201ec3fd116100260088ef5001205cc01e8f6709fe140403d87991b8a42f489f810b025900f67f480111dea002401a8d2f09ea077c6068fe307da00f47a092c702164e0432f8299092a379499c802b065e3ec402480ef0e5634341248feb195e3e82077d28301dd00f627a8fe303ae00f2004c215258e3d04097800883af567c077412f834a3f7208dc4731d2500f60088ef5207e12540eb817102363f9c27a93df1fc6567c489803d08363692004c2151faa00d40088ef51ece13fc280807b280e1e646e2812f00120d9c9e5876106961f1210ac0111dea197c3af82151ece13fc3cc8366842b3f5419f8de50ea21f2c9ff8feb0e9a1dac0088ef502e203e410a83fd0561085610a80111dea3f5419f8de50ea21f2c9ff8feb0e9a00d46978fe309f60fb40ef84b9092a4ce41cb84a5225e246c4848521066a3bb21cbc0111dea077c94142159faa0cfc6f287510f964ffc7f5874d0ed608547f184fb279a03ba10ac0f900223bd40b883fd1a3622c41348fb1042a3e8219fc7510f964ffc32f875f0e9a1dac14c833f01ca36a47b3433f9fd6004477a8367067e3d9a1b3c07b03f10cfe1fe817102020ac668d88b104d23ec47d0830d24cd0a663a887cb0e9a1cdc7f380111dea3f8c28084fb07da106c0b884b90e7a04b624a829881031cd49b1401186ce36a40408e91002236c41d740119b5238f47f38fe509f6020474880111fc60fb47a08111028204b48a081c105624f349e28de501124efa096cda91c7a3f9c7f280811d2200447f183ed02c20cfa008cfe307da05847a0849509363f840d68de51b62023420d80ab0e761ee48f884551fbe04b4008839728423faa1d7c1ad1bc9020671e8f411fce056c0888da91fc604a43a687371fca13ec1f6937f092a126c7f091f11fbe105439e8de501f24f340778081075d38f671e81a11d2138f67f38da91fc6567c722815b02123694703d29f27ad36a627a8fe89b4b068c6f243679ece01ec7f4850106ce3f947ef8da923e23a247f08e9109363c921b3cf6702ba01ec7f38fe51b4a391406f836703f23a443af8e3d1bca069c9c18f409b4b3fa47f28f6700f60504a058f411c0e37946d281b31cf936a6273849509ea3d9c03d816b1b52019c6e281f91dea1d743a981489b5313d47b3807b1d4a37949418da89d4b13d47b3807b1e393a267448de5034e3d048f88fe107ca126c3e34e8980f603948f88fe107ca126c89f4e079fce05ac03d80e503f21d7c71e8fdf0cbe1d743a992c7011a) (ReplayFast.packedGroup 6 0xffc8fe88fa85f3125400880790de613c409e8011001e01e489a8839220a13dc490933d02f6545209ec00f002201e489a8839220a20ec3dd883d0f5a17cc34a86f3027a130441a840505f212544c7846907924c5499e84f10942127c22283ef022207040b080e308aa1d5c3da42f980f20044007813d106a44d441c82b110520be44a48915239646244bd42f98022003c03c813d080a20d40078079226a20f43f2832305f216341a18051027e12022c6d13510761f8c3df953306a641e44a043238022003c03c82b100e601d4184835b0cde00440078079056244d441d87e30efe20f43d685f30d2a13dc0298043009a0d341a4957f0fbe41a441b855d02c223fc2a18651006e0c5217cc053009e22cc4568c3723d60ef41d388bb0aa2173c8f0413d856244d441c882909ee1634385803f09be48248358900807f1c2c89a801f003a0134027893d09ce21c409e819f007d04f61b78799027a0be419189568f3301cc026804f00ea0d6c45b83491c8d1c2e4b184df129116362c6896309c60e0c440458d931e15341e49135107220a441e87ed00e601c403a80772b5a16344aa913d20d624122c6c4e30b1a21dc89e906b10c916363cc819906fa239489e906b11ad0ac629784f7003e007401080230d5e1c2c3878003056224a42c6895f09be138c4a2887f07921e640cc837d11d91636357913510761eec41e87ed0f5a17cc34a8043080a30f44a2898f08d20f2438e9315093e1284222824f07de058407190c4856344d441e87ed0562163449a8819187a25322c6c58d123230f44a68ded126916362a7930b12fd0ac62e59135107220a441e87fb0be60ac430786d9292a001c16d92bd00a2013443d88ad188249ca158d135107220a436c9135107220a41588c3d0b191b6695e8007115d163695e800711650ac62a7854d226a20e441492bd107a1eb41e48993000e22ec89e88ac80f3003c008807905621c1c38589a1136630f4003895111aa4af441787ad0fda16344c286d90a9a44f448e883112711b6695e882f0fda206449c458dab0624e2158c011001e01e4158858d0bc742244d9458d8a5e1c0c27484e109ca26944cc85570b190ac603a800f0a5e004403c80770b2213dc026804f0bc61be427484e109ca1b64498870111022d54158899d089225ec89e89148db301d429780770b22007c00e8021004619bc36c892910fe257c4a291bf0f5e24444ce913d12e91b6633780530aae1b643e2886907923ae41c78f808f8b014c026804f23aa23240e68e1b0936396236cc04d009e21bc48f837b05622374224827d06de1f3c6418ae48bc71b84007801100f21c42065c8c511ed01e627b807300e2014c026807500ee1c34384870f136626ac49c80cb12a20f2403c84e325f6222c1ad88d50fbe0d2441b81c91c91032e4d5807300e2014c026804f00ea01dc61b84e72a66484c445835b11aa0d2472381a91c0501e64b68939135619bc8df891d2ae226ac4c295ad0b9e445c3f4400f801e01e43e2892680f3003c03c87071272249c1698381112d01e6007892729fe24e403c8931003e0074010802312521a3c02980512a2220ec3f180cb126a178c457957f0a9a525a065d511107a1fec49a88fb0b9a032c2b083771245032e028804d0cb251a416d909d112d01e6a7f9114801f004444880790e121c1c00786d880f326542fb80cb131a1c2c38789911316172c44d88bf0cee18f41be838300f20ca244dc0071315032e4ca889b019622d44c89507107220a48c4906b12e244f448548b58e1a262c2b0837712e1032e27b950710761f8c34780ca9137541c41d87e30d1e13dc2a680cbaafe032a448c7c500ea2244a7f87111136014c0289496913701dc1bb85929123014c028869d0a921b0445a487ba3564af444840cb917e0dcc06547df80e6014c026804f00ea0c241a4835b1df63be421f8e1082a7014c027899502a625423e9c053009e30dc23991eb126e0e9c4c68991188a20d44b891cb12151b66a7f84e51285054e23989368197008c03b813f28e2444c0a9848a801f13dc0398071009a013c03a807729fe1c0c27484e1001e26444c5898d10f6256c3688693007e10148e0846902f6242c99e8007227a1f4c3e888bf1da225c2008c07300a6013c03a80cb29fe1c24383801113162634ae1800712860d6c45f868586921b6477e4011809a014c065868500e601c403a870900ee1c1c0078051008622e43ef889b1cae3eec811824f2052058449681c9039e305c7a281a3205e00446f7492d89fa07fc43f8557110122e60298051009e36ea342c07300e201d438480770e0e003ca7f8053009e249c49689310aae570c003891f115e0d6c1a486d91dfd032e06595c309fa25440ff81ed870621ba065c1ed2112253c02988b9009a013c342902f09b213f476c90290936032a4a7c04d00a6013c45c89b30d0a1014026804f2b8625348dc8469129e20e4443910503fe54e4265494f880a014c02691b908d220e488284cb039e398a0f6c94f12da07b41c1887083db013402781ff03da268e0c6837d11c1253e23a888f2402008c03b84fd1237068490a4913809a013c0ff955092130df446c48cbaa1e20e40038829257a22ba45cc93909fa07fc458c38310d1226e028804d0a6238fc21f8fbe8fbf014c02690331cd610fc82242d38d3a0b4a065c0532046))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20fc46c40158022005400784f509e6013410a401986fa237200ac00f09e6010c379807300e201d403b8079003221c4377888709b2219422d887f10d213c400391cb187a217443b88811a721f4a008c03f00a200442718078802301440218011134621c2008c00f007e13cc028807300e201d403b809d00321b7c00a886f00a6013c61b8010813b00fc0c684e70086027405fc37d008501e602181990645014601f800f09ea00fc007804d009e13cc62c403f809a013c01f8ddd001e13e482a403f807e06940218079031e0634029805106fa2384259809d91b2432446e407987020df442d913110c100fe021945506fa00fa021c00f00e601c4026804f00ea01dc021807909e613e405f809d1bba515444540bf80f2003c22d89a1127217bc02184f3088e001c46a80bf0cf626cc33b89771b5e153416d82dd227a22a42f380bb232245f205fc9ab11aa014c02784ad12a201cc03a835b0d09027603c891d013a25b426c85e2813b003c038807708ca010c00784f309f20134027807300ea01c403b80791226222c771862b0e1e266c4d586b125f60d6c72540798086003c27994870086003c279870900e201dc03c920108c901e6038804300f21c24007804f09e613e4383870329fe111c04e81f30b15027600f801d009a013c0cf853510fe368c443888110b619bc032c2dd1b5d010e0218079283e424c91f80650532163444a4065a12648fc00f801d0042008c026889f10fe0b2c49440438086003c039807100a60134027807500ee019404e80bf018a413c790902d1f2207240ae80df03f2222c3af84e309ce453c3ca893912da254426c83c3078e24749ea83a909d610bc80e40c5808613fc05fc00f09ea4142021c00f00a6013c021845b123a02fc27a95c312a22efc81a40bf813a174c026806500e601c4029804f00ea01dc27f80bf018a254400a84d912da4beca9788d51116072440a8c891e26066424c8497019503160398071009a013c03a807709be139c4b6888b09b2316205fc4ff00a6013c7cb91dd09b20be44a84043813a003c22389a1000e235433b885700a60144021804f05324af4454882d0fc602fc35782d3132a17ac6d7897705c209642a68559218a058470540bf91aa01cc029804f00ea26ac1ad83491e0252b40a9401580a6013c73a400f801e0cf41588015018a0b3405f891d043a25b426c9043089224e210ec053009a24e482383770892137c813848112a102fe00782b1067a0b3400a80c5017e17b400388ad257a209c833838321f62194abe88fc817f003c19e82b1002a0b34062804d00ca013c10e849d0a5624842248249017e338c0d181a119a9127610e85cb027a21c43718868843b54bc45884752a5e001c2f685cb00a6008c026804f00ee411c22484df043a092448d8ce2843b2174751886e818b0b3414c804d00a20274aac88a51232031416d82ce818b014c49a911f100a419c89a905d13210056007833d05620b3400a809d08260a6402680652ab202ec49a849d0706378a04ed55913650056007833d05620b3414c804d00ca014c01080151152450c49c8377017609e424e8007077a087404589250c2a49fc04e81af1f0500561c1800f067a0ac41668413053201340328053009e378c24f80bb10d237dc6f88dd3119607fc1f180c5002a3784670449f81761276029804d121a37da240c49b2079066e0c6819a859b26841c1813d10fd0ac6007833d056201e603c82cd19663b1a03cc69b00f10b2e0608064856353fc029804d00ea01dc165849d0d5e1644158889f113a155c0329037209210fc44b42b180ea53fc03b849d0d5e1644026849f0902019415f82b0893f0de4476449d8596127424f855d0b1b0dec42d455d9e5e228a24fc2cb06f2127644a88f124460dfc2748860890353fc2408557124d1206028804d0e7d0b2e36d82cb0f0e181c13c85c4867b003c19e941f12720e0444b82cb0f0e3c3c4844377809a0194029804f06ed0cf60078053009a013c032833d03aa0ddead18f12867b0ac40268065057e0ddc42d923f06790ddea0f82b1009a019415f81ff2a2a063433388a906fa225219ec07300e201d403b888b10b60b2c3c38f0f06470df443042f989be25b2158c04d00ca014c0288fbd087e3f0a124c04d00a63e0c032804f0d9a072421f8f12827b07fc280407985fe456a01fd10310c1004600e8023059a0922007c011001e01e4158803f027a0be4380870d13490be617c82cd242d0be609e803f0022003c03c82b1226a20ec3f1883d0f5a17cc34a84f700e6014c021804d00ea0be442a8935119e19cc1ad834d069255fc3ef9069106e15740b08323110e4f2c27188ff080a259a191c05300a20134027849d039214c472442f98e1a230c1a487bf06ee25d209ec03f0022003c03c82b1226a20ec3f1883d0fda1a5417c8557000e0c8c09e898f2afe22ba09ec053009e55fc09e88b28647155c89a883d0fda01440278935119e54c4339894d20960d0c19e86ad0cd2366217cc931134a0be41bb897a85f3014c0279583129204f661b9086807f0044007807905621b843798b390022003c03c82b1226a20e441484f7004204f417c8931123e19bc27384df007e2a7c434837b11f623648e5953301760dbc13e927e85f304f4008800f00f20ac489a883910520be4835893085f304f4619813d05f2) (ReplayFast.packedGroup 6 0x2f7c2838503065e0ccc19a8d31012a05bc7848d4f07d60eb43cd87950fb61d7c0958d650266148433584731e3207046b186c703d2330c61a80df181d04ce6ac832f1a62140c2838333066a2f7c04a8f091a9e0fac1d6879b0fb604ac6b2816f19da094c099838f198504ce03181ad1aba300c099890701b600f46aa4095865e34c419a83331ab23a2c04a87f32aea353c0958d6504c60fec1c6838f1a3a330c0b880ff004504ae28285030d62096c1f8856c812b313c6988bdf0a06197c3b3812b19da082485f86890cd600fc2398c4f1ab24b1c64d903f012a06fa2fcc5070a060eb2034d29b1935018e0318cc302d63562031c06300d214242828d5902ce05840b68c4f18e634c40d0832d065e0cc464d8d07045e1dc48a78bdf035a3574601808d27563c246a745e5835a300a2f1c1a11935177e2848505045d175e33f8c0d233516f62f685ef1705169e355859d860619aa2c6c54f0fd50f4e302824320ba127c16c83d3019e06322b1c4fd035a10d22a9c4df265250bc39e450faafe476483544c985d209e4a7c42838daa101439141919e2e143c14192630c02102c0c894f70061043e087810b0991005e00b9366889f001c5564119a47e1c0c3838118882353c478181b885c3123463f848a846b15442ab8b2a823308d43038f310e1215a417085530c0e104408c8b13162e158c54f8329105e1a8ca43905d0d0e267c84c83f7169904662a982e10e1215a4208844f023115a633b866f17e60d2a2b1cb1311b62c5c26c8cc0889f46fc590849d160d104658c91bf164508d611a82e189ca521a11acb4116362c3c11a8b3d0e1248fa11ac553164a1a4c201800708922aec5f78329298a10aa115c5cd0ff6267c72e949482330ca4650942320ba195418340b1846a046452b822b05c2297c2eb8a630cde02c452992fb237e2962058c373027e176c346845b0176548c05883c485c3001c11ac41114be08d453282e114b229149848a630456046452b84690daa1a4c95e8365105e20b452987e50fc63b0a208c235157e2992170c22b046a29943768a6309c2291408c8a570d26223c892920114aa16bc2e18a5320d620b43f1957f0a9a1cdc52f849d0ac20ca452d89a70d120eec8414235845629141a486730232295c11a8a5905c229542fc8a532a0e38dcaa2883d0a9a296c3f685612b5a297c19486ab2b4e47c49f142e1846a29641158a45069219cc23a8a550bf2541c71b883b10721dfc41482e120d6298a170c54d045629141a486730bae443452f81270ac2560452d423585c2298c2f282e114c61ff42eb823485c3046452b822b148a0d243398693237e294c2fc8e370c7a15342e7913d14b508d608c8a5704561bcc52283490ce61a4c357889314be1c442f6950f209620f441d854d0ac215ac2b487fb0efe1f8c52d906921d212dc108913d14a6173418a830f021a1cac22782e10c21046611a822b0822297c2b1948f0ac2296c52a86e10d5e1bcc38891cb14a620d452c84df111e0464604873c8ac7104452f822b0cde2994239856309ca539c1e0857d9d724b5c1944411a63e2994abe84108ac708ac1a48cb3148908ae11a8a610456158c52b8a5514ca46e441c88290afa291442f800714bd15f633b92bd21a2297c2e985bb14a5158eabe8a61045610445324235a112298a115ca550e0e08ac23984e516a2539c8ff90c0845748bc115854d0e0e25bc52c8a57043a13a44db87af15a20ca2107c235041d15761c1837d13dd14d61ab832b05960b3a208c50b1be502c613d841080e700a401280b100e506d62f882730b4d045e08b8f03036913ae1c18e2e89670bdc346943f27863c62256c5fd08c21f5a24fc155249d127633790d52a61063e0c78304829305743a4814889330fb41f89024892f0ed4018448180863bca1f4c2dd0011087e1398788801f003c10f4305801e0c121b8c00f06e1064e007819287af003c70b43cb801e0f5a1e3c00f0f410f160078e948753003c65143a5801e0f2a1d1c00f1b190e2e00785bc86ef003c2be4375801e545a19ec00f1c090c8e0078e1e85f3003c47c42d3801e0dd2166c00f1bf10b2e0078cbc8563003c4294299801e0fa2124c00f074908860078562843b003c4794041801e010210ac00f18d107ee0078b3a83e7003c97741ed801e07ea0ccc00f0bbd063e0078220831b003c6af4153801e356a065c00f1a7d0316007868a817f003c69d40a3801e344204ec00f1a6501e6007939280ef003c4d44075801e028a039c00f1a1501c6007906280a7003c1d14051801e33fa027c00f19f9013600787f68087003c67c403f801e33d2018c00f0061008e00792ec804338b473b8f6e803f19fc59b401da6624e4200cc5ef078900562f68db880231724a77400f817e003c021804d009e0e0c837886103fe07aa007d089002a003c02195c3003206340f6400f807e06340cc801102f6010c007801f003a0084011805100a6248426c859d11f6209c22d86d91251014e02191b9107a20e43fd9105105201c499e805310e101c602185f7001e111c2cc84050802241422d895f257a53a430888b711320b6c1b6828315c9014e02191b910724414007844700a64cf498a838b12b6417444c40518706221a01fc03f002a244c021837d0706218201fc04302f600fa00ac17b008600540c7818d09ce006401fc37d11c2)) (q (ReplayFast.packedGroup 6 0x364c66e816d035232b49ad81c31b3e308c643406f81f6040c0378c151ae6364c6a3803307f205b4104811b01ca06bc66e420984a60a5467d411b87ca012c28485050e4e025c3ba8c8702de0b1c1178d1480df03ec08185090a0a0f9c03783f9023608245ff8c0b04b604ac3f8879f0ede0e345f4816f058e08bc5fc420982c60f9c025810300660394104814904660954150c29519d108ce02583e70292142404b8c7102de0b1c9c38d0284130394019816307ce012c28485050a0634f412d87270eda1f6c14a856d19ee0d2410c416382d205ac69e411b823605140198163026605b40ebc1af197d058e09983e7009606bc65f814984b64d24095411b823605160d78bf08237037408d8133835e334208dc3e70a0e14140d78cbf184a04ac3f8879f079a0e3424a8c67287e07a466c406f87ce012c2838505180a34d46b7803304b605b409587f10ff21e7c03783cd071a039424a8c75198e1b1c6b840fb820614240d4837507f20fd46b78c051ae632746b68033035e331c072816b27064e1c63a832f1a11025e023849b03ad01a615c822c80c731842798c5a801b00040068063054a06cc5ea809718360a6c1508c4d00d2315a04bc0fd085e024c94180d508fa54bc300809680d3038402285090a06312c1288217189600dc21780fd0ece01a41cd8c5303620f94624816b0e4901a63b38c4b006e4b348898bd507f24d1c08d86892b0a01a462983e50e4a05641bb847c80d346c42b790b480c706cc6284017872634d2006c001001a1424282850305360a846908cef04a204cc10b8d350eca1dac3b7874d256a31d4197822f1a1100360008063085e0fe40939149001a024c941877d212254bc04c8f0a801b059c07e81ab07f21424281829b054206c40348133002e0034094874d0ed6085c1288c95011e30ba00bc0fb006a142428380170216322c1c88c9481f701240238045183a30c42af8c2c80c70004150829b036206ac0318cf680d3323c034808f1851018e031876b0e9a33449d18ca480d300d42848507191e30a4658810b008a058c00b40638a12140c10b82511a490186128821680bb11cc3ad400181f601746278d59097a01841198cc30002300c0d182091935000602e8c4f01f601841198cc3020205140348c730212000402380630a12141c00b80890116034c61a4145838201860348c7300ba313c0848d59097a05143aa806918e601746ab8c4e80bb01746ac405f82060dd202ec4bd01f601a4639805f18060174661823301ca052202ec5e3097a03ec0348c7300ba330c27a8d6280bf12f40348c73034e326c02e81ad198501769dd80670f8d00e61f284a90719000607d80391a9e01a463980350066017c030805d189e300c0d68cc304663564186800081f703ec6ac412d8e2a1d54096420980d231cc02380630a12044401a8507002e023c61a8089101607049e240fb80d231cc19a8cc301f6042408885e3189d03ee19a8cc309b635541f6806918e6011c2848507097a082464d84d7186a03ec3e0871301160eb226bcd55066a330c25e82092b3e326a104c209189e0fb49c0420989b60fb4031820909ad136e01a80330bca313a1d6c1a318050cd61d68334897b00e46a78069061a31ca1d6c069039631ca19ac3351aa90e36283850509360f3219ac0ed07da00e46a7806918e644fc186c495093647c46a840399ab2140c2838039108908ce0348c730386072464d8c352816358a01ccd590072330c3c6875100d231cc119812f189d08ce3c98039198608cc64d87910fb21e543e180630b42165c32381a71aba300c20e84dd09b6457c59a939084671d4c0348c7300c6070c93b40398f1a1d440348c7300724ad462740398f2600e4104c06918e6011c2848507035a06846018c9b03c70234088871283af141c28283e5125d04ce129830d251e4a8207dc063097102b635883f1097a04aa04ac12b28324ffa034c063012a341c056817300d2353c0998247049e092c6b28d1d00e203fc07a80fb198630d460181cd057e160a099c133189e00d40348d4f015a025468380491ab2018c2848505045e1dbc3ba81d704ce078c68e82091aaa0fb496e8727180603b40718cc3279e30d2104c3f90206207a0f1c0ad03ae099c2848505012a341c117876f0266313c01a80691a9e01246ac8063283635541fc8d1b0722330a0ebc5090a0a0254683822f0ee21d9c2818be719d904ce0348d4f015a0cc41968bdf1e1101a60568173012a341c6ac85090a0e141428183eb00d2313c0898209049e092c6b28d1d075a1e6c3c987750f3e08cc15f8c35173a0fdc6a883cd092a358c0f4815680d335641f580951a0e018c28485050bf21e6c3c687750ea208bc119824b05660afc68e8c3501ea078c03440ad812a341c6ac85090a0a34c4126822f0ee21e5405681331a9d02b669880951a0e09342848505045e1dc43b381d7189e0c346768e8b1ab21ddc3fc812b1aca197c8a78063274200bc97f8413017604a4601800d01590c362848503061a08620ebcd591a62142428280951a0e093411787770ff204ac6b28771229e05bc1048d4f07f60e3c66181a1035a326c601803303ae09b46a98d1c83af142428280951a0e09341178775009235640118d1b01b6075c6aa433384da01c2104c5090a0a0254683822f0ee21e546ac81338a0e140c42240959ab2) (ReplayFast.packedGroup 6 0x6a40bb80750136325201ccbfb00be2ffa01bc03703ea011c1fe85090a0e00e40d4817703f601d407b8c9511820234088812c807303940ae83fd1a3218bc69e80ab18620cd469b849b0071023e284850301d602b401b8251011e025410b87690e6a03ec08dc1a9192d03ee1fe81a903f603dc08d408f808e0ff4284850717fe06a40fd8bed01ee070c0888be5011e04b2056c3fd015a2f4c5ff8bf5063a07ec29193a1041a00bc78493190d76117a056c1a907fa026c64b8c8f015a0c740fd852327421dc407b802f229e30842b89318815b0ff42848505192e323c0fd806f01ee324c6108069849601a204dc1e30e624d9204bc3fd18e22fa40d4817703f60f1c632807501ee319c6378c1d038a0254635806f128e31b204ac5090a0609449519364808b005c0228095012e06bc633409782de01d404b81af1971025e0b785090a06095c0a2809b061206bc099809702da03ec05682170e72354a07dc3fd0a1214141348523274201bc011802f196a03dc98c80491afa3094209929881370ff42828503013602b419082690a464e84106820b1a362b740178487090a2f5c98c866b0a723c9a056c1af1961026e073825702de0ff4284850304321d943b4876f0e6a026c05682631d1a346c07b8d1f184902b665a81a126c6324a04dc2570bbd025604a8be902de01d41c98bfa812b05a401980e5012a026c056816f00ea0e4c680824d01f6348c6118d2881f70124284850507ca4e12056cc6d049a02b4284850301f60a5410b8c6a81f7142428287650ede08b415983a2813701bc04d80fb00de31ac04d85090a06085c3b4873526ca06a463240fb81ca1424281816f1d1a03dc07d81a9042e1da439a93650237347c61040fb82de01d403780fa8137094c04d8c6b02de01d204acc7d02de01d404a4045808a005a07dc39319cd026e129825719cd01161c78045013606bc65a806f1962094c0378cb10a12140c10b876503c6025a04dc04507fa2fe4131838f17e204040ba802280df0c84aa04045808a082404d8775072601bc04bc1a9035e322a037c033008e1424283808d02221c6a022c04517f603ec04b803307fa0404011826919ce06840378c9481f705d404bccb901ca4e0c0d48c94808b026c3b88767049a1424281807502ea011414a821719ed011604d87710ece09340af862f02061424281828d052a085c5fa8cb117b200cc072809719e20e6c85a853b1e4d005e2848503180a00cc0228d35002e348403a8175198e039407d8d09049a026c3b88767052a085c67740fb80ea05bc63a8d6f02b218bc69a829519de094c04b8d6d046e13bc2bf409b849a177a00bc0fb002e01161fe81a902ee07ec1e38c9d00ea036c07b8cc71a4230e402291530d49011639893628043000400680630042026c6908d6f008a03ee0d78cc6808b35cc1f88259180a1414281816b008a34d40d4831d02ee327407d856d0d5e4d649ab8cf31a1201246be40fb9ba21fca022c16b07e230140738033068604ac0a482a50fe601148a78c3901ee50549b28c9c81370004006802100c6026c5fd80fb02362ffc104c1af07262fc208dcbfb035e06a45f68bd317e203ac08d8be90393121c2428f1482374eec24a849b23e2301a07dc00d1815026e000800d0042018c04d80fb035e046c242848702c62f6c78a4163890a121c1c88bd71e29046e6a584f31a8503ee07d81af023606a40bb81630412072463394d518c907260738033008e05840e48c8b0dca32b20e4c161008e039c01985090a0e02340f181110eba1c5460781c919b9082665c8c9518de039460781e30eb9058e0b18cb9192a070c63741638066039c0b188cd07e20964640804702c21c640f18caa82c7058c2798c8882c7039c01985090a0e011c0b08163011a070c0888cdd0e2a07261f882590e49058e0b081c107f2322c65681c904b2308404b80f72376327c2888022823700cc68c8d4718e239dc65f80e704b20fc402387192796078c0e48c971a86502c61840fb835e349463e8cd101ce05740d48ca503c6070c8b2409b80020034010809b00c502b61c98c6e8137026c09981a9035e322c66e8cb90256039c6b487f281370e4c0b480e500663494695822f009602b470c8d22812b0e4c692406f811a012428485070a0a372408894a88043018c07d806f023600845ff8095181500860d7809b0042058c27980951a85058e27f8d751846360a04dc0211ade35ec1cd92971b2100860d78033004235ec69b8c7719920fc473b804701ca0522010c03302c6331c6338cd1197e00841cd8047025608bc3f880dd03c6309464593c72182026c162952a82c7058c104830d1ade31f4023839b17c603940b183f5006602ac61f93c700b21254216842727760b0c04d82328157039404581c903f21d7c8a780ab082654f2186c0e500660a941cd830d18e20cd4618808b03924d5219acbdd07364f1c02c8495085a109c9dd82c30136325a186c0ad092a4f1a152cd3518ea011c117420981ca00cc104816303820c341528be318fa18a40e48c3e861b07045ee8c710c52072461842a5845e02b4023849523e231d2104c0e502c607e4104875d0ec2078c3cb8c7d025631c2119cc97194a08be1f881488413058c0fc87610f2e06a464b812b1949046e03780fb182a35cc6a38d7f035e046a0f1c0470066142428381e28237))) (q (q (ReplayFast.packedGroup 6 0x5dc38780ff010102362ed82ae811738844d740818d420c8a039c08100e61e92040cb530e1e01ee280846308c2014203cc6cb00e716142c3822080df0b34a8f406d8d2e11a48fb88270dd216542cc91e480d34b34246848b0eb21512033c26d2b32088405d83fb2b1d018e2a594210a8d018636b884c80bf16ec21b405981760be2010c689004101561b98072808f0e0c6f9404587ca126201ec27b041d00e63ce830a806f1b5c75f40338be61602016c65b1d79009636e829880430eec1bb94fa802f19346ed4013858a231a006c00d002e004c7bd4017801a036c80980211ca20784a0480168043404c031800c802f4a0c00b81bc801b00840068f07002e373c74e4021a01e003478380171d3a04240ad8047092a126c80281290e9a00849b880248043003478380171d3a04240ad81290ea21f2c3a687b7201e126c8029013092a35ac03684bf0d5e00b47bd80211fde529c12b824d07ee3f747dc90ab01de15fc160861a804301b412381790042405412c856b1fba03fc47184f51ffe402c3119010804305e40068f07002e3a74084815b078e0fdc80588df00f20082016c00d1e0e005c74e8109217a00340e58f06804339446f38e072021005e010900b002e13d48094021805a005c01c8f430042036c07980f91ca2379c8078033087e40148f88fff006e1d548a79396806f00e47a18021002e03cc728900f001a3c1c0b081cf24ed00ce0068f0702c20b5a010d00f07da0034783816100723d0c00b8175008e40440108de70066106c07493bd0e6a1cec8aa87290f72091c22a8023097212fc24d856b200a0fdc80a402da0260034783900f02c2125400b80211bce13d480583ed09721f0c8a7802d006d00e60d08016806f06847a1402d811a13d480593c1202100860d68017a026005c6f390111ef6004c0068f0702ba403c280802128163d0c0e193bb0e66125424d841d200a00968f88ffe804300347838f7b02ba39446d6808b26a9005e00b8f7b002600349c18f06802f069c7a1401381da402c6b580eb01ca037c7ee8de71ca200e49ae842908620b0a006d013008a00340098de701d20182009c00d002e004c8024017808a05c40ef93cd27be394401680e30079004e00b8fff008a004c7f78025035a3d0c74e900f202205b44a98060802f01140ef80131fde009400681ad1e863a74085900f002e3f7496387510f9605c427a900b01c64ffc728901507f62e7200bce9d00aa019c3f08e5102624f12006d00f008a00346f381ad004a3d0c74e810b00263fbc0b68017200a012c1f2872b04ae094c7ee82971f49005e0128f430216011407c80131fde05b40b893cd002e1294395824704b633ac80a400d80263fbc807816d004a3d0c022817103be016480284a7002e4f7c363802d020e3a7494b900b001a105c7ff803700421caa02cc01300be009402c8f4280bf00947a1808d00263fbc022817104ae096c0108fdd202a017c03a900a80b3403c0198fef04620202012c013008a40fc0d08495094e40140d18de7121e394404580dd201e0f940258e9d006a3fbc0b284f50a86402c010805e80270cbc7dc80251ca2004c7a181d3057e011403180590e0a379c0d68e9d01861d1c963900e80c7038c030c4f52015016602281df1ad630343468171049e40546f593ae8027009472884a5008a077c6b58c0d0d1a05c481f81a10346129c197900f1d3a379c8028fb902ce0f940098247049e0d6c35f9014802703745fe872b0ede004c3d14025808a077c02c9339004a4f1202fc94b1ffd0166022890f03be35ac606868d02e24a0c0de85d729ba0c7a022c0591ef6403c0b5804502de50fc9c781e91e86394425d82bf1f720cbc63d40459ef601640228e9d18f62e947a1810b038e42f2010cfef04a600847d24059a01e129c80283e51ef61254022805902aa44fc0e692831ca101660df900f094e401424a8f7b1ad631ec02c8de702aa30342438fff20220e6420e876280b33dec0228495201e129c80283e5034e3d0c0e3913e808b039406f8de727a2394200bc3ed002e00f694b900a8073024c07880d5007a176c02c9005007200241518fa504a203c4941847d0382017c7ff403d84f200e400480f11ad60aa494181c1007a3ffc02290152442096402c900500bf403c0ff8f7b01d605ac03d4045838200e400483fd04d207b43098f7b02b203ac1c981f91fde1d7c0bb81730cbe3a740978f06807b0fe423e92211e16148c9d4403981e20a5c7d2935d0a7a0acc17482c5202a11f402c8fb91ffe4014103937525224b9a010cfef1ad6093412b825b1f723f740109014806f012c8f890048043550465b828a802f0f941f5900507363ffa006c45325350006006800100c6008400b8045006e05bc03a80391a322f6c0e44039806e00e45ff81d702de00f461880f700e209a46748095023500f607385090a0a022c05487350ed21dcc01e8ce900de01a4681403d8a12140c0304039878e058a01bc3fd0a12141c2818097008e00dc01c803d035207ec1e38c8b01ee2fc404681e30222309401987170eca1d049cd8cb500de0184658403d80721424282850317fe32fc0808175007a01c4681824704d233a410b87650ede078c1168c9705660ae40ec8c30807300e468c8cbf02ea01d201cc177078e01d465c4037812e0ff40478039006e017c1508d1880bf) (ReplayFast.packedGroup 6 0x5e38387030e12440c03284f309ee1be4002801909c2139435386db002e27c459e8b0f015a0264580943f0435005e35386db002e2c5c5908365015a2bf200bc6a70db6005c58c8aaf160a4af4056882f04560d4a00bc5690d4e1b6c86980ad105e1fb400b8b0706ca2bca00bc6db0d4e02b42b480c90162046400b8aff2a620ca2064c2dd0bde36bc056844906fe278200cc4e10d4e1b6c6d5801880a727bc4f889ed13ca12744f1401989ca138400c80530d4e1b6c08d80c901ca048c245943f0276365419d412392663c24a3883be81930064499874f11d603248fe83be8193444ca1f88eb065202149ab83b70fde0cdc15981190452278457e8b0101920d4c6e58af28237138449984e50d4e048c07288eb076e046a091cb4f23dd046e8f893190a89014e270893309ca1a9c36d81a92226122c6d58821074e47c46eb822900a6123433680e5077e179c06e82d323de0b6c194833b0686048ca26811b1679048e3808b23161a2cb458c87af13dd046e11a880f05be2caa072c07f01064e3c7664053917a24cc36d812300a623a45d791fd18f24c641df94eb297d0066659811f0452001c09f870113da2cf458b8b211616229c24591c11b9647c457e8329260e0edc8f7400589c213dc03286a722061b6c072806506f604b40bd811b09c21be427286a722061c2438187070db615a46d5812f105e1f9400283790262285c50a886d140a00644de8017142504c609788270f9a20b43f1813114421f9c38f944882634cf42d28599080a1e244e8412fa312434c514411b89c2139438187071432288c51f8a0b023627743498469080a168c99e412d825a0dec27284f709e6019435391030e121c0c38386db025e286451f8a3b1416277434980ad1402521421580171ba904be1bd8065025a138437c84e509ee13cc35387090e0e1b6c2b480ad0132049c0978a21142e46fc4ff412f89c21394097813120d62854435886d140a0064417899f142502660dc8099036d04c6097906b238220b44e987e70efe4582097c9fd139e3894869412d89ee563208dc7090e06001c51d40e58d1a0dcc09f8410813306cc04c848a81932d6c5348b4906a6005c24e8b56815b36248fe80bb086a102c20380ac802f508c82e80170d120c1a032c70900ca03240bd80e5220607fc86786a72b5213a42c5957d0236111c096812f162e0de453e412f8bd204bc1bc832902222c2a097ca7302222a5a096ca8706f22c8208dc4e909f90196064817b03fe433c274858b0bd21a9cad487030e0e1c24072910300ca55f427e84470a3e046c096811106520de454d412d95160de4592411b94ee0de4587406582f607fc86784e90b1617a435395a92afa13f422380650236155c00e411b8cde0ca41bc801d150a29ec54791bf001e29aa032c12d00ca046c194837915310196544856900c904b6586837914e9046e0888b1906f229fa088c4050792213c99e401d8b960072064c1ff219e13a42c585e90b721a9cad490dd0e061c1c38480e5220607c40f7949b017a1d2c0a0814d036e049c09f80c905b60aac108811109fa111c8d182dd0162046c1a591b315122a6453f92bd05ea1b3a08dc11b0b9615a4868882f105a1fec3bf860d2646155c524411b949e2a0454d94b10ce60d243498557264d044610891030e121c0c3838701022219cc1a483150f021dfc3f6882d02363abc1bc8b3c82374624098822306b6006a064c7090e0e0394274858b21ba07fc0f8874b220606ec35395a9219e526c0f781b7027e04b4093814d017a17a408d80c922024afc14a90a906725614179812f0e0204c433981331c464622099d1030e121c0c59e8379154104be88187090e061c1c27e84471b6a25cc292880921be3abc1bc8b0f0652206458d40c983fe13a40f8874b0b1607bc0db813f029a16e486e870705562594274858b0b721c0c88181ff03e21d2c38486a72b52433ca4d81ef02a206dc09f90dd0556084438380e5017a046c0968127029a17a419c82f3060204bc01880c909fa111c47583a707f24e8423e8023132e04cc3c28db5029504ce380867306261e043bf87e5105a04c48c48bb50a3904c65958379152104be014909109f904b62dc825d26e60aaa08dc14103fe1c2438184e922061c1c1a5811109fa111c08d812b86520de4524411b901e1bec1cb8aca82232b3c5638ad715c6292c34987bc821317c42f78a4682031a9c766409981320a4a07dc32f003503e634e854881e3097c2aa40b381660922077c609257d03b634683170cd503ae2bb808300fe181476283a9079e08fc01840c193da030458540e9a8560c12072c4e925ad038e51483490cde4af441687e3295a289c0718a2f25ae20cc390882f0ff6172c43988750d5e005c4e082dd29d246ac1ca83ef0ad603b427293cb14221a4c61340178d461b6c82e82430d0e197419b801729263bb49ef40e386fa0e044f488491381037e1b481ab06c503768fe80bb130d0016441800510e5030e1e9849f20ba0a0414283031a8102b60c68f08815711cc77840a98d3a463204dc4df265250bc02e81a1079613f204bc3af017d02569008c2a8127142ca7189f2811f3e8c7f6408b87661242040c67f0d9101e627b807900f71c3c2dd807b01021afc2bd82e081031c3c045807b8e1e01ec0bb870f0102163c0d781ad03e6123ca7940818cfe)) (q (ReplayFast.packedGroup 6 0x52b489c8ba2830f075c0858ba7257a20b43bf882f0ff61f94593809104e62a3413a82770b3e166c13882f50cee25a44b5828522722e8c0c38b872682119c236846b0cfe1c4c3b2848d0912049c1d3831306224be41a28216830f2c9c0488273151a0dec1b88a2482172c9c0488273151a166c13881d70cee176c174818721a220bc3f69535021608a4a6b84c905522dd40d9871d18862e1a0c3cb27012209cc5468bab03ae166c9c8882d0efe4c8c10884c905d209c42ed82a9036206ac33b834905ea0c4409386010131024659381d701221e044178379257a2a345d3818717564c8c835821105c22d720c3c1d7257a2e9c085882323122e82085c6a12a6a0c24ac490be81232c9c17a81d70cee0a143fd82f904220c045d385cb257a1e2441688270efe332c1898379068e042c546837b04f20b645d193eb0122061a180c7ed03ae0c241bc8a8d06f6180417495352276289411494d7217e03342828b750bea326438e8b5d170e0c045d595730d225412180c3b90cfa15ec0a942f98ff62c9c1bc8a8d04f20be45d382d91746141418042d983ae172c16c91388603075c95e88270b9609e433b82850bd64fac1ff8b7519322d7405d83d105b636bc223843885f32a340eb84c92a6a02eca6b8b7516ba14142fa8c9885c302ec26442d98bde2dd20e7cf531e56073c736410782f6067c26581070c86192442842d78bde1f943fd85190c1a52ac108844705b60372021c5e7017610ec21a8043007a032a162c02700560bea161d0890b790b0684484d4857f42245cc414ba112052a15cd08922a1084e84482128563422459742a5a11225ca151d0892a6d0a868448b5e85334224a3b4297a1123242149d089171d0a2e84491a2850b42248cf4263a112221212fd08911050486844812084b742244d84259a1122ef2129d0891359093e8448a4e849b4224587424ba1122daa124d0891595090684489c8846f42245bf4235a1122d02119d089163508c68448aba845f42245d4422da112288a115d0891649088e8448a42843742244f84219a11228d2107d089154908368448bd08417422451d4209a1122d12103d089179107c68448b9483df42245bd41eda1122a820f3d0891705078e8448b6883c342245e741dfa1122cf20ecd08916e5075e8448bac839b42245e041cba1122bc20e4d08913b9071e8448ad2838b422457341a7a11228020cbd089160105ae8448a2c82c7422456f4151a1122e22051c0e722b9000e00186bd1dba06a40ad406b860202fa001c00502b61af48fa84750dba1ae440686c11dba527c70a927d23e205dc0e280a30d5e06840d3815118120ec41aa832b09e6014407c835100d6000c0cb80f5038e32140b18045218a05ac0b08ed4838f3f647ed8f9f1fae3bbc12a8324832f14d40234151832e05420e2c6c102b6065c0e38319038a34b20e3c6b9101907161da818c83870fbc1f88e548373200c01f403d860200f2047c08f1d2d066647784148143187c31380a0831746ec9308500830b502cacf850082f3079c16c4175a112137c3bc836b01360fcc090855282db0df40b4c33f13c105965d3800715b504a608581850251058e7ec83911eed02be95f80ae82bf099495740938b8616dc207840d29ee063475984830cd5011e0238092819f033c4ef837b157902668a4809880df17f4011857500dd05761c1837b1685056e5e5830306020ac20a9c051162905460c68bca829315342a88eda828b1ab4584414186fa0e040584085810a01f423240e3a8462ba2032d32909be038c03240158d2e0052097c54d0aae04c2067c37d025d02960c580cf014904ce1a48e4282633b6c058412f87062732096c3831dd1048600287108233046c304812102324452091c3730019048608f89ef02320df4520411f86de003208cc1190237422451f4119800a182408c8501088e28242b485ef1b5e0b7408f4119823628242728a17023228843048569237e27fc003834b000a080495e800d105e06bc0d887ed091606648f883b7145647bcac18a328237001427f8005023649144f78379023f48fc4e3411b834a003208cc00509c247fc5199123285e285c50483dd2241039624581bf085e212a071c669060204840a940e18c0e489c3d940b381c21dea032c6ad1e21005e0c5948a800b019488187090e061c1c002801701c602cc0728b41000e12bc55d83c10ce60d242be40e5a206001407187070e1201940599487016215a400385f105ba434c6d78833088e1c8427e81f506fe0e5429689ee8167521c05980b081c71c240328005290e37d400b800500ca440c38487030e0e0de436d8743290e038c1a58a4f0cde12bc86983c1105e1fb476f92d71491038ea4382f501ca4af433b882f105a1f943bf837b138e11cc1a48311024e01742458ccf074e177407140e5a90e51fa00bc005290e019488187090e061c1c00b80e51bea0de408c947f257a19dc41687e306f6271c1a494ad25ae270a08cc37b1369039600b8005290e019438480071be903260438a2881670dfc4f6405386fe02c200bc7070e061c248818065000a521c00b80b080331ebc2a6913d0469005e96b832906fe014a002c06522061c24381870709e613dc27286f909c2001400c80171966047c1148cb3000e04fc23c89ed167a2c5c5908b0b036e122c1b28dcb23e22bf419482410165) (ReplayFast.packedGroup 6 0xc0d385cd0802112401c80c92a0e005441e87a70f5a1fec1ec80bd99a605ac34482dd073e17846e3403983a2009400181a70892173411184210c1246e400a9587107a086434e899f0c0a0a62001c007004a088c21081d1039200e48dc883d0fda000c10c898f2b06153489e816a800746e441e87fb0fca20ec33f86970d3a43c40b580bd0a9a000c1168469080a38c4421817b0716086a05ec6790b92145c28c94690cb20e9c108824105b6122447580b5291200fa01cc1c90826108434b86d304c6182406486732a0e20f441d87e50ff6003c0b585c90ac2311493480392a8e196428c83eb096e11ac225825112b100960e885ef0c12009405e81f1000e0734a8788391052085406485cb2071085687892bd231227520e6c52f06fa27941c081cc83e302f401281f11426003c5088ec1231107c605e802503a246e441e87fb03e244f41de854d1dd6111c8a141f1817a07448dc88391052462408ec5cb000e12d44ea40bd817a047401241ed83a255145128405143644f42a684f1077a28dc23d84470ac6122a05ec9f3000e277c50d802503a202f4512800713be172c25a882d0da20bd433b8469268228dc3bf882f042a28bc1bc82d7298a272a05ec5cb096a20bc3f684752a8a41fc517817b2b06087c51b90a1139500960e885ef0c1207b40f887dd1406001c4ef8677237e2894a4c802512ee0e9c2a6821c804b074400389df0cee46fc51284010b9617bc4f984b505ea20bc41387a70f5a1fec84783590c220b6c2218441017a25f41e48361146e0aec0bd89cb0c0a0092122c5cb084a1f2210ed549145e158471580c883f7273c41a89d283e307b40e891b9107a20e4414800703e21124ac392bd13ae1fec533854d0f5a264c1e080070b9618249c88b1f01923b144da41f1800e4af44e741ed83a2286c1a9883503da283a0f7c449080220bc41387a70f5a1fec83393ef08460f644c9911f226a0aec65d87451bb107b61be949913c9074688181d1003228320e8c37d13c507364de88491425070e1f883eb05bd06ae621867f23d611cc36083fb03f60874280845d0961065e2ed813f0d1a0b3490180550789062e0d6891682d304fc23b847905f600fa08ec007060904664f580d2822337ec7c941018d321632072d103163203941be8b9a81cb00140729093142d0396881837b1631032608c87008033001491f801880fb40dc85d9052803300148498005283e006403e8a392206040200cd10300fa00145688289023a00644e28a31140e28544f685fb0a0a039413989d901921ea43f485aa819310142fd86d50ffe173c064401980fa00645398385161500660b4800505122b4403e811d0bf60e141948b1702221ebc26c854d011200649178700823b082c0f781f103da07340ef84051c6a46dcad5411181620ca40608b0b11422c5a080cb21143e0e1454340fd943e13644fe40e58cee0bd4299407d800a424c881800503160474568810100fa0394101820103624afc17892d1052a0b1c14e826d1b7e10f429486a7032d01f6080807d000a0a2428080fd036e040c95f943f06ea040c929856482030014004807d08a2044203ec07d03460402088c11d000a2b4414480e506e60b7414c80b1137a270c4df89b50b961a642694101800a01f410181a501c2491a07ec00501fa14040d8800c81fb03f46db80e50366122a072c005001901f60028501038603940028ad10512140427f84e90316138408e9103117a22ac223817b022201f40d5824502024924923925303a109160e1911283a316e42d4800509fe13a40c58ed7056d01f603e8103048a0ada080c005051213fc27084e9023a2b444558501088e05ec088800505ba0dcc004925325a20402088c9bd138626fc08889ba838700140d4800c823b0704002818b023a3a0466f8005258a0a245d2924924a6113208ec005248e080c08e81a50346038208ec005023a00320cbc68d0caa070a08ec005051207040c581d10db61a9c08e868d0caa08041019103248e06c40cb81c3a57e4b4416391010671065e00285b90b520aac12e82b702d30dec05840e181c22972022c93f0386011481d410d96523e5a044c04f160605b4a978af704ee065c0278b03042e2bfc4f081290112043455541298d1e20b441d91f9272104363bf87e3006502260278b03032e0dcc0438af92afa07fc8c48353152641f2019c04f1606065c10b8aff0cde1a3c1a4957f20d215341f88089006618f2044c04f1606065c10b8aff0cde1a3c0b48afd0b2a16642e786f515f220e434493f9092644141088315061e049c086816726fe0f1499e8089025109de027833e842f085c0b4c16904ee0aa6abe835284ef013c5818697032e001c55586770b6505a60b4804f809e2bfc0c38353032e2afc57e86a704ee2bcc301849d065109de00286fc809f0014027821780e62bf20c3c005051105960029092809f1a6c33f9199245e09bc91f860901620b740049555257e013c280412381fe4b42001c6c900061b0a085d549132e550c1dd813b004502460eb809115b6042c0918bab05ee54cc09f8b870d2605945d09189105a1f8c31085671746153435593e323e248120b2c091010e2b6a091c1230e1e042a091c09102462b6a085c1650123440c0eb8677164e0244138859b0b3e09cc546810b174e4af4417882d0ff61f8c0c38bab0692)))) (q (q (q (ReplayFast.packedGroup 6 0x39e435b40bd80e601b402085d300ad026604c80bd0402080c00681b1035e03f488d81070bfe180450183811371041e03989ff0082015c2e385cf0c6a0ddc4fc40fd8b6e383ca96878b08c20ddc5a340bd801a06bc039804109b2413c26c84032496209c3e68eb7021e20bc3d3956b234e4dfa04cc073008200340d780bd0132136492584031d6e20bc41387a70f9a043c00c806d209e55ac8e0937e817b003422d80ff040206c488d958f066639fa04cc00d00e627fc0d782db03ea080404c88330e420e541a489cf00320db40b68a028133462416689f90776122a036c069148203940368a211dc220e44149189145655144ff85d321a219dc045c087069501b603684d913fe564c51585cf011501a605c809b144229040e8883513fe0df41c089ef0322271a02bc08b03a200649c8882d104e20cc3e690670e42541c3f1877f0cde1abc50d953328c6277c05e8057145e1a2490981270622447417a89f280af280c26c953313be1abca3184730cde144c69c8a370bfa1aa4a9380990d6a15349f1806900ae049c09d83150a2a08941ad8ff0813317f44ef84c10c8619142938311044a05ec0938221013102f650d953313be1abca31866f03a2101426085d908b6564ca918a2f1a7228dc2fe9527017a19141888225024e08840c78107013102f62ec95230cde1adc35a81c30a9a18dc16d9133072a44fc05d882a8117074400c849508d201cc05e93910d264704417882d104e1fb483394f51406564c51795ad146e063c4f983791086272c4ef905d28461a3409f83a1011502f600c8a410d2e20d42fb89ff0c7a564c33a8a2a8167173c2e98a03145e472caaf81ec81371de404d404183a2010405e80b301fa0474a0f8a2481fb03f408ec5f70ba640e207ed49907c227cc36e83791dce272a059c0bd08260104116809b0bb603f42fe84210032088c0e891b9107a1eb441c85f708021b743698413095a04740b585030ba21ffc13885c5081a4ea41ea80b30c6618e46f49047099a26040c585008167006411185f70da6140c8dc8839080217443ff883b0fc620f43d6825f04c6111c220844307860664338868f0c1215343178e370d66002412b84b7056a02ca0ccc0c727c5047600c82230bee4c842b7844708820f04a8140fd8842006411181d1237220f43f687ad107217dc20086dd0da60864282898f2b0e0f242a8871d0a9a111c222816b178a39fc2ea85c50d123b2430090310482106415e40bd808202f40d3822d0bb2116c204877908fe1b7421081d101fa55140b540fd8032088c8dc883d0fda56b410c85fd051e1e2a05ec0bd13ee566422d8c1301fa4cec3c5826d07f6088207ec45b188102f605e80fd0bb2066422d840908fe10cc1d3800d0536116c31d854d05be472451740fd817a0f8450140bd8de65394006836f02d9010608d8a21008227fc0cc845b08121de45208ee1107220a48c491c91455010651083e1001a290408d85d303a215742fb811b06da52bc1a58ed327d100560c380410cda19fc34480c90242154c00e80150542434441788270ff6419c05e8a0319a628ba05ed507019101060c38065003a54cc909812700ca061c00a8041015754cc0c387dd017a280a00ac1a70156112400a404183f601041a48039019102ae0e88187034e1124000404183f619dc95e882d104e1dfc83383110c8a53d201cc1d10172061c33f80650156007400087dd089205b200ec20b143e03f43208a3c800307442398001135e07d401c8177003a0dac27e83f306aa032a00ec0010072010433f91eb003a43041308687008d00760038001007201044c184f30cfe47ac1d380650bde1a7c87980ab065e303400e94131a1e35e42988391019e36d410c404188e626bc0bb81f50cfe47ac24a86c104de01040d58501019603dc6cb8c470636128c1f28d8480731a7c33f86c90a9a47ac1d38065000e02ac00ec5ef003a25dc16f89df03f6472c4ea401d8072088a000c1d100060074000822304c200e61be821a8003000c0e8801d0b96000401c811d105e20f4895863f21a104762e581d10cfe01948f585ef0f5a1fec308860d05b6153416e811d0782430422084050d0e26fa08ec67f162a260c34f8bf721e613cc27b860b181900e62e5867f00ca0a148f583a70d3e17bc5018a25239610145178675231220bc3f287ad0ff6200428b92f90882110c30882b50a9a28dc1e091f31395000600e867f00ca001c0008039017b02f433b89de807314ac01c40018b9619fc8f583a71886049c34f85ef0f4e1eb43fd835907b2264c308860d12fa0f042a68b1519322fdc8798c0d00022f8201cc9d30cee20bc869401d8bde18240648015003a047426c81c90072541a0e4c0070cde02f44ef8a250d1252649948a2f13e605ec2b092bd05ea1a0a08ec01d0c12032400a866f0b961254375882f03de1fec05e8cd30d1228ba05ed1eb00ca0e9c51293f521f22a7a01cc609019220e4414906a803b182406480150b9611cc2f7801d00721a248e58a032a0e20f43d687fb0c1a15342ab89fb2426019435489f7080a110409d81350782504c49b85450b6a3bda01cca2f2a0e20e4414811c803b158400e40158c1203242f782232a0e20f43fd8015034e472ca48816a802b182406482232a0e20f43fd87ad0f4e17bc20083d9017a447a001c1d10bde182401282230842) (ReplayFast.packedGroup 6 0x72042c609010901ce039801c80f701ec00e407980f20072189c609290103b6076801c861b1e9400e408d811a0072185cbc500390086010801c80cf019c00e4303895a0072180d4f900390bee304856885f3539400e42f186ce007205cc0b900390bbe304955685db449c00e42eb9a0a0072174c6670039017e02f801c829718240a542e1a7c6007216cc92b00390b36747801c85930ddc00e42c18c52007215ece8500390aee74f801c856f1e3c00e42b59d060072150ce0f00390a7689b801c8537187400e4299aa3e0072147c2cd00390a26304953c84ef18241a742738c123672112c225003909be420801c84db2aa400e4263891e0072130d527003907ce0f9801c84bf182485a425da44200720fec1fd0039095eab9801c84a3566400e4243a63e0072120d55d003908b6a9a801c845348f400e42238c12509a10fc6090cb90876785801c84334cec00e409d813a007210bc60924a5085689d801c841718242c841fb8ade0072090c609024107e62ba801c83eb15cc00e41f18e1e00720f7c62d003907b6315801c83c3186400e41df8c2e00720eec601003907362ed801c8393176400e41c38baa00720d8c587003906ae2c2801c834f0bbc00e419985d200720c8c6310039063e22d801c82fb18242c941718c1216220b4c46300390556176801c8293116400e412388c2007208fc6370039046e319801c823318ec00e41058cde19dc1a540c982464b440818500812b50bc04a407980f203b2009c013019103ce1b9816881e30dcc09c40ed8e1e1402066c66f05810086041802081831a5c765400b80163a6a036c2ff05d5016e6f48104809f17cc6bb404b829202c200ec0cd01da00748818ab6803b03b400e81c100da012c02d8005030e440c58b8365009e003c2f380bb16562c2c8c48405105e209c3d687cd247e4cf4058817d0182548490c83e3088e4934a9180d91b65016e02d80ed167e03c4838804b0cee150403640f180b60c145b240ed86f60072066c13f06e600348e6812080b70e0c00ec01d21ce016a00ec01d1616033400e837d16f903360b2805b83a2007603684c100b6006451e801d031e13aa02dc0ed023213a402d956701e2066c0668b3e81e3066c078405baace012c2b4811b00b62d94006836f015f0df4044405baace012c2b4811b0e02003c02d9507107220a4079405b80da012c5cb80af0de203a423486930a062cfc00688c500b503ce07480f2823701b402588352ba1046607680fb83fe13fa076c0ed0242066c076800500da13040c7801c81db001407689ed06fa28f2076c0ed024255f4078c06d009620d407d8839105203c207dc5f721f60df458b40f181e2003c079c04b23120df459540f186fa085a076c005167e0484abe80cd81da209c3e6882f00da012c5cb91a7015e140c2e78ccd019a2a8a076c06d00964624ac880ae819b01b45cb840500961f348d3933d015e2d942e7867523120e74416942306be2f0a057cb65001e2eda036c06d02ea01b4abe8a1f00da02bc1bd8b20815f0984090811e80db01b45c2804b015e209c8c48b9f001e2d642e9906b21a21c0433b8ad70d0204fc1938523091502be8338019174e46e45b8406daa5e28e4a4c84eb167e0dec51e405b86e62baa025d10303be012c1be816503c1012e0ef837b04150126268819e8037100c2028b4a802701b408d400b8092002c19780490096004c02d92610035016e024804b0026006cacf80190486498c0cc837b0321012e024800b065e02bc0ee804b071e006c6a2805a8097012c1c78ff2815f002c0ee8cdb00963dfc02480fb00b703d407885db07550126005805b00920774930404980b60124689800b1eba0e3c1c88fb31f963edc7d7817301ea09ac05780d5013e39c202dc04900963eec079800b00b607747ae80cd1a2603b408c838f07223ecc7e58faf02e61fd4a6e82c90a8e1af47678f1482330124005838f07223ecc7e58faf0d725372076c0490016016c0ee8f5d01da0e3c1988fb281db03cc024800b00b607747ae80cd00963eec689838f07223ecc7db8faf02e61fd407682c90a8e3b3a079c00b02aa016e024800b00b601246898f5d07223edc7d78de91bbe16bc5d7405b80b603ccacf81711e7e046424a8fc51f6e06bc9c08e8683330124025888d0a6e21e20c8c04900960ca429b88f4831739b40ea8f2a82db0ae40588381041105ae00c8222823b1aac2a2410fa97603f2083c35d020e05745204107811607fcab280e52a5e2eac10686d11702041c33a856917761804087923d2b262f1c5b384d90d89041e5c0952f175611a40ff820d01161b448df8b670a0256642238701000e17bc869834b1b5e20b417a827905b64d04a2c8bc6811705b40458121023a043c1068107168612d441787ed02d505b61068bbb2312041c5a1882f0fda0474090816b85d209e41bd953528b229041148bc72afa2e0438e80e4823b041c553410f841a174c2e78b672b262eea083d0b901fb03f4a4c809081fb0bfc1a5820d20ea063c0bd8eb516cd02f62e1951c81670014059939080670264ad0931f017a01a404c8073008203f47c5845b03a2280ca8395331076273c3bf87e306fa00341b7803281fb4c7c034866f017a125404c8073008256644318a0303a21a3c20295070bee20f441d87ad0fc623fc2208443184e07e43b0893b0d66)) (q (ReplayFast.packedGroup 6 0x18141558227255e08446eb802f004e00ac62e854701d6153401f83a71cf6146c3ce880900861b6c17e86650395010e72f83d4807f02ec2d68e5f00c500ce00a803b000a0144034867f001e02ec2f380331bae00fc21d91eb198900fe108867f074e39ec127803f00861534a3280f90b6a397c8f840438b92146c9819468807f4abc18c8578806719fc05d8dbd07a2359c05a83b30b820f5c01f85a6802b00ec028867f017600546de83d11ace02d41d985c107ae00fc2ce40158076014433f800f0176179c00a8033087616b42058407031a19ac23c86c906ae010a019c3a7000a0a440078dd7042201a42e480bb1cf6071401985eb0a361e74404860d28d2111c15192cb05a10056134827704e6005403883fd086900ee3508050800b014435080510cfe016400780bb000a16d43d98ce5259609940af83b702063c240118201037d00162f3800508ea41fc9008193007500160288305000a024c558837d15b5024e182805100d20014027867501262af4556840507062bd400085b3104e50ec32187cd2af5024e034867500a2001433f805905b6003c1be8acd0bde0de41bd87d51b5e29440008271088e53b40ff943b217e05e427e404f809e08c202cc0bb1b16016413d827f00df04d41e240058cfe003c05d869b00de0014153885904ce1b22037c06f073a1a6c36d83050cfe02ec2f380ff01c2024c0de8edd15f6076cabc4093817603fc36d800f0bce04ec09a83d7055e09940af80231e12115c21a406f873a1a6c36d83050cfe003c05d85e70376045c02c83d7055e49fc0af8027101a05940cf4069801e0c140344051801e0c14028806995660df402bc01915c101460288121001901462e4834b0ac2003c06683050176179c090805123c214641d38211087610d495c8dbd07fe111c14582db283a149440388051052419c8688231049206d4151923f052e53d40e540518b9215843ce8809105a43441189469054648fc027c37d0395012e85f8312808309e482e86870a7e21f448192e8807319bc3398230806707142a78162804b0734181806e803f399c0ea8f22803b3c140ea8e4e802b09a4866401383a639b2002c5e701760ab48bf4001a2060054000801313e6007c4f7816b048600144f2801d238200cc044401382d6004c00089cd003e27bc09487e310ce153401288391052462483589e9227a0222012c381226a04c200fc073002b440c0b580130002273495e882d0fc600544f7801f2afe04bc1c0801913e5007e000868f0d2627cc0c389e4802b000400a89f307020004058801513e6004c4e68279003e0004058801513e617b40b58013139a4af441787fb0b9644e4194401f82d63b0495e4015800a48fc058804107d1004e0039533000242e44f28001217201cc4f7801313e605ac00a89e70a1a0744194804f131e50b44f4401585ee000485c801313e601cc4f7868f02d647040948089027e1f8c18e89e90b9e159ca7e804a8027004c85c800102d601cc00289ef00ae0072009d0b9000205ac2e785d313d241e40444003aa8249c49e4400180720264049800106120dcc09c8003096613c47828143027e3a62001c2f70d1a00e40a240018132024c000800301660df4512816b13be19dc8df8a1b0ba602ac02b8068800705ac04c80b30ba6024c028807300260df402b8a24800302640b580bb001e000421a801f074e029c2a682df06fa28ba000c099002a111c0c781210002000a00fc2870176179c01c8099012605ac96d9523086a06340a28147004a08940aa80730f62029c2f3801f2a4647f4203818d017610d401c809901260adc0aa8147828a0edc2788127844213f2053c01f01320d740288315008d014604b8014803f00540c7845708ba0484028801e8073026400a816b0c9e16fc33081270072122405384d901660edc8fe818f08ba04840a9800281670df450140a78cc2193c2468d611b1e06a455a81b31952335ca6a8c108073049c04c854d06fa00e450d86610c9e05ac24483a705be28bc1de8365140500e61be8015024e1704327809902d600e48f581ef00d202cc87c854d02d60e9c16f8a2f2396148c50180a7060100e604c837d0a9a193c00a816b024200e48f583a5074e0b7c51741278126026408fc37d012102660028014812f19fc090401580320df40b5800d0126289400a84d914060dcc4ef81d10cee025c2e592bd004a20bc8e58a2f05ae15342b089830025025e0b580338132094200ac093144a2224446816b001a366c1b989df012e0bd490f8a1b104e1f3484784c7030606040e891470066005423785cb0506104c05d82751bfa1c5c0a3409782d6277c90f88270f9a55b40e8409386ba006402380190126000c26f809681270c6c17c811f05ea05ac33b807300260d241be8a0320d620b41bc877f13960c440cc8127259a024a08fc11f06364bec1be89de823f001c51c835d019d024e13c86dd043a077414e81cd05d6047c9418ca7012632bc180421b873643ca0b5c16b06fa440c10d431f878a00fc09a8497091103260ff956709ce04840c784fc80831824064401d80820072055c6090155026e04d801c802b182400a405780ae007204cc099003902ce059801c806700cc00e406980d2007218ed5930039038630480e0832f065c00e431b87c2007218bc6092b810286050801c862b370c00e406f80de) (ReplayFast.packedGroup 6 0x20e00c82b3005a01d6873816c805b001c04a90d3105e1fec03a85ef0b9600b4041809f010d020e869882720ce439c89a8c8c805b0254869882d105e1fec03a85ef02ca172c0418daf223e183c223802f01d202ec2f3800f086a0bf496d9523074e0ecc1db809728c206340518bbb176219fc3508e5f0cd600b45c540a3801e51842a6854f1cf6318c19482110cfe0de48718b37153a0d5c1654097812a434c03a85ef0b9620bc3fd860f1b5e447c01780bb088e10d4965854d023a55f48f84083aa5e0594048808309b200bc00780bb01d20b7416d809700ea101404a90d3105e1eb42f781ff2afa028c13c90e3217e0b44167946f2595028e20290d3104e1f34416877f01622a0c54a82f5267a1f540bd82711b1256bc871409f84f244e2041c2dd00ea0254a9781650122434c41387cd105e1fec2f785cb2ada020c017800f2afa2a0c5c5827905ae153c89c8b90810754bc0b2809100ea02548698405105e1eb43d385ef0b96070422480828137559c5fb8120812f01d404a952f02ca0244002802f09b246fc1228ad5074e559c04b91ea81330e94017409580ea02540b280070cee19b404c8005005d02662e584d9106a1ba441788270f4e1f343e4956d074e47ac56a40958cee0594a978091000e0bec1be819b156101d6a97816500ea024404390eb01130df45834087a1ce050203ac089010e059404a882d000e2b3433b86d121d62c4417a957d16da11a49a0807516ed025695e8007159902260438089013220e41b88094813320a495e837d089d0256a87809386fa2c12044d0eb010f439c0b2814114f205041bc81651621020e211839f0885017600c805d0572082202ec05d010300bc00c952f03ae020c0bd8371033a079c2018081132646dc99e4083aa5e075c20181ff04a6096ca4d819d03ce11a4224808113261eac3dd90df00ea081c34c958317de20646c3802d094209642a685590ab6058408580db21890196032800080bb0174000408187820f2482e820680bb006403240378802100c0ec402f805e017400c81e2805f00bc1bd80010552017400c8081000e2b0c95e837914da20b417a8677006e19fc1bd80012a5e2d74368849508d24d045bc8b62810301cc01bc35d003200dc19f8000806f0de400c805d14da0aa400c805d2a5e2d742348b670d26125401b807516c500de00c805d16ce19bc3688505010220740418ac305ea0d2469c80370c962d842a687830d1227d497140838032017417b813f0c42021c5b04081803201745b3866f0da220a440890d323120bcc17a819916c203145614079a0ba508c33f830680eb41748f888e70081017688180ae806b0dcc34681ff027e005c079848c805f440c0444013805e0b12005d1030402080c01281ff000201d409184f5013a0a3c123800900ba0f6c828800b206a0f9403c8ebb02ce00d46ff81a32506004c7a94035806a039c09b80a280f336840e68001287e06b40d081af039e0bc40fe882480bb017423981ad035e1ab425582f1054e4ec414c407583fe000400c82e90a1501c608290d080d7071c1e481c48057007427180010706009e00e84e300020064013949900560974285402ba932009c00e84e30002006427983150a15009e00e802700f206c4739813b0139009e00e84e300020064013810f02b9009e97d854d003a138c00084df00325264013802b00cb0dec104402b8d261b740158ac3159a2af48358379105e29443f6821d10321034071402b8a1e0cfa013c37b16390076035809b00ca07fc05f802b267201940ff80bf004e4f14000888f034a0072035c06500d604840ff80bf004e4f14000802b0402080c27d818b267242dc3bc825f265d01ae0358bca80cb01c435682e30dba02fc86b942f00ca01ac2e185b700ea397c27e8689265e49d4025943080eb026c038d52f00ea02fc01380710002036400a407580ea54bc05f802701a603dc27e4075817e50e4a978071032a00046e68295017a4492038d52f287e02fc015815701060252029c37b00a501a61fe820a80c30414373402383f207d40114059807a008a028c31501ad013e10081f30619011604f909080871ab423980830276053c245821b242900fe1c1800080770e0c019d0e70001005660f8624800b02ec028803b002a00141d3843511ce115c03a400580660c1403480050a9a0b7c027400580a2005402182e5007619fc364800506ae032a002c0150066001401d805100860b94173867f0d920a5418280690176179c21a92cb2a460bf41db803f0596013440f8c43078a25740db8a7102b213f41028045022a211c4b08059009d010e0218033002a0b6c18280690a9a0e8c8fe83ff17720182021c051073a0c1400a821701de00141468295007601a433f80bb0bce1b24135804d062e032c27e92cb2a460bf405684cf031a06a40f28043078a25741a08205012500ce0028015051a0b6c18280690bce00cc07781870212172404c860f100e20a48c4807080eb10d4245810300ea0dd404040998a9a153c4d3812a80c3172428182df0c1e08c412780611009024e10b80ef058e03fc06d86c9008a0cbc4b0817f00b201c61188379049d016673d82df04aa3062019c005002a014436d82950cfe181c779840b006600fe09a9439090100cea1c83c4802b005401d800500d21724028800f0176179c01982790472))) (q (q (ReplayFast.packedGroup 6 0x1cc002800303fe02cc01591030a7a00240f0802f0a9a13fca0592330032050433b91bf0096028a004c00301660c2400280090a7a05a40ff804503e603169d7844c808b00140f08005029a05a40e681ff03d64d7406a8045036e09fc2e281770cc50026002853d0012048c0ff849505b209e40a69459259e0e448ee4055800a063c280805509f502ce002818f000647f403382a08007000c00281f10a9a00bc01580390cee031434b91bf220602ca062c005005600e401781f10a9a022c025c6930a1d000e00281ef03da077c0f884950612037405d84350096000a059c37d0a1e2c8a057c4d9012102ae348850e814b00140e1854d0d6213b204bc0bb009e0a3a04ac0ab06f202ba042c66f1d5638dc40e8595265901f603a809b05e6510201cd103000a003c00381f100fa08c411a80390706020e007822b0002020c017803f000a100c00781dd033209e412694592a0e0ca441e8bb32afa08ca041c349000a063c007824d0bee38dc2a68081862a00fa03ec37d001d01e634880ac804f19bc713906a802f17dc2f98b6e801f0014003807901a2025c33980cd010a1a4c013807d08d2440c04182f50dae02cc007881d1022031428282290101003e00280d10166440c007802f0106009c03e8403019a021436b8469000e01e404b8673014a56ac00081ff0d120734349957f0a9a4b94294831f04fe005c1bc8295012a077416a40b3800e01e406880970ce603340428693004e01f4234910301060bd436b80b30a061cb440d83492afe0de43df854d012a1a1c04040d1800a01ca013c00505f2001401340cda206020cabe8040814b001417a87d120da02041bc822901290286002818f0392310408d405583fe027a00ac001002a0b4c7094035aafa46e45894013819a0292003d10301a20dcc09f8013000e07343468035091a45241e288a703720154050800a81a303c41b980070176013c0cb4019803205b200dc0190035022e00c808a819f006407e40cd8032041a048c0190121032e00c80ce808f006402340c780322a9a060c0190181031600c82b88187006437f40bf80320a1205ec01911a502d600c88d08167006412c40af80322c72056c019172102ae00c8a828153006456a40a780322c42052c0191685028e00c8baa813f0064278409b8032294204cc019170d025e00c820c812b00644c4408580320672041c0190411020600c820680fb00640eb40798032072a03bc019159901d600c8ae880df006455e406980322cc2032c0191715018e00c8a9480bb37740d28e0c807f021c01f4059800a1a2402e4031826a04ec02c803080bb07ec13791f105c1013e0a486f6809747c41668149086900f6101804e802306ac1864005800a00041c180070032440c01e804b157a4af441787a70ff62c4402e844914ce2c7c2a6801116621a244bc92e5074e0ed49fa809100ee056c0978b4280232c4458f8a670a9a1124008813080bb2c4495e882f0cee172c017800f166201741ff840505ae47f4048854d0ac2153c00e8b43065213cc054405d805e2c442f792bd105e1fec33b85cb0da2200413882d70a9e0ca400280012272142a025c00500830dec000403da2060014032402d84f24d148714005807a0df401e835d00c654bc02584e9050a139c003802d039602440ce805d05ea11a402082070a0a1a6400282590426172433c82d70e5d001602584e9005a020c4c4803d06ba01741d2800480c700b403190e70499018e016804b09d2018a025c03d06ba0594016816d007a0594a97811f005a00f40b2804b00c70df40f3404b805a00f40b281ff080a010407d812100c613f40259275088e0e9404d837d040e0674080825880c704841ce804a807b439ca97802d049a08ac2028165008208241949135107a1fb4abe823310324c54a9882b10892026411a4005824200b40e0806307fe528c01b802f014a179c05d800f08760ecc1db8005031200c401e823d02fa1a1c0a59059030a36fa002c02d00c60ffca518037005e04842f380bb08760edc0038005001e0704034821f0446052c8298e0103fe3d54a6f8f9a80d300b41ff94a3006e00bc05281210bce02ec21d83b3031a003c8729423029605c40348f5520ae0d24261822e80d30484016814b1ffa003c0b840638096048402082b3005a0704209814b0bce02ec007817120a638046f18e6f00c6205c82c9037030a07a41f28f5500fa034479640638242559a025c37100960484017802d010219fc020802d000e0594031854d0586020c0e082930dea20f441d87a70f5a01bc0348441088601ac1cf8359074e23ac24490cb08ce01d411988432a92054203ad587191901be016844900d1018e161806305261bd441e87fb14ce01a6875837d0499018e0f3819d040e112423d404b83fe0594020802d0586001cab38501088e0bbc042804b06b601a403183f905121132031c02f0b9a00b447590cb00ba552414986f5054a4bc2025c02f0b9a00b4350918d0a9a43ac306805d100a0a4c97a4041812a01d402080a500c602940ff8605000e140422b806f0c9a193c32986550cfe1a24025948904f2438c24082cb026a0624092406f8c0a0a1c03793c70502317432b8f27018d018e30281210cfe1a741ce8063047e01be037833c8083025403a804100f20482020c075027a0bbc0204095818601d6016816500e9) (ReplayFast.packedGroup 6 0xe9c02b82df0a9a030c343809b06f2440c037400d800a003401c801d08e200aa006c003000a001c068834b001e1a3c100850104a2111c017802b006e09242fb94f5107a1eb44738043088247c4035905d007d000e0028003001a063c8fe82bb02aa02ec00a804f024d003600a801d001a00bc00980af001d004e1be8015003a004c01c8018802700140068073220600bc00a801d061213642e98071104e419c0094015800a00348818003003613cc18a801f000a009400d84f3241200e40118091000647f415d81a7080e0ffc05d81cd2a460c5427b910306f20c74027801500c50096002801b09e6482401c80230122000c8fe82bb034e101c1ff80bb039a548c18a84f722060c740278069002b00c48c48d89104e011c0bd87cd267a0052011c0050006006c2798080803f00bc015801e8037006c0118024803702ec00d4025800a003c006802f09b200ac0484023800a000c12e800d004a006c0118005000609740134025800a000c12e80bb004a009e002802f001a01cc881802709b20df4002802b1645009e0028073220608d41c3820e804b001405d800304ba0034011c019000a00bc26c85d329fa40e40158a6e80330014001825d2206006200fc01909b2007a00dc0050006063c9658218802702440968035160d0036002801303320014006800100260774a978003061200a40178023004e07c401c935926ae19dc2e980252386024400d882f0f4e0c54116844719e6107c0bb9574804f0014001825d002500960028003001a000400981dd005200bc8758025005a1904abe8092804b001433b8003001a000400981dd005200bc2e986eb104e419c875952f004a009c8dc8088805b19dc8df4029800a095a011c00d000207fc5f54013801a0004abe802900460254014800f0cee0034000952f0122004c00191bf014200ba014c00d010e0002013c37d16250096006957d0001008e006803280270034000952f0026007e01f809080270014881800d000254bc01c81f1061200fc0458061105a209c3e680132ada11a434987e32a5e00e433b90692afe029c3bf82f506f2210c0528062802b440c009d57d012900360028013001a0704001801f065e00940c78169004616c42e085b904c6016c27984f90056440c00a4023800a003400f8013065e00941768053038246ec03680231b810096002801f00260c24006817300f60d6c1338003056a0c04002801f002600341978003056a0bb419680df00a5007e009801f004a2fac0028003035a06bc15e4025800a063c01284f900150096002800d003e05bc04e822502d20704a1f84730d5a044c01284ff09564fdc93a8029060e034c3278111053609f40244025802613cc7fc401f803e070401280050006085412e8f1b250613e40db4025a206014a011c4f30219007e01180050006004c15a801f00a60bfc1b481a517d5007e8398052802f349c8984013a20600140cc80528023001427e819109fd00361848013001a005c00f8501000a080402680112201005e002800d0382005c0cc91ba802f001400680130246013461d400d802e003200fc017003e30ea00bc0050006005c184801300f64d640e08050802f07048dd8025000a000c12e4013800a004c0e08003002e009c08c825d2375009e00280130382009c33182c0804f00140e0801301ea000c02840178026005c012c1c109e613e478d8c5e802f005c00981c10046498414f4023800a000c18a4017800a004c0e08003062a474a009cc3b0026005c00fc4f7003d004e0028201001a13d404e805d1c1a09940094017800a005c001830b0046069462a4023800a023c0d6808c802f0014001820304020974012823a801b00140018c3b001a13d427b8118801b00140018c3b00ba38340d1800d09f20af2009c1a1011d000e0028309000602e400b8023019e004c0634023800a005c00181750172008c881838300020df45868b23106a03240174023802e000c881800502ea02e401c82350712559c0004017800605d43398017001e008c1c1837d0105008e01d800e802f00141a4854d0612005c1be8027005e063c1c0910323fa02ec05885b7033209b40164017800a000c0ba80910172153400b802f008a008cabf881d1052462488180c9008201a2022c54d000605d40488017239600ba011c005000605d4048854d002e00bc05c80c90002011401181ef00cd01168c4910306f601a2011c0050c8a005c017818f069219cc416877f061e084406e401789b213142874003800a000c004c2f90055000e00280030a9a0024007824b0bee04cc00b4009800a000c2a6800902d2008c072804503f6012c40e882920d6069c05b826d005d012e43380792afd01160018009004603941a486770a9a0114868882d0efe1f8c433957f00ca191416f8b93062101162ca85cf1c6e0192011c005040605a4076401780e60392004c0050006153400481f101ca0d2404280170276239c96683a705be019418e8059005e02ac0564017800a0b2401180651a7202b2004c055000a19dc001854d005e174c868882d104e1f8c3e6807301ca143c4338643233a0262001c005092a000c059802b0012027c27f8005092a02cc0158009013e00bc00183090402080c0f993af00463fec96780c1069240d400b82bf046d005e33b85d3237e024400b863c8013000c0ff8501000a)) (q (ReplayFast.packedGroup 4 0x60018015000e440c0378041000a000c00380d1002a0004017831d00ae462441687e3105e1fb42e785030696440c03780090122041405f80c9015211a4349807710263334ad6807c8003000c0688015000e440c0378009012204141bd80012afa006200ad103000a000c0038011002a00bc0c7831d0176037421a8211074e39ec1be8ab2802b000c0038009002a0df4558401587060004003957d000620d41b28ac48027001405d805e80230044002800d012d0046002800d051e0014001802f000e00240918015007207bc00881ff00020dfc0658383002e026a008c003000e0034009834b20d6209c83385d30022006c1be838329fa44d400090e70261006e0028003000e0034009834b20d6209c3e6882d0fc6041403f802107be002404880b5017a006c8df84d904c2139c8cb80c300ea00043218f95209a0d3461381f70a85006e00180070012024400cd1bf01510056002800b0a010026002800880270014186801302d207ca009c005007a03b2006c003000e03441a5800d002600bc835882720ce0054a83837d00762ab200ac0050006004c015802f001a001c068834b0122010c8e080a88027000c002800701a20d2c0068105031e0724a9180130d1e04a43f191fd080e063401f94410481004e0028003000e034400688e7063a) (ReplayFast.packedGroup 1 0x2400880010072004c0028001001e000c0ee803e8007001400380d10012000401c80110016003406280050012000400880390531))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29361 : (runProg 6 (evenMask 217) (s29361,get4 s29361 0) p29361).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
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
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [1, 2] 1 0 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4099 := (m.poolC true [14, 49] [2] 0 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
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
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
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
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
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
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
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
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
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
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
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
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [5] [48, 60] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [48, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [48, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [48, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [48, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [48, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [39] [48, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [48, 60] 0 1 (by decide))
  have Z5953 := (m.poolC false [5, 6] [48] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5961 := (m.poolC false [5, 10] [48] 0 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5965 := (m.poolC false [5, 12] [48] 0 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5973 := (m.poolC false [5, 17] [48] 0 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5977 := (m.poolC false [5, 18] [48] 0 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5997 := (m.poolC false [5, 33] [48] 0 0 (by decide))
  have Z6001 := (m.poolC false [5, 34] [48] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6021 := (m.poolC false [5, 51] [48] 0 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [6, 9] [48] 0 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6037 := (m.poolC false [6, 12] [48] 0 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6045 := (m.poolC false [6, 17] [48] 0 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6049 := (m.poolC false [6, 18] [48] 0 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6057 := (m.poolC false [6, 27] [48] 0 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6113 := (m.poolC false [9, 17] [48] 0 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6137 := (m.poolC false [9, 33] [48] 0 0 (by decide))
  have Z6141 := (m.poolC false [9, 34] [48] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6169 := (m.poolC false [10, 12] [48] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [48] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6177 := (m.poolC false [10, 17] [48] 0 0 (by decide))
  have Z6181 := (m.poolC false [10, 18] [48] 0 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6201 := (m.poolC false [10, 33] [48] 0 0 (by decide))
  have Z6205 := (m.poolC false [10, 34] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6225 := (m.poolC false [10, 51] [48] 0 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [48] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [48] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 18] [48] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 33] [48] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [48] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [48] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 51] [48] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [48] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 51] [48] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [48] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [48] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 33] [48] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 34] [48] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 51] [48] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [48] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 27] [48] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6417 := (m.poolC false [18, 33] [48] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6441 := (m.poolC false [18, 51] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6465 := (m.poolC false [23, 34] [48] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6485 := (m.poolC false [23, 51] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6505 := (m.poolC false [27, 34] [48] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 51] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [33, 34] [48] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 43] [48] 0 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [48] 0 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [48] 0 0 (by decide))
  have Z6625 := (m.poolC false [33, 63] [48] 0 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [34, 43] [48] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6645 := (m.poolC false [34, 51] [48] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6681 := (m.poolC false [43, 51] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [46, 51] [48] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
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
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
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
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h31 h32 h47 h64 h78 h86 h91 h96 h103 h106 h108 h110 h112
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u95 := (R u31 Z1553 31)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s29361 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3806,(R (R Z7751 u30 30) u47 47),(R u1 Z5 1)⟩,⟨(R u112 (R u78 Z797 78) 112),Z5000,(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨(R u53 Z1874 53),Z5986,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2836 117),(R Z6883 u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z171 68),Z4112,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u117 Z1062 117),Z5283,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u121 Z2126 121),(R Z6221 u47 47),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2976 121),Z7080,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4480,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5530,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u112 (R (R Z2506 u108 108) u110 110) 112),Z6401,(R u112 (R (R Z2506 u108 108) u110 110) 112),(R u112 (R (R Z2506 u108 108) u110 110) 112)⟩,⟨(R Z3263 u95 95),(R Z7247 u64 64),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨Z618,Z4689,Z618,Z618⟩,⟨(R u32 (R u31 Z1562 31) 32),(R Z5751 u103 103),(R u32 (R u31 Z1562 31) 32),(R u32 (R u31 Z1562 31) 32)⟩,⟨Z2706,Z6646,Z2706,Z2706⟩,⟨Z3568,Z7472,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3861,(R Z7818 u108 108),(R u65 Z26 65)⟩,⟨(R u86 Z901 86),Z5033,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1947,Z6037,Z1947,Z1947⟩,⟨Z2895,Z6920,Z2895,Z2895⟩⟩,⟨⟨(R u65 Z218 65),Z4243,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u86 Z1119 86),Z5308,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R Z2215 u47 47),Z6266,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7152,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4524 u103 103),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1331,Z5562,Z1331,Z1331⟩,⟨Z2601,Z6461,Z2601,Z2601⟩,⟨Z3339,(R (R Z7286 u64 64) u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u78 Z679 78),Z4720,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u65 Z1700 65),Z5827,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2731 53),(R (R Z6708 u47 47) u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3647,(R Z7511 u64 64),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3898,(R Z7838 u110 110),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u91 Z958 91),Z5055,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1998 u47 47),(R Z6082 u108 108),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z2917 57),(R Z6970 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z301,Z4297,Z301,Z301⟩,⟨Z1156,Z5360,Z1156,Z1156⟩,⟨Z2295,Z6306,Z2295,Z2295⟩,⟨Z3096,Z7176,Z3096,Z3096⟩⟩,⟨⟨Z493,Z4600,Z493,Z493⟩,⟨(R (R u91 Z1393 91) u95 95),Z5584,(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨Z2658,(R Z6518 u110 110),Z2658,Z2658⟩,⟨Z3385,(R Z7342 u64 64),Z3385,Z3385⟩⟩,⟨⟨Z705,Z4931,Z705,Z705⟩,⟨Z1765,Z5864,Z1765,Z1765⟩,⟨(R u117 Z2750 117),Z6742,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3725,Z7621,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z4068,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u68 Z1004 68),Z5232,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u112 Z2073 112),(R Z6165 u64 64),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u121 Z2940 121),(R Z7026 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4392,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u32 Z1202 32),Z5407,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u112 Z2430 112),Z6344,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3158,Z7200,Z3158,Z3158⟩⟩,⟨⟨(R u4 Z555 4),Z4637,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1472 u30 30),Z5697,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2677,(R (R Z6556 u30 30) u110 110),Z2677,Z2677⟩,⟨Z3471,(R Z7430 u110 110),Z3471,Z3471⟩⟩,⟨⟨Z740,Z4967,Z740,Z740⟩,⟨(R u4 Z1822 4),Z5930,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z6824 u108 108),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,⟨Z3776,(R Z7672 u64 64),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3828,(R Z7757 u30 30),(R u1 Z9 1)⟩,⟨(R u65 Z840 65),(R Z5009 u103 103),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1905 117),Z6002,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2859,(R Z6900 u64 64),Z2859,Z2859⟩⟩,⟨⟨Z175,Z4117,Z175,Z175⟩,⟨(R u117 Z1069 117),Z5289,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),(R Z6229 u64 64),(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7111,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4493,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1288,(R Z5537 u103 103),Z1288,Z1288⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6417,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨(R u112 Z3298 112),(R Z7269 u47 47),(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩,⟨⟨(R u78 Z626 78),Z4695,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u31 Z1569 31),Z5805,(R u31 Z1569 31),(R u31 Z1569 31)⟩,⟨Z2713,Z6666,Z2713,Z2713⟩,⟨Z3589,Z7477,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3874,(R (R Z7824 u47 47) u108 108),(R u65 Z30 65)⟩,⟨Z917,Z5043,Z917,Z917⟩,⟨Z1954,Z6045,Z1954,Z1954⟩,⟨Z2901,(R Z6931 u64 64),Z2901,Z2901⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z4252,(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨(R u86 Z1124 86),Z5312,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2235,(R Z6280 u110 110),Z2235,Z2235⟩,⟨(R u121 Z3039 121),(R Z7157 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4538 u103 103),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1339,Z5572,Z1339,Z1339⟩,⟨Z2608,(R Z6481 u47 47),Z2608,Z2608⟩,⟨Z3353,(R Z7290 u47 47),Z3353,Z3353⟩⟩,⟨⟨(R u78 Z684 78),Z4727,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R Z1734 u42 42),Z5835,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u117 Z2737 117),Z6716,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3682,(R Z7551 u64 64),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3938,(R Z7842 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z973 4),Z5203,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2033,Z6109,Z2033,Z2033⟩,⟨(R u57 Z2928 57),Z6985,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z309,Z4303,Z309,Z309⟩,⟨Z1165,(R Z5370 u103 103),Z1165,Z1165⟩,⟨Z2320,Z6321,Z2320,Z2320⟩,⟨(R Z3102 u108 108),(R Z7184 u110 110),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R Z518 u27 27),Z4612,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u32 Z1407 32),(R Z5655 u103 103),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2663,Z6526,Z2663,Z2663⟩,⟨Z3413,(R Z7387 u64 64),Z3413,Z3413⟩⟩,⟨⟨Z710,Z4935,Z710,Z710⟩,⟨Z1782,Z5868,Z1782,Z1782⟩,⟨(R u53 Z2754 53),Z6752,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3730,(R Z7628 u110 110),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4080 u103 103),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u68 Z1012 68),Z5250,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u57 Z2095 57),Z6174,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2944 121),(R (R Z7033 u64 64) u110 110),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4404,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u86 Z1212 86),Z5411,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R u112 Z2437 112),Z6357,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7222 u108 108),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u4 Z563 4),Z4645,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1499 u95 95),Z5707,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2683,(R (R Z6566 u30 30) u64 64),Z2683,Z2683⟩,⟨Z3491,(R Z7434 u30 30),Z3491,Z3491⟩⟩,⟨⟨Z749,Z4973,Z749,Z749⟩,⟨(R u4 Z1831 4),Z5961,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2806,(R Z6862 u64 64),Z2806,Z2806⟩,⟨Z3786,(R (R Z7686 u47 47) u64 64),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3835,(R (R (R Z7765 u30 30) u64 64) u110 110),(R u1 Z14 1)⟩,⟨Z864,Z5023,Z864,Z864⟩,⟨(R Z1919 u103 103),(R Z6016 u110 110),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R Z2883 u64 64),Z6906,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u1 Z193 1),Z4192,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u86 Z1107 86),Z5299,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R (R u106 Z2187 106) u110 110),Z6238,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u57 Z3001 57),(R Z7117 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4500,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1311 u30 30),(R Z5541 u103 103),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6430 u108 108),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨(R Z3312 u96 96),Z7276,(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩,⟨⟨(R u78 Z631 78),Z4704,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u32 (R u31 Z1614 31) 32),Z5810,(R u32 (R u31 Z1614 31) 32),(R u32 (R u31 Z1614 31) 32)⟩,⟨Z2717,(R (R Z6677 u47 47) u108 108),Z2717,Z2717⟩,⟨Z3620,(R (R Z7482 u64 64) u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3878,(R (R Z7829 u64 64) u110 110),(R u65 Z34 65)⟩,⟨(R Z942 u27 27),Z5047,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1966,Z6057,Z1966,Z1966⟩,⟨Z2905,Z6940,Z2905,Z2905⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z4277,(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨(R u86 Z1128 86),Z5332,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R Z2239 u108 108),Z6293,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3072,(R Z7162 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R u106 Z470 106),(R Z4544 u103 103),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u91 Z1377 91),Z5576,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2623,(R Z6493 u30 30),Z2623,Z2623⟩,⟨Z3372,Z7296,Z3372,Z3372⟩⟩,⟨⟨(R u78 Z692 78),Z4731,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u106 Z1740 106),Z5856,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u117 Z2741 117),(R Z6726 u108 108),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3689,(R Z7577 u64 64),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3958,(R (R (R Z7847 u47 47) u64 64) u108 108),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z982 4),Z5207,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z2052 u48 48),Z6137,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2932 121),(R (R Z7000 u30 30) u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z328,Z4309,Z328,Z328⟩,⟨(R Z1177 u95 95),Z5387,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R Z2342 u110 110),(R Z6329 u108 108),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7190,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u91 Z531 91),Z4620,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 Z1423 91),Z5677,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2668,(R Z6541 u30 30),Z2668,Z2668⟩,⟨Z3420,(R Z7395 u47 47),Z3420,Z3420⟩⟩,⟨⟨(R u31 Z717 31),(R Z4941 u103 103),(R u31 Z717 31),(R u31 Z717 31)⟩,⟨Z1799,Z5872,Z1799,Z1799⟩,⟨(R u53 Z2759 53),Z6762,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3737,(R Z7640 u47 47),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4092,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1023,(R Z5263 u103 103),Z1023,Z1023⟩,⟨(R u57 Z2102 57),Z6189,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2948 57),Z7038,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4412,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1233 u96 96),Z5417,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R Z2453 u103 103),Z6373,(R Z2453 u103 103),(R Z2453 u103 103)⟩,⟨(R Z3209 u110 110),(R Z7233 u108 108),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u68 Z577 68),Z4676,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u78 Z1536 78),(R Z5728 u103 103),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2694,(R Z6617 u47 47),Z2694,Z2694⟩,⟨Z3500,(R Z7440 u110 110),Z3500,Z3500⟩⟩,⟨⟨(R Z755 u95 95),Z4977,(R Z755 u95 95),(R Z755 u95 95)⟩,⟨(R u4 Z1838 4),Z5969,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2810 53),(R Z6868 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3793,(R Z7708 u110 110),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3854,Z7806,(R u65 Z20 65)⟩,⟨Z888,Z5027,Z888,Z888⟩,⟨Z1938,(R Z6028 u64 64),Z1938,Z1938⟩,⟨Z2891,(R Z6914 u47 47),Z2891,Z2891⟩⟩,⟨⟨(R u65 Z208 65),Z4224,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u86 Z1115 86),Z5304,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z2197,Z6250,Z2197,Z2197⟩,⟨(R u57 Z3013 57),(R (R Z7134 u30 30) u47 47),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4508,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1316,Z5556,Z1316,Z1316⟩,⟨Z2582,Z6449,Z2582,Z2582⟩,⟨Z3323,Z7281,Z3323,Z3323⟩⟩,⟨⟨(R u78 Z635 78),Z4716,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u1 Z1663 1),Z5814,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2724 53),(R Z6694 u110 110),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3637,(R Z7486 u47 47),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3882,(R (R Z7834 u47 47) u108 108),(R u4 (R u1 Z39 1) 4)⟩,⟨Z950,Z5051,Z950,Z950⟩,⟨(R Z1974 u110 110),Z6069,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2909,(R Z6945 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u78 Z269 78),Z4289,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1135,Z5337,Z1135,Z1135⟩,⟨(R (R Z2264 u42 42) u48 48),Z6301,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨Z3085,(R Z7170 u47 47),Z3085,Z3085⟩⟩,⟨⟨(R u78 Z478 78),(R Z4552 u103 103),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R (R u91 Z1389 91) u95 95),Z5580,(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨Z2644,Z6506,Z2644,Z2644⟩,⟨Z3378,(R Z7304 u47 47),Z3378,Z3378⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4925,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1750,Z5860,Z1750,Z1750⟩,⟨(R u117 Z2745 117),Z6735,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3696,(R (R Z7596 u30 30) u64 64),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3971,(R (R Z7852 u47 47) u64 64),(R u4 Z146 4)⟩,⟨(R u4 Z989 4),Z5227,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2068,(R Z6154 u110 110),Z2068,Z2068⟩,⟨(R u121 Z2936 121),Z7020,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z333 u103 103),(R Z4380 u103 103),(R Z333 u103 103),(R Z333 u103 103)⟩,⟨(R Z1181 u95 95),Z5394,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2356,(R Z6337 u47 47),Z2356,Z2356⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7196,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z546,Z4629,Z546,Z546⟩,⟨Z1435,Z5683,Z1435,Z1435⟩,⟨Z2672,(R (R Z6549 u30 30) u108 108),Z2672,Z2672⟩,⟨Z3427,Z7412,Z3427,Z3427⟩⟩,⟨⟨Z733,Z4948,Z733,Z733⟩,⟨Z1815,Z5898,Z1815,Z1815⟩,⟨(R u117 Z2782 117),(R Z6796 u30 30),(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3745,(R (R Z7647 u30 30) u108 108),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4103,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z5267 u103 103),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6206,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2955 57),Z7051,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4469 u103 103),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1268 121),Z5526,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u112 Z2500 112),(R Z6382 u108 108),(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3245,Z7241,Z3245,Z3245⟩⟩,⟨⟨(R u68 Z589 68),Z4683,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 (R u31 Z1555 31) 32),(R Z5747 u103 103),(R u32 (R u31 Z1555 31) 32),(R u32 (R u31 Z1555 31) 32)⟩,⟨Z2701,Z6632,Z2701,Z2701⟩,⟨Z3546,(R (R Z7450 u30 30) u47 47),Z3546,Z3546⟩⟩,⟨⟨(R (R Z780 u14 14) u48 48),Z4996,(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R u68 Z1857 68),Z5977,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2821 53),(R Z6876 u108 108),(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3799,(R (R Z7729 u64 64) u110 110),Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3823,(R Z7752 u30 30),(R u1 Z6 1)⟩,⟨(R u112 (R u78 Z799 78) 112),Z5001,(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨(R u53 Z1879 53),(R Z5989 u30 30),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2843 117),Z6889,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z172 68),Z4113,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u117 Z1064 117),Z5284,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u121 Z2128 121),(R Z6222 u47 47),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2977 121),Z7089,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4481,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5531,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6405,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R u112 Z3293 112),(R Z7251 u30 30),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨Z619,Z4690,Z619,Z619⟩,⟨(R u32 (R u31 Z1563 31) 32),(R Z5752 u103 103),(R u32 (R u31 Z1563 31) 32),(R u32 (R u31 Z1563 31) 32)⟩,⟨Z2707,(R Z6649 u64 64),Z2707,Z2707⟩,⟨Z3570,(R Z7473 u64 64),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3866,(R Z7820 u47 47),(R u65 Z27 65)⟩,⟨(R u86 Z903 86),Z5034,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1948,Z6038,Z1948,Z1948⟩,⟨Z2898,Z6921,Z2898,Z2898⟩⟩,⟨⟨(R u65 Z219 65),Z4244,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u86 Z1121 86),Z5309,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2228,Z6270,Z2228,Z2228⟩,⟨(R u121 Z3036 121),(R Z7153 u108 108),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4532 u103 103),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1336,Z5563,Z1336,Z1336⟩,⟨Z2602,Z6465,Z2602,Z2602⟩,⟨Z3341,(R (R Z7287 u47 47) u110 110),Z3341,Z3341⟩⟩,⟨⟨(R u78 Z680 78),Z4721,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u65 Z1703 65),Z5831,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2732 53),(R Z6710 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3651,(R (R Z7527 u30 30) u110 110),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z88,Z3910,(R (R Z7839 u64 64) u110 110),Z88⟩,⟨(R u91 Z961 91),Z5056,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z2001 u47 47),Z6094,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2921 57),Z6976,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z302,Z4300,Z302,Z302⟩,⟨Z1158,Z5362,Z1158,Z1158⟩,⟨Z2304,(R Z6309 u30 30),Z2304,Z2304⟩,⟨(R Z3099 u108 108),Z7177,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R Z514 u27 27),Z4604,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1394,Z5585,Z1394,Z1394⟩,⟨Z2659,(R Z6521 u47 47),Z2659,Z2659⟩,⟨Z3386,(R (R Z7361 u30 30) u64 64),Z3386,Z3386⟩⟩,⟨⟨Z706,Z4932,Z706,Z706⟩,⟨Z1770,Z5865,Z1770,Z1770⟩,⟨(R u117 Z2751 117),(R Z6743 u108 108),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3726,(R Z7622 u64 64),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4073,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1006 68),Z5233,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u112 Z2076 112),(R Z6166 u64 64),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u121 Z2941 121),(R (R Z7028 u47 47) u108 108),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z341 4),Z4397,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1205 u22 22),Z5408,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u112 Z2431 112),(R Z6346 u64 64),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨(R Z3179 u64 64),(R Z7201 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),Z4640,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1495 u95 95),Z5701,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2678,(R (R Z6557 u30 30) u47 47),Z2678,Z2678⟩,⟨Z3472,(R Z7431 u47 47),Z3472,Z3472⟩⟩,⟨⟨Z742,(R Z4968 u103 103),Z742,Z742⟩,⟨(R u4 Z1825 4),(R Z5934 u108 108),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2787 117),Z6827,(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3778,(R Z7677 u64 64),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3829,(R (R Z7758 u30 30) u64 64),(R u1 Z11 1)⟩,⟨(R u65 Z843 65),(R Z5010 u103 103),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1907 117),(R Z6009 u108 108),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2878,Z6901,Z2878,Z2878⟩⟩,⟨⟨(R u1 Z176 1),Z4118,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u86 Z1103 86),Z5290,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),Z6233,(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,⟨(R u121 Z2981 121),Z7112,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4496,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1290,(R Z5538 u103 103),Z1290,Z1290⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6422,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R u112 Z3302 112),Z7272,(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩,⟨⟨(R u78 Z627 78),Z4696,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u31 Z1573 31),Z5806,(R u31 Z1573 31),(R u31 Z1573 31)⟩,⟨Z2714,Z6668,Z2714,Z2714⟩,⟨Z3596,(R Z7478 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3875,(R Z7825 u108 108),(R u65 Z31 65)⟩,⟨(R Z938 u27 27),Z5044,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1957,Z6046,Z1957,Z1957⟩,⟨Z2902,Z6934,Z2902,Z2902⟩⟩,⟨⟨(R Z250 u14 14),Z4265,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u86 Z1125 86),Z5328,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R Z2236 u108 108),(R Z6281 u47 47),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7158 u108 108),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4539 u103 103),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u91 Z1369 91),Z5573,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2610,Z6485,Z2610,Z2610⟩,⟨Z3355,(R (R Z7291 u47 47) u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u78 Z686 78),Z4728,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1735,Z5836,Z1735,Z1735⟩,⟨(R u117 Z2738 117),Z6719,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3683,(R Z7552 u108 108),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3942,(R (R (R Z7843 u47 47) u108 108) u110 110),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z976 4),Z5204,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2040,Z6113,Z2040,Z2040⟩,⟨(R u57 Z2929 57),(R Z6989 u47 47),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z310,Z4304,Z310,Z310⟩,⟨Z1167,(R Z5371 u103 103),Z1167,Z1167⟩,⟨(R Z2321 u47 47),Z6322,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R Z3103 u108 108),(R Z7185 u47 47),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z520,Z4613,Z520,Z520⟩,⟨Z1409,(R Z5662 u103 103),Z1409,Z1409⟩,⟨Z2665,(R Z6529 u64 64),Z2665,Z2665⟩,⟨Z3415,(R Z7390 u108 108),Z3415,Z3415⟩⟩,⟨⟨(R u31 Z711 31),Z4936,(R u31 Z711 31),(R u31 Z711 31)⟩,⟨Z1787,Z5869,Z1787,Z1787⟩,⟨(R u53 Z2755 53),Z6758,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3732,(R (R Z7631 u47 47) u64 64),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4085,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u68 Z1013 68),Z5253,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u57 Z2097 57),Z6177,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2945 121),(R Z7034 u47 47),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4405,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1218,Z5414,Z1218,Z1218⟩,⟨Z2439,Z6358,Z2439,Z2439⟩,⟨(R Z3183 u30 30),(R Z7224 u47 47),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u4 Z564 4),Z4647,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u86 Z1531 86),(R Z5723 u103 103),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2684,(R (R Z6568 u30 30) u64 64),Z2684,Z2684⟩,⟨Z3493,Z7437,Z3493,Z3493⟩⟩,⟨⟨(R Z752 u95 95),Z4974,(R Z752 u95 95),(R Z752 u95 95)⟩,⟨(R u4 Z1833 4),Z5962,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2807 53),Z6863,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3787,(R Z7687 u64 64),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3837,(R (R (R Z7767 u30 30) u47 47) u64 64),(R u1 Z15 1)⟩,⟨Z879,Z5024,Z879,Z879⟩,⟨Z1924,(R Z6018 u47 47),Z1924,Z1924⟩,⟨(R Z2884 u64 64),Z6910,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u65 Z202 65),Z4199,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u86 Z1110 86),Z5300,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),Z6241,(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,⟨(R u57 Z3002 57),(R Z7131 u30 30),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4501,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1313 u30 30),Z5551,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2560,(R Z6440 u47 47),Z2560,Z2560⟩,⟨Z3317,(R Z7277 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u78 Z632 78),Z4706,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u32 Z1623 32),Z5811,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2718,(R Z6681 u108 108),Z2718,Z2718⟩,⟨Z3632,(R (R Z7483 u47 47) u110 110),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3879,(R Z7830 u47 47),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z943 u27 27),Z5048,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z1971 u110 110),Z6058,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2906,(R Z6942 u110 110),Z2906,Z2906⟩⟩,⟨⟨(R u78 Z263 78),Z4280,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1129,Z5334,Z1129,Z1129⟩,⟨(R Z2240 u108 108),Z6294,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3073 u64 64),(R Z7165 u108 108),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4545 u103 103),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u91 Z1381 91),Z5577,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2634,(R Z6494 u30 30),Z2634,Z2634⟩,⟨Z3373,Z7300,Z3373,Z3373⟩⟩,⟨⟨(R u78 Z695 78),Z4732,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u106 Z1743 106),Z5857,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u117 Z2742 117),(R Z6730 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3690,(R Z7585 u47 47),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3962,(R (R Z7848 u64 64) u108 108),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z984 4),Z5223,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2053,Z6141,Z2053,Z2053⟩,⟨(R u121 Z2933 121),(R Z7015 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z329 u103 103),Z4311,(R Z329 u103 103),(R Z329 u103 103)⟩,⟨Z1178,Z5388,Z1178,Z1178⟩,⟨(R Z2344 u110 110),(R Z6330 u108 108),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7191,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u91 Z535 91),Z4625,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1424 91),Z5678,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2669,(R Z6542 u30 30),Z2669,Z2669⟩,⟨Z3422,(R (R Z7396 u47 47) u64 64),Z3422,Z3422⟩⟩,⟨⟨(R u31 Z719 31),Z4944,(R u31 Z719 31),(R u31 Z719 31)⟩,⟨Z1805,Z5874,Z1805,Z1805⟩,⟨(R u53 Z2761 53),(R Z6763 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3738,Z7641,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4097,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u53 Z1038 53),(R Z5264 u103 103),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6193 u30 30),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2950 57),Z7041,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4417,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1235,(R Z5521 u103 103),Z1235,Z1235⟩,⟨(R u112 Z2488 112),Z6374,(R u112 Z2488 112),(R u112 Z2488 112)⟩,⟨Z3211,(R Z7235 u47 47),Z3211,Z3211⟩⟩,⟨⟨(R u68 Z580 68),Z4677,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u86 (R u78 Z1543 78) 86),(R Z5730 u103 103),(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨Z2698,Z6621,Z2698,Z2698⟩,⟨Z3501,(R Z7441 u47 47),Z3501,Z3501⟩⟩,⟨⟨(R Z756 u95 95),Z4978,(R Z756 u95 95),(R Z756 u95 95)⟩,⟨(R u68 Z1848 68),Z5970,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2817 53),(R Z6869 u108 108),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3794,(R Z7715 u47 47),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3858,(R Z7807 u64 64),(R u65 Z21 65)⟩,⟨(R u86 Z891 86),Z5028,(R u86 Z891 86),(R u86 Z891 86)⟩,⟨Z1939,Z6029,Z1939,Z1939⟩,⟨Z2892,Z6915,Z2892,Z2892⟩⟩,⟨⟨(R u65 Z212 65),Z4233,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u86 Z1116 86),Z5305,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z2198,(R Z6253 u30 30),Z2198,Z2198⟩,⟨(R u121 Z3026 121),(R Z7135 u30 30),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4509,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1325,Z5557,Z1325,Z1325⟩,⟨Z2583,Z6450,Z2583,Z2583⟩,⟨Z3325,(R Z7282 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z637,Z4717,Z637,Z637⟩,⟨(R u65 Z1689 65),Z5815,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2725 53),(R (R Z6697 u64 64) u110 110),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3639,(R Z7488 u64 64),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3883,(R Z7835 u108 108),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u91 Z952 91),Z5052,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R Z1975 u110 110),Z6074,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2910,(R Z6958 u64 64),Z2910,Z2910⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z4292,(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨(R u31 Z1137 31),Z5338,(R u31 Z1137 31),(R u31 Z1137 31)⟩,⟨(R Z2266 u42 42),Z6302,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3087,(R (R Z7171 u47 47) u64 64),Z3087,Z3087⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z4589,(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R (R u91 Z1390 91) u95 95),Z5581,(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨Z2645,Z6510,Z2645,Z2645⟩,⟨Z3380,(R Z7306 u64 64),Z3380,Z3380⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z4926 u103 103),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u106 Z1752 106),Z5861,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u117 Z2747 117),Z6736,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3719,(R Z7615 u47 47),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4056,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u4 Z990 4),Z5229,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u112 Z2070 112),(R Z6157 u47 47),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u121 Z2937 121),(R Z7021 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z334,Z4385,Z334,Z334⟩,⟨Z1182,Z5396,Z1182,Z1182⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),(R Z6340 u47 47),(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7197 u108 108),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4632,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1446 u96 96),Z5684,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2673,(R (R Z6550 u30 30) u108 108),Z2673,Z2673⟩,⟨Z3441,Z7416,Z3441,Z3441⟩⟩,⟨⟨Z735,Z4949,Z735,Z735⟩,⟨(R Z1816 u103 103),Z5906,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 (R u86 Z2783 86) 117),Z6804,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩,⟨Z3756,(R Z7650 u30 30),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4104,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z5280,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u121 Z2121 121),Z6210,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2973 121),Z7062,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4472 u103 103),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1270 121),Z5527,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u112 (R (R Z2501 u108 108) u110 110) 112),Z6393,(R u112 (R (R Z2501 u108 108) u110 110) 112),(R u112 (R (R Z2501 u108 108) u110 110) 112)⟩,⟨Z3258,Z7242,Z3258,Z3258⟩⟩,⟨⟨Z599,Z4684,Z599,Z599⟩,⟨(R u32 (R u31 Z1556 31) 32),(R Z5748 u103 103),(R u32 (R u31 Z1556 31) 32),(R u32 (R u31 Z1556 31) 32)⟩,⟨Z2703,(R Z6633 u108 108),Z2703,Z2703⟩,⟨Z3550,(R (R Z7452 u30 30) u64 64),Z3550,Z3550⟩⟩,⟨⟨(R u78 Z785 78),Z4997,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u68 Z1860 68),Z5981,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2822 53),(R (R Z6877 u64 64) u108 108),(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3800,(R (R Z7731 u47 47) u64 64),Z3800,Z3800⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3826,(R (R Z7753 u30 30) u64 64),(R u1 Z7 1)⟩,⟨Z811,(R Z5003 u103 103),Z811,Z811⟩,⟨(R u53 Z1885 53),Z5997,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2845 117),Z6895,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z173 68),Z4115,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u117 Z1065 117),Z5287,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u106 Z2171 106),(R Z6224 u47 47),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z7093,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z384,Z4484,Z384,Z384⟩,⟨(R u121 Z1279 121),(R Z5533 u103 103),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6406,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3295,(R (R Z7254 u30 30) u47 47),Z3295,Z3295⟩⟩,⟨⟨(R Z620 u14 14),Z4692,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u31 Z1567 31),Z5792,(R u31 Z1567 31),(R u31 Z1567 31)⟩,⟨Z2709,(R Z6652 u64 64),Z2709,Z2709⟩,⟨Z3585,(R Z7474 u108 108),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3868,Z7821,(R u65 Z28 65)⟩,⟨(R u86 Z908 86),Z5035,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1949,Z6041,Z1949,Z1949⟩,⟨Z2899,Z6925,Z2899,Z2899⟩⟩,⟨⟨Z225,Z4248,Z225,Z225⟩,⟨(R u86 Z1122 86),Z5310,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2230,(R Z6273 u108 108),Z2230,Z2230⟩,⟨(R u121 Z3037 121),(R Z7155 u47 47),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z436,(R Z4533 u103 103),Z436,Z436⟩,⟨Z1337,Z5564,Z1337,Z1337⟩,⟨Z2605,(R Z6473 u108 108),Z2605,Z2605⟩,⟨Z3351,(R Z7288 u110 110),Z3351,Z3351⟩⟩,⟨⟨(R u78 Z681 78),Z4724,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1706,Z5832,Z1706,Z1706⟩,⟨(R u53 Z2735 53),Z6713,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3674,(R (R Z7530 u30 30) u64 64),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3926,(R Z7840 u47 47),(R u4 (R u1 Z89 1) 4)⟩,⟨Z966,Z5194,Z966,Z966⟩,⟨(R Z2003 u47 47),(R Z6098 u64 64),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2922 57),(R Z6981 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z303,Z4301,Z303,Z303⟩,⟨Z1161,(R Z5364 u103 103),Z1161,Z1161⟩,⟨(R Z2316 u47 47),(R Z6310 u30 30),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3100,Z7181,Z3100,Z3100⟩⟩,⟨⟨Z515,Z4608,Z515,Z515⟩,⟨(R u32 Z1405 32),Z5586,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2660,(R Z6524 u47 47),Z2660,Z2660⟩,⟨Z3390,(R Z7380 u47 47),Z3390,Z3390⟩⟩,⟨⟨Z707,Z4933,Z707,Z707⟩,⟨Z1771,Z5866,Z1771,Z1771⟩,⟨(R u117 Z2752 117),(R Z6745 u47 47),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3727,(R (R Z7624 u47 47) u108 108),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4076,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u68 Z1008 68),Z5234,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z2079 u103 103),Z6169,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u121 Z2942 121),(R (R Z7030 u64 64) u108 108),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z345 4),Z4400,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u86 Z1209 86),Z5409,(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R u112 Z2433 112),Z6350,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7216,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u4 Z560 4),Z4641,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1497 u95 95),Z5704,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2679,(R Z6561 u30 30),Z2679,Z2679⟩,⟨Z3488,Z7432,Z3488,Z3488⟩⟩,⟨⟨Z744,Z4970,Z744,Z744⟩,⟨(R u4 Z1827 4),Z5953,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z6828 u64 64),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩,⟨Z3780,(R (R Z7681 u64 64) u108 108),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3830,(R (R (R Z7760 u30 30) u47 47) u108 108),(R u1 Z12 1)⟩,⟨(R u65 Z845 65),(R Z5011 u103 103),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1914 117),(R Z6010 u108 108),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2880 u64 64),Z6902,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u1 Z180 1),Z4119,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u86 Z1104 86),Z5291,(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),Z6234,(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7113 u108 108),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u1 Z395 1),Z4497,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1302,(R Z5539 u103 103),Z1302,Z1302⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6426,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R u112 Z3304 112),(R Z7273 u108 108),(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩,⟨⟨(R u78 Z628 78),Z4700,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u32 (R u31 Z1611 31) 32),Z5808,(R u32 (R u31 Z1611 31) 32),(R u32 (R u31 Z1611 31) 32)⟩,⟨Z2715,(R Z6672 u64 64),Z2715,Z2715⟩,⟨Z3613,(R (R Z7480 u47 47) u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3876,(R (R Z7826 u64 64) u108 108),(R u65 Z32 65)⟩,⟨Z940,Z5045,Z940,Z940⟩,⟨Z1962,Z6049,Z1962,Z1962⟩,⟨Z2903,Z6935,Z2903,Z2903⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),Z4268,(R (R Z253 u14 14) u22 22),(R (R Z253 u14 14) u22 22)⟩,⟨(R u86 Z1126 86),(R Z5329 u103 103),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R Z2237 u108 108),Z6285,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7160 u47 47),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R Z4540 u103 103),(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R u91 Z1370 91),Z5574,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2611,Z6486,Z2611,Z2611⟩,⟨Z3357,(R Z7292 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u78 Z689 78),Z4729,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1736 u42 42),Z5837,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u117 Z2739 117),Z6724,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3684,Z7555,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3954,(R (R Z7844 u108 108) u110 110),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z978 4),Z5205,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2042,Z6121,Z2042,Z2042⟩,⟨(R u121 Z2930 121),(R Z6991 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z315,Z4305,Z315,Z315⟩,⟨Z1174,(R Z5372 u103 103),Z1174,Z1174⟩,⟨Z2332,Z6326,Z2332,Z2332⟩,⟨(R Z3104 u108 108),Z7186,(R Z3104 u108 108),(R Z3104 u108 108)⟩⟩,⟨⟨(R u91 Z525 91),Z4616,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u32 Z1412 32),Z5675,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2666,(R Z6530 u64 64),Z2666,Z2666⟩,⟨Z3417,(R (R Z7392 u47 47) u110 110),Z3417,Z3417⟩⟩,⟨⟨(R u31 Z713 31),Z4938,(R u31 Z713 31),(R u31 Z713 31)⟩,⟨Z1789,Z5870,Z1789,Z1789⟩,⟨(R u53 Z2756 53),(R Z6759 u108 108),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3733,(R Z7632 u64 64),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4087,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u68 Z1015 68),Z5257,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u57 Z2099 57),Z6181,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2946,(R (R Z7035 u47 47) u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z352 4),Z4408,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u86 Z1221 86),Z5415,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2440,(R Z6361 u30 30),Z2440,Z2440⟩,⟨(R Z3205 u110 110),(R Z7226 u64 64),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u4 Z566 4),Z4648,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u78 Z1532 78),(R Z5724 u103 103),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2690,Z6601,Z2690,Z2690⟩,⟨Z3495,Z7438,Z3495,Z3495⟩⟩,⟨⟨Z753,Z4975,Z753,Z753⟩,⟨(R u4 Z1836 4),Z5965,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2808 53),(R Z6864 u108 108),(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3789,(R (R Z7693 u30 30) u110 110),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3839,(R (R Z7768 u30 30) u64 64),(R u1 Z16 1)⟩,⟨(R Z885 u22 22),Z5025,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1935,Z6021,Z1935,Z1935⟩,⟨(R Z2885 u64 64),Z6911,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u65 Z206 65),Z4200,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u86 Z1113 86),Z5302,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z2189,Z6245,Z2189,Z2189⟩,⟨(R u57 Z3010 57),(R (R Z7132 u30 30) u108 108),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4504,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1314 u30 30),Z5554,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2576,Z6441,Z2576,Z2576⟩,⟨Z3319,(R Z7278 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u78 Z633 78),Z4708,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z5812,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R u53 Z2721 53),(R Z6682 u108 108),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3633,(R Z7484 u110 110),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3880,(R (R Z7831 u47 47) u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u91 Z945 91),Z5049,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R Z1972 u110 110),(R Z6061 u30 30),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2907,(R Z6943 u47 47),Z2907,Z2907⟩⟩,⟨⟨(R u86 Z264 86),Z4281,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨Z1132,Z5335,Z1132,Z1132⟩,⟨Z2241,Z6297,Z2241,Z2241⟩,⟨(R Z3074 u64 64),(R Z7168 u110 110),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z4548 u103 103),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u91 Z1387 91),Z5578,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2635,Z6501,Z2635,Z2635⟩,⟨Z3375,Z7301,Z3375,Z3375⟩⟩,⟨⟨(R u78 Z699 78),Z4921,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u106 Z1746 106),Z5858,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u117 Z2743 117),Z6731,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3691,(R Z7587 u64 64),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3966,(R (R (R Z7850 u47 47) u64 64) u110 110),(R u4 Z144 4)⟩,⟨(R u4 Z986 4),(R Z5224 u103 103),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z2056 u48 48),Z6142,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z2934 121),Z7016,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z330 u103 103),Z4312,(R Z330 u103 103),(R Z330 u103 103)⟩,⟨(R Z1179 u95 95),Z5389,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R Z2345 u110 110),(R Z6334 u110 110),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7192 u30 30),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u91 Z538 91),Z4626,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u91 Z1429 91),Z5679,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2670,(R Z6545 u30 30),Z2670,Z2670⟩,⟨Z3424,(R Z7397 u64 64),Z3424,Z3424⟩⟩,⟨⟨(R u31 Z722 31),Z4946,(R u31 Z722 31),(R u31 Z722 31)⟩,⟨(R Z1813 u103 103),Z5882,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2780 117),Z6787,(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3739,(R Z7642 u64 64),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4099,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u53 Z1041 53),(R Z5265 u103 103),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6201,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z2951 57),Z7047,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4419,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u57 Z1242 57),Z5523,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u112 Z2489 112),Z6378,(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7237 u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z583 68),Z4680,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u78 Z1545 78),(R Z5731 u103 103),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2699,(R Z6625 u64 64),Z2699,Z2699⟩,⟨Z3505,(R Z7443 u64 64),Z3505,Z3505⟩⟩,⟨⟨Z758,Z4993,Z758,Z758⟩,⟨(R u68 Z1851 68),Z5973,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2818 53),Z6872,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3795,(R Z7717 u64 64),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3859,(R (R Z7811 u64 64) u108 108),(R u65 Z24 65)⟩,⟨(R u86 Z895 86),Z5030,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1942,Z6033,Z1942,Z1942⟩,⟨Z2893,(R Z6916 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u65 Z213 65),Z4236,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u86 Z1117 86),Z5306,(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z2204,Z6261,Z2204,Z2204⟩,⟨(R u121 Z3027 121),(R (R Z7136 u30 30) u64 64),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4512,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1326,Z5558,Z1326,Z1326⟩,⟨Z2584,(R Z6453 u30 30),Z2584,Z2584⟩,⟨Z3331,(R (R Z7284 u47 47) u108 108),Z3331,Z3331⟩⟩,⟨⟨Z639,Z4718,Z639,Z639⟩,⟨(R u65 Z1692 65),Z5816,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2728 53),(R (R Z6700 u64 64) u110 110),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3641,Z7499,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3884,(R (R Z7836 u64 64) u108 108),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u91 Z954 91),Z5053,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z1976 u110 110),Z6078,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2911,Z6960,Z2911,Z2911⟩⟩,⟨⟨Z281,Z4293,Z281,Z281⟩,⟨Z1141,Z5339,Z1141,Z1141⟩,⟨(R Z2267 u48 48),Z6304,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3091,(R Z7172 u64 64),Z3091,Z3091⟩⟩,⟨⟨(R u106 Z482 106),Z4592,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u91 Z1391 91),Z5582,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2646,(R Z6513 u108 108),Z2646,Z2646⟩,⟨Z3382,Z7318,Z3382,Z3382⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4928,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u106 Z1755 106),Z5862,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u117 Z2748 117),(R Z6738 u30 30),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3721,(R Z7617 u64 64),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z4060,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u68 Z999 68),Z5230,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u112 Z2071 112),Z6162,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u121 Z2938 121),(R Z7022 u108 108),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z335 4),Z4388,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u32 Z1191 32),Z5403,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),Z6341,(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7198 u110 110),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4633,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1447,Z5686,Z1447,Z1447⟩,⟨Z2674,(R (R Z6553 u30 30) u110 110),Z2674,Z2674⟩,⟨Z3469,(R Z7420 u47 47),Z3469,Z3469⟩⟩,⟨⟨Z736,Z4950,Z736,Z736⟩,⟨(R Z1817 u103 103),Z5910,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2784 117),(R Z6813 u108 108),(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3763,(R (R Z7651 u30 30) u64 64),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4105,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z5281,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u121 Z2123 121),(R Z6213 u108 108),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2974 121),Z7076,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4477,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1271 121),Z5528,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u112 (R (R Z2502 u108 108) u110 110) 112),Z6394,(R u112 (R (R Z2502 u108 108) u110 110) 112),(R u112 (R (R Z2502 u108 108) u110 110) 112)⟩,⟨(R Z3259 u95 95),(R Z7245 u47 47),(R Z3259 u95 95),(R Z3259 u95 95)⟩⟩,⟨⟨Z614,Z4685,Z614,Z614⟩,⟨(R u32 (R u31 Z1557 31) 32),(R Z5749 u103 103),(R u32 (R u31 Z1557 31) 32),(R u32 (R u31 Z1557 31) 32)⟩,⟨Z2704,(R Z6634 u108 108),Z2704,Z2704⟩,⟨Z3563,Z7468,Z3563,Z3563⟩⟩,⟨⟨(R u78 Z786 78),Z4998,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u68 Z1863 68),Z5982,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2833 117),(R (R Z6880 u64 64) u110 110),(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨Z3801,(R Z7732 u64 64),Z3801,Z3801⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3827,(R (R Z7754 u30 30) u108 108),(R u1 Z8 1)⟩,⟨(R u1 Z814 1),(R Z5008 u103 103),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1903 117),Z6001,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2847 117),(R Z6898 u47 47),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z174 68),Z4116,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u117 Z1067 117),Z5288,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u106 Z2182 106),Z6225,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2979 121),(R Z7104 u47 47),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z387,Z4489,Z387,Z387⟩,⟨(R u121 Z1280 121),(R Z5534 u103 103),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6409 u30 30),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨(R u112 Z3296 112),(R (R Z7256 u30 30) u64 64),(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩,⟨⟨(R Z621 u14 14),Z4693,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u31 Z1568 31),Z5795,(R u31 Z1568 31),(R u31 Z1568 31)⟩,⟨Z2710,(R Z6654 u108 108),Z2710,Z2710⟩,⟨Z3586,(R Z7476 u47 47),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3873,(R Z7822 u64 64),(R u65 Z29 65)⟩,⟨Z914,Z5042,Z914,Z914⟩,⟨Z1951,Z6042,Z1951,Z1951⟩,⟨Z2900,(R Z6929 u47 47),Z2900,Z2900⟩⟩,⟨⟨Z228,Z4249,Z228,Z228⟩,⟨(R u86 Z1123 86),Z5311,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z2233,(R Z6274 u108 108),Z2233,Z2233⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7156,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z440,(R Z4536 u103 103),Z440,Z440⟩,⟨Z1338,Z5565,Z1338,Z1338⟩,⟨Z2607,(R Z6474 u108 108),Z2607,Z2607⟩,⟨Z3352,(R (R Z7289 u64 64) u110 110),Z3352,Z3352⟩⟩,⟨⟨(R u78 Z683 78),Z4725,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1712,Z5834,Z1712,Z1712⟩,⟨(R u53 Z2736 53),Z6714,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3675,(R Z7549 u47 47),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z3930 u103 103),(R (R Z7841 u47 47) u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨Z970,(R Z5197 u103 103),Z970,Z970⟩,⟨Z2030,(R Z6100 u64 64),Z2030,Z2030⟩,⟨(R u57 Z2926 57),(R Z6982 u30 30),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z304,Z4302,Z304,Z304⟩,⟨Z1162,(R Z5369 u103 103),Z1162,Z1162⟩,⟨(R Z2319 u47 47),Z6317,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R Z3101 u108 108),Z7182,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R Z517 u27 27),Z4609,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u32 Z1406 32),(R Z5654 u103 103),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2661,Z6525,Z2661,Z2661⟩,⟨Z3412,Z7386,Z3412,Z3412⟩⟩,⟨⟨(R u31 Z708 31),Z4934,(R u31 Z708 31),(R u31 Z708 31)⟩,⟨Z1776,Z5867,Z1776,Z1776⟩,⟨Z2753,Z6746,Z2753,Z2753⟩,⟨Z3729,(R Z7625 u108 108),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4077 u103 103),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u68 Z1010 68),Z5249,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2083,Z6173,Z2083,Z2083⟩,⟨(R u121 Z2943 121),(R (R Z7031 u47 47) u110 110),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4402,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u86 Z1211 86),Z5410,(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R u112 Z2434 112),Z6353,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨(R (R Z3181 u30 30) u64 64),Z7220,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u4 Z561 4),Z4644,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1498,Z5706,Z1498,Z1498⟩,⟨Z2681,(R Z6562 u30 30),Z2681,Z2681⟩,⟨Z3489,(R Z7433 u64 64),Z3489,Z3489⟩⟩,⟨⟨Z746,Z4971,Z746,Z746⟩,⟨(R u4 Z1828 4),Z5954,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 (R u86 Z2789 86) 117),(R (R Z6847 u30 30) u64 64),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩,⟨Z3784,(R (R Z7684 u64 64) u110 110),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3833,(R (R (R Z7762 u30 30) u64 64) u108 108),(R u1 Z13 1)⟩,⟨Z859,Z5021,Z859,Z859⟩,⟨(R u117 Z1917 117),(R Z6014 u110 110),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2881 u64 64),Z6905,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u1 Z186 1),Z4120,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u86 Z1105 86),Z5298,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R (R u106 Z2186 106) u108 108),Z6237,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u57 Z3000 57),(R Z7114 u110 110),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4499,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1310 u30 30),(R Z5540 u103 103),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6428,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R u112 Z3307 112),(R Z7275 u47 47),(R u112 Z3307 112),(R u112 Z3307 112)⟩⟩,⟨⟨(R u78 Z629 78),Z4701,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u32 (R u31 Z1612 31) 32),Z5809,(R u32 (R u31 Z1612 31) 32),(R u32 (R u31 Z1612 31) 32)⟩,⟨Z2716,(R (R Z6676 u108 108) u110 110),Z2716,Z2716⟩,⟨Z3619,(R Z7481 u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3877,(R (R Z7827 u47 47) u110 110),(R u65 Z33 65)⟩,⟨(R Z941 u27 27),Z5046,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1963,Z6053,Z1963,Z1963⟩,⟨Z2904,Z6939,Z2904,Z2904⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),(R Z4272 u103 103),(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨(R u86 Z1127 86),Z5331,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R Z2238 u108 108),Z6286,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3052,Z7161,Z3052,Z3052⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4541 u103 103),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u91 Z1375 91),Z5575,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2613,(R Z6492 u64 64),Z2613,Z2613⟩,⟨Z3359,Z7295,Z3359,Z3359⟩⟩,⟨⟨(R u78 Z690 78),Z4730,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R Z1738 u42 42),Z5855,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u117 Z2740 117),Z6725,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3686,(R Z7575 u47 47),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3955,(R (R (R Z7845 u64 64) u108 108) u110 110),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z980 4),Z5206,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2046,(R Z6129 u30 30),Z2046,Z2046⟩,⟨(R u121 Z2931 121),(R (R Z6998 u30 30) u47 47),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z321,Z4308,Z321,Z321⟩,⟨(R Z1176 u95 95),Z5386,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2336,Z6328,Z2336,Z2336⟩,⟨Z3105,(R Z7187 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u91 Z529 91),Z4617,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R Z1418 u27 27),Z5676,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2667,(R Z6537 u30 30),Z2667,Z2667⟩,⟨Z3418,(R (R Z7394 u64 64) u110 110),Z3418,Z3418⟩⟩,⟨⟨Z716,Z4940,Z716,Z716⟩,⟨Z1794,Z5871,Z1794,Z1794⟩,⟨(R u53 Z2758 53),(R Z6761 u47 47),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3735,(R Z7639 u110 110),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4088,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u68 Z1016 68),(R Z5260 u103 103),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u57 Z2100 57),Z6185,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2947 57),(R Z7036 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4409,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u86 Z1224 86),Z5416,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2446,Z6369,Z2446,Z2446⟩,⟨Z3206,(R Z7228 u30 30),Z3206,Z3206⟩⟩,⟨⟨(R u68 Z574 68),Z4673,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u86 (R u78 Z1534 78) 86),(R Z5727 u103 103),(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨Z2693,(R Z6609 u108 108),Z2693,Z2693⟩,⟨Z3498,(R Z7439 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R Z754 u95 95),Z4976,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u4 Z1837 4),Z5966,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2809 53),(R Z6866 u47 47),(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3791,(R (R Z7696 u30 30) u64 64),Z3791,Z3791⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3841,(R Z7802 u64 64),(R u1 Z18 1)⟩,⟨(R Z887 u22 22),Z5026,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1937,Z6022,Z1937,Z1937⟩,⟨Z2890,(R Z6913 u110 110),Z2890,Z2890⟩⟩,⟨⟨(R u65 Z207 65),(R Z4212 u103 103),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u86 Z1114 86),Z5303,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2191,Z6249,Z2191,Z2191⟩,⟨(R u57 Z3011 57),(R (R Z7133 u30 30) u110 110),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4505,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1315,Z5555,Z1315,Z1315⟩,⟨Z2581,Z6442,Z2581,Z2581⟩,⟨Z3321,(R Z7280 u47 47),Z3321,Z3321⟩⟩,⟨⟨(R u78 Z634 78),Z4713,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1659,Z5813,Z1659,Z1659⟩,⟨(R u53 Z2722 53),(R (R Z6688 u64 64) u108 108),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3635,(R (R Z7485 u64 64) u110 110),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3881,(R Z7832 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u91 Z948 91),Z5050,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1973,(R Z6062 u30 30),Z1973,Z1973⟩,⟨Z2908,Z6944,Z2908,Z2908⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z4284,(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨(R u31 Z1134 31),Z5336,(R u31 Z1134 31),(R u31 Z1134 31)⟩,⟨Z2252,Z6298,Z2252,Z2252⟩,⟨(R Z3075 u64 64),(R (R Z7169 u64 64) u110 110),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4549 u103 103),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R (R u91 Z1388 91) u95 95),Z5579,(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨Z2639,Z6505,Z2639,Z2639⟩,⟨Z3376,(R Z7303 u110 110),Z3376,Z3376⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4923,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u106 Z1749 106),Z5859,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u117 Z2744 117),Z6734,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3692,(R (R Z7594 u30 30) u47 47),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3970,(R (R Z7851 u64 64) u110 110),(R u4 Z145 4)⟩,⟨(R u4 Z987 4),Z5226,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u112 Z2067 112),(R Z6149 u108 108),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u121 Z2935 121),(R Z7019 u47 47),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z332 u103 103),Z4376,(R Z332 u103 103),(R Z332 u103 103)⟩,⟨(R Z1180 u95 95),Z5393,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R Z2346 u110 110),(R Z6336 u110 110),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7195,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z541,Z4628,Z541,Z541⟩,⟨(R u91 Z1430 91),Z5682,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2671,(R Z6546 u30 30),Z2671,Z2671⟩,⟨Z3425,Z7409,Z3425,Z3425⟩⟩,⟨⟨Z732,Z4947,Z732,Z732⟩,⟨(R Z1814 u103 103),Z5894,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2781 117),(R Z6792 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3741,(R Z7645 u30 30),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4100,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u53 Z1043 53),(R Z5266 u103 103),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6205,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2953 57),(R Z7048 u108 108),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4420,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5524,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u112 Z2490 112),(R Z6381 u108 108),(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨Z3243,(R Z7238 u30 30),Z3243,Z3243⟩⟩,⟨⟨(R u68 Z586 68),Z4681,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u86 (R u78 Z1546 78) 86),(R Z5746 u103 103),(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨Z2700,Z6630,Z2700,Z2700⟩,⟨Z3506,(R (R Z7448 u30 30) u108 108),Z3506,Z3506⟩⟩,⟨⟨(R u32 Z766 32),Z4994,(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R u68 Z1854 68),Z5974,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2820 53),(R Z6873 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3797,(R (R Z7724 u47 47) u108 108),Z3797,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3860,(R (R Z7814 u64 64) u110 110),(R u65 Z25 65)⟩,⟨(R u86 Z897 86),Z5032,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1945,Z6034,Z1945,Z1945⟩,⟨Z2894,Z6917,Z2894,Z2894⟩⟩,⟨⟨(R u65 Z214 65),Z4240,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u86 Z1118 86),Z5307,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R Z2210 u47 47),Z6265,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z3028 121),(R Z7151 u64 64),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4520 u103 103),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1328,Z5561,Z1328,Z1328⟩,⟨Z2585,(R Z6454 u30 30),Z2585,Z2585⟩,⟨Z3337,(R Z7285 u108 108),Z3337,Z3337⟩⟩,⟨⟨Z651,Z4719,Z651,Z651⟩,⟨(R u65 Z1698 65),Z5824,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2729 53),(R Z6701 u47 47),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3642,(R Z7502 u30 30),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3885,(R (R Z7837 u47 47) u110 110),(R u68 (R u65 Z64 65) 68)⟩,⟨Z956,Z5054,Z956,Z956⟩,⟨Z1984,(R Z6081 u108 108),Z1984,Z1984⟩,⟨(R u57 Z2914 57),(R Z6968 u47 47),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z290,Z4296,Z290,Z290⟩,⟨(R u31 Z1146 31),Z5354,(R u31 Z1146 31),(R u31 Z1146 31)⟩,⟨(R (R Z2268 u42 42) u48 48),Z6305,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3093,Z7173,Z3093,Z3093⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z4597,(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨(R (R u91 Z1392 91) u95 95),Z5583,(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨Z2649,(R Z6514 u108 108),Z2649,Z2649⟩,⟨Z3384,(R Z7329 u47 47),Z3384,Z3384⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4929,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1761,Z5863,Z1761,Z1761⟩,⟨(R u117 Z2749 117),Z6741,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3722,(R Z7620 u47 47),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z4065,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u68 Z1002 68),Z5231,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2072,Z6164,Z2072,Z2072⟩,⟨(R u121 Z2939 121),Z7025,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z339 4),Z4389,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u32 Z1200 32),Z5406,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u112 Z2428 112),Z6342,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7199 u47 47),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4636,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1464,Z5696,Z1464,Z1464⟩,⟨Z2675,(R (R Z6554 u30 30) u110 110),Z2675,Z2675⟩,⟨Z3470,Z7421,Z3470,Z3470⟩⟩,⟨⟨Z738,Z4951,Z738,Z738⟩,⟨Z1818,(R Z5914 u30 30),Z1818,Z1818⟩,⟨(R u117 Z2785 117),Z6823,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3775,(R Z7666 u64 64),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4108,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z5282,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u121 Z2125 121),(R Z6214 u108 108),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7077 u108 108),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4479,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5529,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u112 (R (R Z2503 u108 108) u110 110) 112),(R Z6398 u64 64),(R u112 (R (R Z2503 u108 108) u110 110) 112),(R u112 (R (R Z2503 u108 108) u110 110) 112)⟩,⟨(R Z3260 u95 95),Z7246,(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩,⟨⟨Z615,Z4688,Z615,Z615⟩,⟨(R u32 (R u31 Z1561 31) 32),(R Z5750 u103 103),(R u32 (R u31 Z1561 31) 32),(R u32 (R u31 Z1561 31) 32)⟩,⟨Z2705,Z6645,Z2705,Z2705⟩,⟨Z3566,(R Z7471 u47 47),Z3566,Z3566⟩⟩,⟨⟨(R u112 (R u78 Z788 78) 112),Z4999,(R u112 (R u78 Z788 78) 112),(R u112 (R u78 Z788 78) 112)⟩,⟨Z1871,Z5985,Z1871,Z1871⟩,⟨(R u117 Z2834 117),(R (R Z6882 u47 47) u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩,⟨Z3803,(R (R Z7747 u30 30) u64 64),Z3803,Z3803⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29361 ok29361)
