import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s43854 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375405) (lf 122058542907454) (lf 90117)) (node (lf 794653) (lf 113258623926350) (lf 794653) (lf 794653)) (node (lf 14161633475) (lf 9150503897146556252218) (lf 14161633475) (lf 14161633475)) (node (lf 13282196222757367775272) (lf 1022438075651555408) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1384581) (lf 3244381) (lf 1384581) (lf 1384581)) (node (lf 12416524453) (lf 783713199668314140) (lf 12416524453) (lf 12416524453)) (node (lf 13893198019) (lf 1135032458745249888) (lf 13893198019) (lf 13893198019)) (node (lf 17248936113) (lf 5682272792713718054926) (lf 17248936113) (lf 17248936113))) (node (node (lf 3288473613) (lf 95666571690012) (lf 3288473613) (lf 3288473613)) (node (lf 131403384938639) (lf 1117004865827602460) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027448465) (lf 124809469132820) (lf 14027448465) (lf 14027448465)) (node (lf 2023655) (lf 990895282047385620) (lf 2023655) (lf 2023655))) (node (node (lf 32437673631771) (lf 94566926172204) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711622825) (lf 9371981904228622581790) (lf 16711622825) (lf 16711622825)) (node (lf 12839492372788972978204) (lf 855780692867924016) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 141304359002361) (lf 1153029267752779812) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1597573) (lf 3359035) (lf 122060556173404) (lf 1597573)) (node (lf 29140078370853) (lf 136348502523990) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412634141899923931268) (lf 927853679867445324) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 893027) (lf 5460875833932270125068) (lf 893027) (lf 893027))) (node (node (lf 9597722763) (lf 3342697) (lf 9597722763) (lf 9597722763)) (node (lf 11745452195) (lf 918828887084204060) (lf 11745452195) (lf 11745452195)) (node (lf 121510062301387) (lf 1022407284762116108) (lf 121510062301387) (lf 121510062301387)) (node (lf 974947) (lf 999890386271125518) (lf 974947) (lf 974947))) (node (node (lf 3422740499) (lf 6040027141) (lf 3422740499) (lf 3422740499)) (node (lf 11879702673) (lf 138546787303452) (lf 11879702673) (lf 11879702673)) (node (lf 16443482329) (lf 138003608682518) (lf 16443482329) (lf 16443482329)) (node (lf 136905641107641) (lf 999883789738131478) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 102265185853578) (lf 95666572099630) (lf 102265185853578) (lf 102265185853578)) (node (lf 105015911211163) (lf 1035922479141093420) (lf 105015911211163) (lf 105015911211163)) (node (lf 843875) (lf 1022431476971077688) (lf 843875) (lf 843875)) (node (lf 3260681) (lf 140752387883046) (lf 3260681) (lf 3260681)))) (node (node (node (lf 565253) (lf 3293509) (lf 140752388128836) (lf 565253)) (node (lf 56628003282983) (lf 126450683084805) (lf 56628003282983) (lf 56628003282983)) (node (lf 4899528773) (lf 1135020364117262414) (lf 4899528773) (lf 4899528773)) (node (lf 1859787) (lf 999883789067042828) (lf 1859787) (lf 1859787))) (node (node (lf 112711552835723) (lf 3424633) (lf 112711552835723) (lf 112711552835723)) (node (lf 97318390292621) (lf 95663954444316) (lf 97318390292621) (lf 97318390292621)) (node (lf 12322920481182758551566) (lf 1022399588314824718) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 2056419) (lf 1153029266276384782) (lf 2056419) (lf 2056419))) (node (node (lf 10182836929063844724740) (lf 136347495137287) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 31339638464533) (lf 1144039658134208540) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104419557713788998) (lf 1044959918455324698) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2089211) (lf 1153011674895384602) (lf 2089211) (lf 2089211))) (node (node (lf 2080563215) (lf 125351036878855) (lf 2080563215) (lf 2080563215)) (node (lf 8523341883) (lf 1035923578652639278) (lf 8523341883) (lf 8523341883)) (node (lf 128108474179749) (lf 124809066807384) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227925) (lf 999903582692556848) (lf 3227925) (lf 3227925)))) (node (node (node (lf 335877) (lf 3342673) (lf 335877) (lf 335877)) (node (lf 2751782949) (lf 1135032459349426276) (lf 2751782949) (lf 2751782949)) (node (lf 15638012101) (lf 139646433230934) (lf 15638012101) (lf 15638012101)) (node (lf 8523735087) (lf 990895281510514700) (lf 8523735087) (lf 8523735087))) (node (node (lf 113810124972175) (lf 3473791) (lf 113810124972175) (lf 113810124972175)) (node (lf 34637904994319) (lf 139646432870428) (lf 34637904994319) (lf 34637904994319)) (node (lf 8781650092566125297862) (lf 140754333843470) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2040053) (lf 7231862348601457147924) (lf 2040053) (lf 2040053))) (node (node (lf 204823) (lf 86870344810526) (lf 204823) (lf 204823)) (node (lf 12819161239) (lf 918821191845249054) (lf 12819161239) (lf 12819161239)) (node (lf 12765696388745191374922) (lf 1022413883576811558) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 2089087) (lf 1153025968546758682) (lf 2089087) (lf 2089087))) (node (node (lf 122608365592719) (lf 1116994971095728186) (lf 122608365592719) (lf 122608365592719)) (node (lf 17114325151) (lf 113256140750900) (lf 17114325151) (lf 17114325151)) (node (lf 131407143297191) (lf 1044959920871243838) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211553) (lf 122058408656952) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 155655) (lf 3522861) (lf 122058945560644) (lf 155655)) (node (lf 1335331) (lf 1117005966212005966) (lf 1335331) (lf 1335331)) (node (lf 55530505183301) (lf 102261024538682) (lf 55530505183301) (lf 55530505183301)) (node (lf 16712016103) (lf 1022438076188426328) (lf 16712016103) (lf 16712016103))) (node (node (lf 1646737) (lf 3473761) (lf 1646737) (lf 1646737)) (node (lf 15637881001) (lf 927828389891653660) (lf 15637881001) (lf 15637881001)) (node (lf 44535388921925) (lf 1144040757645852768) (lf 44535388921925) (lf 44535388921925)) (node (lf 15638077617) (lf 999881590177972238) (lf 15638077617) (lf 15638077617))) (node (node (lf 5436219409) (lf 9060122652) (lf 5436219409) (lf 5436219409)) (node (lf 8781442908838841073806) (lf 113255738097692) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1728595) (lf 1022407285433204758) (lf 1728595) (lf 1728595)) (node (lf 13872496543863466164280) (lf 8117423157731438084116) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 50031738724379) (lf 1035922481221517356) (lf 50031738724379) (lf 50031738724379)) (node (lf 32439015923739) (lf 1144008871808237612) (lf 32439015923739) (lf 32439015923739)) (node (lf 17047478478) (lf 1022435874480783408) (lf 17047478478) (lf 17047478478)) (node (lf 141304291885304) (lf 846773498109362214) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 1597575) (lf 3506491) (lf 140753059151976) (lf 1597575)) (node (lf 88253503491431971867082756) (lf 9060483162) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 56630687948871) (lf 1117004865827717196) (lf 56630687948871) (lf 56630687948871)) (node (lf 909411) (lf 1152999579327774732) (lf 909411) (lf 909411))) (node (node (lf 10403045515) (lf 3506539) (lf 10403045515) (lf 10403045515)) (node (lf 12550758539) (lf 94564442800156) (lf 12550758539) (lf 12550758539)) (node (lf 121510062301381) (lf 103363489062924) (lf 121510062301381) (lf 121510062301381)) (node (lf 811059) (lf 999895883829346318) (lf 811059) (lf 811059))) (node (node (lf 12013707411) (lf 6442680325) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 126450683035676) (lf 1466419) (lf 1466419)) (node (lf 16443449493) (lf 1022408385213284378) (lf 16443449493) (lf 16443449493)) (node (lf 136904835801273) (lf 846773497035620374) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 6241361947) (lf 1116988374025961518) (lf 6241361947) (lf 6241361947)) (node (lf 9224218816401005428890) (lf 9371972904725949218860) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1892579) (lf 1044959920468590648) (lf 1892579) (lf 1892579)) (node (lf 3195149) (lf 8560118009296671146032) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1613957) (lf 3227975) (lf 140752388227152) (lf 1613957)) (node (lf 10847144904496058220550) (lf 136348368306272) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5436416069) (lf 1135020364117311566) (lf 5436416069) (lf 5436416069)) (node (lf 1126030763894587562) (lf 999889286625263628) (lf 1126030763894587562) (lf 1126030763894587562))) (node (node (lf 7527046280383705464964) (lf 3219847) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915728511141) (lf 1135002771930857500) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912858300559) (lf 1022413881966198798) (lf 114912858300559) (lf 114912858300559)) (node (lf 1859763) (lf 140752387686414) (lf 1859763) (lf 1859763))) (node (node (lf 1237015) (lf 138546786828295) (lf 1237015) (lf 1237015)) (node (lf 11363716797751741415444) (lf 1135043453861691420) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 53332287348809) (lf 1022418281489170468) (lf 53332287348809) (lf 53332287348809)) (node (lf 14020088513050675347548) (lf 846777895350632474) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 34636696870935) (lf 138547391594548) (lf 34636696870935) (lf 34636696870935)) (node (lf 34638576082975) (lf 1026916379263762478) (lf 34638576082975) (lf 34638576082975)) (node (lf 9003056068993060733092) (lf 14899708003) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3162391) (lf 999907980739133488) (lf 3162391) (lf 3162391)))) (node (node (node (lf 598033) (lf 3490135) (lf 598033) (lf 598033)) (node (lf 3288670245) (lf 1144039658738401380) (lf 3288670245) (lf 3288670245)) (node (lf 8560262142083443769540) (lf 1135033558256894038) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1958095) (lf 8117423153333391573004) (lf 1958095) (lf 1958095))) (node (node (lf 113811198828687) (lf 8926183431) (lf 113811198828687) (lf 113811198828687)) (node (lf 91277957943850287122169870) (lf 102260621656092) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8781650092566125265038) (lf 1022408384810631188) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2023543) (lf 846773496901402644) (lf 2023543) (lf 2023543))) (node (node (lf 3825410069) (lf 86870479077406) (lf 3825410069) (lf 3825410069)) (node (lf 855785096216887446) (lf 9371873817837565493278) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 12765696388194831515674) (lf 1022424878693253158) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1720444884832075838) (lf 140752387784730) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 999903581552459918) (lf 112159112216652) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 516153) (lf 126450683002932) (lf 516153) (lf 516153)) (node (lf 8781695141208057757862) (lf 1022435875822960708) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3178789) (lf 1153025970560024632) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 548875) (lf 3309873) (lf 140750777450566) (lf 548875)) (node (lf 11208532131) (lf 8926216278) (lf 11208532131) (lf 11208532131)) (node (lf 11953940561512800755716) (lf 1135009369000984634) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 16712016101) (lf 124809469722716) (lf 16712016101) (lf 16712016101))) (node (node (lf 7379454317793767374980) (lf 3391845) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3959791659) (lf 1026907583170199580) (lf 3959791659) (lf 3959791659)) (node (lf 51132458688525) (lf 9371981942711529554020) (lf 51132458688525) (lf 51132458688525)) (node (lf 130857454665904) (lf 846761401870663694) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 11879456909) (lf 112159246352412) (lf 11879456909) (lf 11879456909)) (node (lf 1450033) (lf 1117005965339246620) (lf 1450033) (lf 1450033)) (node (lf 1728707) (lf 124807187447830) (lf 1728707) (lf 1728707)) (node (lf 141303956299961) (lf 999920073488171028) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 85232590831888008332066826) (lf 1144008872412823596) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11585104749883086422042) (lf 9371864818334892130348) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 139652943691934) (lf 140749300326448) (lf 139652943691934) (lf 139652943691934)) (node (lf 3260675) (lf 7969822193439333613606) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1335443) (lf 3408193) (lf 999917877283455038) (lf 1335443)) (node (lf 125905692565667) (lf 136348368306266) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821735768226848774) (lf 1117004865827766348) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 811083) (lf 7010429357724455305228) (lf 811083) (lf 811083))) (node (node (lf 13624369291) (lf 3359091) (lf 13624369291) (lf 13624369291)) (node (lf 26941055082509) (lf 1135001672419213340) (lf 26941055082509) (lf 26941055082509)) (node (lf 990906280989769924) (lf 1022425976460066828) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2056437) (lf 999900281875922958) (lf 2056437) (lf 2056437))) (node (node (lf 14161207443) (lf 125351036682245) (lf 14161207443) (lf 14161207443)) (node (lf 3959840803) (lf 125351037239324) (lf 3959840803) (lf 3959840803)) (node (lf 16443285653) (lf 124807187480602) (lf 16443285653) (lf 16443285653)) (node (lf 9187586568371679461560) (lf 855787293360242710) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1946329101) (lf 102263507337268) (lf 1946329101) (lf 1946329101)) (node (lf 138551150198956) (lf 95663954493486) (lf 138551150198956) (lf 138551150198956)) (node (lf 59930430971941) (lf 138001461510206) (lf 59930430971941) (lf 59930430971941)) (node (lf 3162383) (lf 891816092124102704) (lf 3162383) (lf 3162383)))) (node (node (node (lf 319495) (lf 3457357) (lf 140753059430504) (lf 319495)) (node (lf 127005338443943) (lf 139646433230853) (lf 127005338443943) (lf 127005338443943)) (node (lf 7047094345) (lf 6443188310) (lf 7047094345) (lf 7047094345)) (node (lf 8389501005) (lf 7010555458514021908492) (lf 8389501005) (lf 8389501005))) (node (node (lf 43432789811215) (lf 3441021) (lf 43432789811215) (lf 43432789811215)) (node (lf 846773498580123812) (lf 113254932578332) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 122609573945487) (lf 1022424877082640398) (lf 122609573945487) (lf 122609573945487)) (node (lf 8389599349) (lf 999881590580625428) (lf 8389599349) (lf 8389599349))) (node (node (lf 10256777031044749778950) (lf 139647037456412) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12819308711) (lf 9371720695450234617886) (lf 12819308711) (lf 12819308711)) (node (lf 66526963769369) (lf 1022424878559035428) (lf 66526963769369) (lf 66526963769369)) (node (lf 14020088513050675347548) (lf 855787293628678170) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 105014032031895) (lf 927843786745823290) (lf 105014032031895) (lf 105014032031895)) (node (lf 12819325103) (lf 1144009971320225838) (lf 12819325103) (lf 12819325103)) (node (lf 57731273252903) (lf 17181409379) (lf 57731273252903) (lf 57731273252903)) (node (lf 3293463) (lf 8117540266714912718896) (lf 3293463) (lf 3293463)))) (node (node (node (lf 79791760605869320014184452) (lf 3277145) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 7046832169) (lf 1144040758250029158) (lf 7046832169) (lf 7046832169)) (node (lf 6107537483) (lf 126450683084890) (lf 6107537483) (lf 6107537483)) (node (lf 16040911023) (lf 8560262104693537964044) (lf 16040911023) (lf 16040911023))) (node (node (lf 7600842271574581174406) (lf 86863432089605) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 97318524477583) (lf 1116994970222805020) (lf 97318524477583) (lf 97318524477583)) (node (lf 53331750412361) (lf 124807187431444) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523800679) (lf 846777894947979284) (lf 8523800679) (lf 8523800679))) (node (node (lf 5973155865) (lf 1134993976442454046) (lf 5973155865) (lf 5973155865)) (node (lf 1107989974287171734) (lf 1134993975838195742) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 53332555816989) (lf 1022438072832983078) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304358887647) (lf 7010555471708161441828) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 253977) (lf 112159246516300) (lf 253977) (lf 253977)) (node (lf 1597507) (lf 126450683084852) (lf 1597507) (lf 1597507)) (node (lf 57731273498697) (lf 140752723673156) (lf 57731273498697) (lf 57731273498697)) (node (lf 3162407) (lf 8560262128882793775160) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473717) (lf 140751448539216) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 125353386082390) (lf 12013854883) (lf 12013854883)) (node (lf 13758963909) (lf 1135009369001033786) (lf 13758963909) (lf 13758963909)) (node (lf 16712016073) (lf 127558584352872) (lf 16712016073) (lf 16712016073))) (node (node (lf 2885787659) (lf 3457383) (lf 2885787659) (lf 2885787659)) (node (lf 11745468587) (lf 1144001175226662940) (lf 11745468587) (lf 11745468587)) (node (lf 51132458639373) (lf 1022395190134030348) (lf 51132458639373) (lf 51132458639373)) (node (lf 958563) (lf 6789140487533087719438) (lf 958563) (lf 958563))) (node (node (lf 1543675923) (lf 5771591685) (lf 1543675923) (lf 1543675923)) (node (lf 97318524526761) (lf 6443155484) (lf 97318524526761) (lf 97318524526761)) (node (lf 14564352149) (lf 1022431474689376278) (lf 14564352149) (lf 14564352149)) (node (lf 141303956283609) (lf 6493947550754970746902) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 102815008776331) (lf 927837189676056622) (lf 102815008776331) (lf 102815008776331)) (node (lf 103916399648939) (lf 1035922479141011500) (lf 103916399648939) (lf 103916399648939)) (node (lf 6510288977) (lf 103366441852984) (lf 6510288977) (lf 6510288977)) (node (lf 3383707) (lf 140750106181670) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1089541) (lf 3178821) (lf 140752388079678) (lf 1089541)) (node (lf 1026913085091496068) (lf 125351037239301) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1035937878814244998) (lf 9371981929517390020684) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1958115) (lf 6493947545257412608012) (lf 1958115) (lf 1958115))) (node (node (lf 80999653353768227677749252) (lf 3539315) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11068532859376786292748) (lf 918829986595848220) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 990906280989720716) (lf 124809469067276) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2056439) (lf 122058408312846) (lf 2056439) (lf 2056439))) (node (node (lf 1220629) (lf 126452763508764) (lf 1220629) (lf 1220629)) (node (lf 1466515) (lf 139646433230876) (lf 1466515) (lf 1466515)) (node (lf 1098997070428668052) (lf 1022435873004388378) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 1040507) (lf 999907978994302998) (lf 1040507) (lf 1040507))) (node (node (lf 1302559) (lf 8926216244) (lf 1302559) (lf 1302559)) (node (lf 16912982188) (lf 918829987938271278) (lf 16912982188) (lf 16912982188)) (node (lf 107598678058756990325784612) (lf 124807858847814) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3293455) (lf 122058408591408) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1368199) (lf 3178833) (lf 1368199) (lf 1368199)) (node (lf 15503515811) (lf 1035953267547095140) (lf 15503515811) (lf 15503515811)) (node (lf 14564270279) (lf 125351037239382) (lf 14564270279) (lf 14564270279)) (node (lf 8523735143) (lf 999900281741705228) (lf 8523735143) (lf 8523735143))) (node (node (lf 81605370723237347941498886) (lf 3359103) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 846773498580074636) (lf 125351036878876) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 122609439694991) (lf 1022438071222370318) (lf 122609439694991) (lf 122609439694991)) (node (lf 8389566517) (lf 1153006176934510612) (lf 8389566517) (lf 8389566517))) (node (node (lf 10671546515) (lf 837756401035460638) (lf 10671546515) (lf 10671546515)) (node (lf 16577405095) (lf 1144001175226843166) (lf 16577405095) (lf 16577405095)) (node (lf 16711885001) (lf 1022438072698765348) (lf 16711885001) (lf 16711885001)) (node (lf 1153060609606975708) (lf 990895282450038810) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 122608365592731) (lf 102261024309255) (lf 122608365592731) (lf 122608365592731)) (node (lf 140200551866543) (lf 9372080992216517935150) (lf 140200551866543) (lf 140200551866543)) (node (lf 131407277777063) (lf 1022425979815510078) (lf 131407277777063) (lf 131407277777063)) (node (lf 3244315) (lf 1153049059767681072) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1384583) (lf 3440987) (lf 1384583) (lf 1384583)) (node (lf 11879653543) (lf 1144050653854679160) (lf 11879653543) (lf 11879653543)) (node (lf 6107521035) (lf 1035953265466703962) (lf 6107521035) (lf 6107521035)) (node (lf 17248936169) (lf 846758103335731214) (lf 17248936169) (lf 17248936169))) (node (node (lf 139279) (lf 94560953008133) (lf 139279) (lf 139279)) (node (lf 131403519221903) (lf 112156226453532) (lf 131403519221903) (lf 131403519221903)) (node (lf 12396644407632368042000) (lf 1022425976996937748) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16712130791) (lf 1153022669609173012) (lf 16712130791) (lf 16712130791))) (node (node (lf 12416393365) (lf 94566925893676) (lf 12416393365) (lf 12416393365)) (node (lf 8120639541) (lf 1134993975838244894) (lf 8120639541) (lf 8120639541)) (node (lf 68725987057741) (lf 1022418282294476848) (lf 68725987057741) (lf 68725987057741)) (node (lf 9445881521099734106302) (lf 8560118002699601379364) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 237593) (lf 1135019265209892940) (lf 237593) (lf 237593)) (node (lf 13356277955) (lf 1144039658134208564) (lf 13356277955) (lf 13356277955)) (node (lf 66527500738633) (lf 124809469542470) (lf 66527500738633) (lf 66527500738633)) (node (lf 3309863) (lf 891817192441036862) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 155653) (lf 3391789) (lf 1044939579771912254) (lf 155653)) (node (lf 794649) (lf 113258758144078) (lf 794649) (lf 794649)) (node (lf 8338874188302428700867) (lf 9371864826031473524794) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13282196222757233557544) (lf 124809469624400) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 1646725) (lf 3318163) (lf 1646725) (lf 1646725)) (node (lf 15637749925) (lf 86864908501020) (lf 15637749925) (lf 15637749925)) (node (lf 13893197963) (lf 1144039658134208608) (lf 13893197963) (lf 13893197963)) (node (lf 16040730801) (lf 6493929531958414721038) (lf 16040730801) (lf 16040730801))) (node (node (lf 5435957261) (lf 3489890309) (lf 5435957261) (lf 5435957261)) (node (lf 131404458745999) (lf 1135019264605519900) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027432137) (lf 1044959918052671508) (lf 14027432137) (lf 14027432137)) (node (lf 2039929) (lf 122058408362004) (lf 2039929) (lf 2039929))) (node (node (lf 50029859676187) (lf 94566926204972) (lf 50029859676187) (lf 50029859676187)) (node (lf 16711622809) (lf 783720899605282860) (lf 16711622809) (lf 16711622809)) (node (lf 16980353229) (lf 1022424879364341808) (lf 16980353229) (lf 16980353229)) (node (lf 17249067261) (lf 999907979933827108) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1138823) (lf 3391803) (lf 1044956072446328924) (lf 1138823)) (node (lf 55528357437477) (lf 138547391594582) (lf 55528357437477) (lf 55528357437477)) (node (lf 1630279) (lf 112156629188684) (lf 1630279) (lf 1630279)) (node (lf 1007725) (lf 6051171644292049518604) (lf 1007725) (lf 1007725))) (node (node (lf 10403029131) (lf 3359083) (lf 10403029131) (lf 10403029131)) (node (lf 12550791339) (lf 927836086473162780) (lf 12550791339) (lf 12550791339)) (node (lf 114912724082829) (lf 1022408384273760268) (lf 114912724082829) (lf 114912724082829)) (node (lf 974931) (lf 1153012773601722382) (lf 974931) (lf 974931))) (node (node (lf 3422773267) (lf 8926216220) (lf 3422773267) (lf 3422773267)) (node (lf 11879686313) (lf 139646433148956) (lf 11879686313) (lf 11879686313)) (node (lf 14832836757) (lf 1044959918186889238) (lf 14832836757) (lf 14832836757)) (node (lf 141303956185305) (lf 1153006177068728342) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 102264984453258) (lf 1026916381478387758) (lf 102264984453258) (lf 102264984453258)) (node (lf 9224227824150620029098) (lf 1116987273641721900) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 811075) (lf 1022435875017654328) (lf 811075) (lf 811075)) (node (lf 3293449) (lf 846777896827027504) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1155205) (lf 3342661) (lf 140752388145222) (lf 1155205)) (node (lf 56628003266595) (lf 126452763508832) (lf 56628003266595) (lf 56628003266595)) (node (lf 5436416071) (lf 1026933971449806926) (lf 5436416071) (lf 5436416071)) (node (lf 1859755) (lf 1153006176397639692) (lf 1859755) (lf 1859755))) (node (node (lf 112711552868493) (lf 3449251) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915460059301) (lf 1026916379263352860) (lf 103915460059301) (lf 103915460059301)) (node (lf 12322920480632667160590) (lf 1022401787338113038) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2056403) (lf 1153030365788028942) (lf 2056403) (lf 2056403))) (node (node (lf 10182836931263069331460) (lf 136348502523932) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 11363716797751741530148) (lf 1117019159478976540) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 12618104419557713788950) (lf 140752723329050) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2056379) (lf 846773497304055834) (lf 2056379) (lf 2056379))) (node (node (lf 4228112407) (lf 126452763508788) (lf 4228112407) (lf 4228112407)) (node (lf 4228243487) (lf 1116988373153267758) (lf 4228243487) (lf 4228243487)) (node (lf 1099005867797004484) (lf 120958896332892) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3277077) (lf 1153025970023153712) (lf 3277077) (lf 3277077)))) (node (node (node (lf 598021) (lf 3359063) (lf 598021) (lf 598021)) (node (lf 3288670247) (lf 1144039658134208517) (lf 3288670247) (lf 3288670247)) (node (lf 14564335817) (lf 1135032458745249878) (lf 14564335817) (lf 14564335817)) (node (lf 7449731119) (lf 122058408296460) (lf 7449731119) (lf 7449731119))) (node (node (lf 113811198713999) (lf 3506559) (lf 113811198713999) (lf 113811198713999)) (node (lf 34637770743823) (lf 918836583665713180) (lf 34637770743823) (lf 34637770743823)) (node (lf 8191291231262545068174) (lf 1022399588717477908) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980549861) (lf 8117306064141126238228) (lf 16980549861) (lf 16980549861))) (node (node (lf 3825410071) (lf 86867861291013) (lf 3825410071) (lf 3825410071)) (node (lf 16577454247) (lf 9150503881753393463326) (lf 16577454247) (lf 16577454247)) (node (lf 12765696388745191374874) (lf 1022418281623388198) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1720444884832141422) (lf 1153040262198132762) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 855771350710796430) (lf 1135009369605242938) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 140200551768223) (lf 1035941170838618164) (lf 140200551768223) (lf 140200551768223)) (node (lf 135805189808295) (lf 140752723623998) (lf 135805189808295) (lf 135805189808295)) (node (lf 3244321) (lf 140750106329144) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 548871) (lf 3359023) (lf 140750643232836) (lf 548871)) (node (lf 2617548835) (lf 1135020364721520718) (lf 2617548835) (lf 2617548835)) (node (lf 11953832472922519257092) (lf 1116994970223034426) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15638257865) (lf 124809469689944) (lf 15638257865) (lf 15638257865))) (node (node (lf 1384601) (lf 3490145) (lf 1384601) (lf 1384601)) (node (lf 1400875) (lf 86867190202396) (lf 1400875) (lf 1400875)) (node (lf 51132727140427) (lf 1135043453861691488) (lf 51132727140427) (lf 51132727140427)) (node (lf 17248690353) (lf 1153003977508569102) (lf 17248690353) (lf 17248690353))) (node (node (lf 9731956877) (lf 102263507337244) (lf 9731956877) (lf 9731956877)) (node (lf 8781505959783715651726) (lf 113256140750876) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6107619411) (lf 1022408384944848918) (lf 6107619411) (lf 6107619411)) (node (lf 13872496543863466033208) (lf 1153025968144105492) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 50031738740763) (lf 1116987274514333740) (lf 50031738740763) (lf 50031738740763)) (node (lf 11585104751532957909034) (lf 837764095133827116) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14966964382) (lf 1022438073504071728) (lf 14966964382) (lf 14966964382)) (node (lf 3162371) (lf 999895885439959078) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1204363) (lf 3522875) (lf 1153029269497610302) (lf 1204363)) (node (lf 88255274378863047984037892) (lf 125353251864666) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98530627489893313900199942) (lf 1135019264605634636) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1007727) (lf 5682263784414951669772) (lf 1007727) (lf 1007727))) (node (node (lf 11476787339) (lf 3539307) (lf 11476787339) (lf 11476787339)) (node (lf 6862972516324592599178) (lf 1026915279751708700) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724033677) (lf 124807187365900) (lf 114912724033677) (lf 114912724033677)) (node (lf 679987) (lf 1153018271159943182) (lf 679987) (lf 679987))) (node (node (lf 14161191059) (lf 8926265372) (lf 14161191059) (lf 14161191059)) (node (lf 3959857203) (lf 136347495645212) (lf 3959857203) (lf 3959857203)) (node (lf 16443482309) (lf 1022413882771505178) (lf 16443482309) (lf 16443482309)) (node (lf 9445854497302812360920) (lf 7010555464011580047382) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 15944730714125) (lf 1116988373152940039) (lf 15944730714125) (lf 15944730714125)) (node (lf 9224227823600260169882) (lf 9371981911925203976236) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1859779) (lf 140752723574840) (lf 1859779) (lf 1859779)) (node (lf 3244301) (lf 1153022671488221232) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1105927) (lf 3260743) (lf 999920078051573848) (lf 1105927)) (node (lf 10847144907794660253702) (lf 136348502524000) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 5973286981) (lf 1144027563506270286) (lf 5973286981) (lf 5973286981)) (node (lf 8389501029) (lf 1153011673955860492) (lf 8389501029) (lf 8389501029))) (node (node (lf 918828891447050372) (lf 3375485) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97318390243469) (lf 1144009971319816220) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609573945543) (lf 1022418280012775438) (lf 122609573945543) (lf 122609573945543)) (node (lf 1728691) (lf 1153049057485979662) (lf 1728691) (lf 1728691))) (node (node (lf 10256524826167014998022) (lf 138547525812252) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12819308723) (lf 1144050653250650140) (lf 12819308723) (lf 12819308723)) (node (lf 66526963769431) (lf 103365099675684) (lf 66526963769431) (lf 66526963769431)) (node (lf 1711436586065756268) (lf 7231952423892539605018) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 34636696870927) (lf 139646903238708) (lf 34636696870927) (lf 34636696870927)) (node (lf 69823216705583) (lf 1035923578652721198) (lf 69823216705583) (lf 69823216705583)) (node (lf 1099004218327990436) (lf 15235530940) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3211543) (lf 1153030368069730352) (lf 3211543) (lf 3211543)))) (node (node (node (lf 335897) (lf 3178841) (lf 335897) (lf 335897)) (node (lf 3825541157) (lf 1117019160351539302) (lf 3825541157) (lf 3825541157)) (node (lf 1663051) (lf 1135043453861691478) (lf 1663051) (lf 1663051)) (node (lf 1958063) (lf 1153025967607234572) (lf 1958063) (lf 1958063))) (node (node (lf 6420178585566483398790) (lf 8926265351) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105015240155307) (lf 102261024309276) (lf 105015240155307) (lf 105015240155307)) (node (lf 8781650092016033906830) (lf 1022413882368851988) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8523817079) (lf 7010555462912068419604) (lf 8523817079) (lf 8523817079))) (node (node (lf 5972893717) (lf 1026907585385365534) (lf 5972893717) (lf 5972893717)) (node (lf 1107989974287270054) (lf 86867861749790) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1810525) (lf 1022425978204897318) (lf 1810525) (lf 1810525)) (node (lf 14093884496544902529086) (lf 1153012775078117412) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 999903581552427150) (lf 112159112249420) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 516145) (lf 139646433148980) (lf 516145) (lf 516145)) (node (lf 9076870067985174806694) (lf 1022438074846249028) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3195173) (lf 8560172056890246201400) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 286739) (lf 3375413) (lf 972891881338503248) (lf 286739)) (node (lf 11476967587) (lf 8926265430) (lf 11476967587) (lf 11476967587)) (node (lf 13758931139) (lf 1026922976333529146) (lf 13758931139) (lf 13758931139)) (node (lf 15638241481) (lf 138003609256028) (lf 15638241481) (lf 15638241481))) (node (node (lf 1138699) (lf 3424613) (lf 1138699) (lf 1138699)) (node (lf 3020251147) (lf 1035914782559158300) (lf 3020251147) (lf 3020251147)) (node (lf 51132727140421) (lf 9372063007504822370404) (lf 51132727140421) (lf 51132727140421)) (node (lf 140753461969072) (lf 7010456380421731205134) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 14026940557) (lf 113254932381701) (lf 14026940557) (lf 14026940557)) (node (lf 3288719405) (lf 1135020364117164060) (lf 3288719405) (lf 3288719405)) (node (lf 1728659) (lf 1022421579084578838) (lf 1728659) (lf 1728659)) (node (lf 136905775456473) (lf 1153042460818767892) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 85232590957989897477251090) (lf 95666437521454) (lf 85232590957989897477251090) (lf 85232590957989897477251090)) (node (lf 94905178124557991190806554) (lf 927836087681400876) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332555800657) (lf 140752723509296) (lf 53332555800657) (lf 53332555800657)) (node (lf 3416479) (lf 8560118003799113007142) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597587) (lf 3473729) (lf 1153040264614051902) (lf 1597587)) (node (lf 125905692598437) (lf 138547391594586) (lf 125905692598437) (lf 125905692598437)) (node (lf 127007486173379) (lf 1135019264605683788) (lf 127007486173379) (lf 127007486173379)) (node (lf 811051) (lf 8117234002149041668108) (lf 811051) (lf 811051))) (node (node (lf 7453250302387237781643) (lf 3391859) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926403915789) (lf 1144008871808172060) (lf 59926403915789) (lf 59926403915789)) (node (lf 936861435992506508) (lf 1022431474018287628) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2007267) (lf 8560117990604973473806) (lf 2007267) (lf 2007267))) (node (node (lf 12013756563) (lf 125353251864604) (lf 12013756563) (lf 12013756563)) (node (lf 3959840787) (lf 126450683084828) (lf 3959840787) (lf 3959840787)) (node (lf 1098999269854691524) (lf 1022424877887946778) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 9445854497302006923448) (lf 990895282181603350) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 6241361941) (lf 112159112134708) (lf 6241361941) (lf 6241361941)) (node (lf 16912982202) (lf 1144009971319865390) (lf 16912982202) (lf 16912982202)) (node (lf 57731139018789) (lf 107764756799556) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211535) (lf 936852088397889584) (lf 3211535) (lf 3211535)))) (node (node (node (lf 581639) (lf 3408207) (lf 581639) (lf 581639)) (node (lf 15503532199) (lf 139646903238752) (lf 15503532199) (lf 15503532199)) (node (lf 7047159881) (lf 126450683035734) (lf 7047159881) (lf 7047159881)) (node (lf 8389500973) (lf 1153018271025725452) (lf 8389500973) (lf 8389500973))) (node (node (lf 43433863667727) (lf 3473789) (lf 43433863667727) (lf 43433863667727)) (node (lf 792728653582860428) (lf 5771788316) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 131405666967695) (lf 1022425976594284558) (lf 131405666967695) (lf 131405666967695)) (node (lf 8121131109) (lf 846761402273316884) (lf 8121131109) (lf 8121131109))) (node (node (lf 10256777031044682629126) (lf 774706006252159006) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12819308695) (lf 783713203023888414) (lf 12819308695) (lf 12819308695)) (node (lf 12691792317210438467608) (lf 1022425978070679588) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 141304224719037) (lf 882808891392950298) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 122606218076311) (lf 102263507599418) (lf 122606218076311) (lf 122606218076311)) (node (lf 12819325087) (lf 9371972905825460846638) (lf 12819325087) (lf 12819325087)) (node (lf 108203214782563847118798918) (lf 17181728956) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3326231) (lf 1153040263674527792) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1106053) (lf 3342681) (lf 1106053) (lf 1106053)) (node (lf 7046897705) (lf 1135043454465704056) (lf 7046897705) (lf 7046897705)) (node (lf 5167996939) (lf 136347495694426) (lf 5167996939) (lf 5167996939)) (node (lf 17114718415) (lf 999920072951300108) (lf 17114718415) (lf 17114718415))) (node (node (lf 7600842271574514024582) (lf 86870344319004) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 131403519221927) (lf 1135009369000722460) (lf 131403519221927) (lf 131403519221927)) (node (lf 101553310987325458780586000) (lf 1022421578950361108) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523800663) (lf 7010591491709087449108) (lf 8523800663) (lf 8523800663))) (node (node (lf 10268893333) (lf 1144001175697211422) (lf 10268893333) (lf 10268893333)) (node (lf 1107989973884518550) (lf 1026907583170740254) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 68725718605901) (lf 124809469280294) (lf 68725718605901) (lf 68725718605901)) (node (lf 141304358756543) (lf 8560081973902582349860) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 6509813785) (lf 1026932874152804428) (lf 6509813785) (lf 6509813785)) (node (lf 4765294659) (lf 136347495694388) (lf 4765294659) (lf 4765294659)) (node (lf 57731273498665) (lf 1022431477910601798) (lf 57731273498665) (lf 57731273498665)) (node (lf 3211559) (lf 1153042463234687032) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138821) (lf 3522869) (lf 990910677894529112) (lf 1138821)) (node (lf 8338730055520019054755) (lf 126452763508822) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907840344261) (lf 1144016568389992506) (lf 125907840344261) (lf 125907840344261)) (node (lf 16712016041) (lf 17181687907) (lf 16712016041) (lf 16712016041))) (node (node (lf 1812062219) (lf 3211625) (lf 1812062219) (lf 1812062219)) (node (lf 11611234467) (lf 783720896249823260) (lf 11611234467) (lf 11611234467)) (node (lf 100344827939109294114947140) (lf 1022398488668962828) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 958547) (lf 846766899428884494) (lf 958547) (lf 958547))) (node (node (lf 1812111379) (lf 8926183452) (lf 1812111379) (lf 1812111379)) (node (lf 97318524526737) (lf 125351037157404) (lf 97318524526737) (lf 97318524526737)) (node (lf 14832787605) (lf 1022435872735952918) (lf 14832787605) (lf 14832787605)) (node (lf 141303956283577) (lf 6789095455934860443670) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 837756402512576650) (lf 95666437799982) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 103916399648923) (lf 1144008871808516140) (lf 103916399648923) (lf 103916399648923)) (node (lf 1585320401323098192) (lf 124807187726392) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3178761) (lf 999903582021468198) (lf 3178761) (lf 3178761)))) (node (node (node (lf 106501) (lf 3195205) (lf 1153049060707205182) (lf 106501)) (node (lf 1026915284114751620) (lf 125353251864672) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1035941177416278150) (lf 9372062994310682837068) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2056431) (lf 6789095450437302304780) (lf 2056431) (lf 2056431))) (node (node (lf 81000833945388945089052676) (lf 3252619) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11068532857727317475340) (lf 927837185984806940) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1695823) (lf 1044959917515800588) (lf 1695823) (lf 1695823)) (node (lf 2023651) (lf 140750105985038) (lf 2023651) (lf 2023651))) (node (node (lf 29139004465171) (lf 126450682527751) (lf 29139004465171) (lf 29139004465171)) (node (lf 12550824099) (lf 1035953265466703900) (lf 12550824099) (lf 12550824099)) (node (lf 1098999269451923604) (lf 1022438072027676698) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 1007707) (lf 999913476552523798) (lf 1007707) (lf 1007707))) (node (node (lf 2080595991) (lf 8926265396) (lf 2080595991) (lf 2080595991)) (node (lf 1564735) (lf 9371864819434403758126) (lf 1564735) (lf 1564735)) (node (lf 107598678076771388835266596) (lf 114361826566224) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3326223) (lf 1044938479454978096) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1630343) (lf 3211601) (lf 1630343) (lf 1630343)) (node (lf 15503581351) (lf 1035953267681312868) (lf 15503581351) (lf 15503581351)) (node (lf 15638012103) (lf 126450683084886) (lf 15638012103) (lf 15638012103)) (node (lf 7449927759) (lf 8560117989505461846028) (lf 7449927759) (lf 7449927759))) (node (node (lf 81605370723245044590043142) (lf 3383707) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 1433647) (lf 126450682724380) (lf 1433647) (lf 1433647)) (node (lf 122609439662223) (lf 124809469083662) (lf 122609439662223) (lf 122609439662223)) (node (lf 7852564533) (lf 6789140490831622602772) (lf 7852564533) (lf 7852564533))) (node (node (lf 711652314142883974) (lf 918821194328277022) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 16577405079) (lf 7527109338470707314718) (lf 16577405079) (lf 16577405079)) (node (lf 16711884953) (lf 124809469263908) (lf 16711884953) (lf 16711884953)) (node (lf 1153060609606975676) (lf 1044938477978583066) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 105014031999119) (lf 102263641866298) (lf 105014031999119) (lf 105014031999119)) (node (lf 140200551866527) (lf 102261024309300) (lf 140200551866527) (lf 140200551866527)) (node (lf 135805324288199) (lf 1022435875420307518) (lf 135805324288199) (lf 135805324288199)) (node (lf 3277083) (lf 855787295641944120) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1646727) (lf 3473755) (lf 1646727) (lf 1646727)) (node (lf 12416524455) (lf 1144052852743716988) (lf 12416524455) (lf 12416524455)) (node (lf 13893214411) (lf 1144052852273938522) (lf 13893214411) (lf 13893214411)) (node (lf 16040927441) (lf 8117234003248553295886) (lf 16040927441) (lf 16040927441))) (node (node (lf 3288473615) (lf 94566925828124) (lf 3288473615) (lf 3288473615)) (node (lf 96218744414351) (lf 112156629106716) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027448525) (lf 1022431474555158548) (lf 14027448525) (lf 14027448525)) (node (lf 2040055) (lf 855787293226024980) (lf 2040055) (lf 2040055))) (node (node (lf 14563877013) (lf 837764097616855084) (lf 14563877013) (lf 14563877013)) (node (lf 8120639529) (lf 1144001175227203614) (lf 8120639529) (lf 8120639529)) (node (lf 53332555702301) (lf 103365904982064) (lf 53332555702301) (lf 53332555702301)) (node (lf 9445881521099733975230) (lf 122058408493092) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 6509797401) (lf 1144026464464650316) (lf 6509797401) (lf 6509797401)) (node (lf 13624713411) (lf 1144040757645852724) (lf 13624713411) (lf 13624713411)) (node (lf 66527500738601) (lf 1044959921408114758) (lf 66527500738601) (lf 66527500738601)) (node (lf 3326247) (lf 936853188714823742) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 548869) (lf 3440941) (lf 140750240579646) (lf 548869)) (node (lf 794641) (lf 1026933973664432206) (lf 794641) (lf 794641)) (node (lf 1613893) (lf 927843784262795322) (lf 1613893) (lf 1613893)) (node (lf 15638257893) (lf 1044959922079203408) (lf 15638257893) (lf 15638257893))) (node (node (lf 1253521) (lf 3375457) (lf 1253521) (lf 1253521)) (node (lf 12416589993) (lf 837756396002066460) (lf 12416589993) (lf 12416589993)) (node (lf 927853687049044106) (lf 1117019159478976608) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 17248886993) (lf 6789077437138304417806) (lf 17248886993) (lf 17248886993))) (node (node (lf 401425) (lf 8925904924) (lf 401425) (lf 401425)) (node (lf 7010555477762724118670) (lf 1144026463994478620) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027432081) (lf 140752723279892) (lf 14027432081) (lf 14027432081)) (node (lf 66527500640313) (lf 1044938477575929876) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 32437539397643) (lf 94566926254124) (lf 32437539397643) (lf 32437539397643)) (node (lf 136351858360472) (lf 9371729710346070769708) (lf 136351858360472) (lf 136351858360472)) (node (lf 16913244364) (lf 1022425978875985968) (lf 16913244364) (lf 16913244364)) (node (lf 17249067257) (lf 140752387866660) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 1204359) (lf 3440955) (lf 140752253845596) (lf 1204359)) (node (lf 55528894308389) (lf 139646903238742) (lf 55528894308389) (lf 55528894308389)) (node (lf 47834058006599) (lf 1117004865827684428) (lf 47834058006599) (lf 47834058006599)) (node (lf 893003) (lf 7674485122781442850828) (lf 893003) (lf 893003))) (node (node (lf 11476770955) (lf 3391851) (lf 11476770955) (lf 11476770955)) (node (lf 11745452171) (lf 94563771711516) (lf 11745452171) (lf 11745452171)) (node (lf 112713566560397) (lf 1022413881831981068) (lf 112713566560397) (lf 112713566560397)) (node (lf 974899) (lf 846773496498749454) (lf 974899) (lf 974899))) (node (node (lf 10134659219) (lf 6040027143) (lf 10134659219) (lf 10134659219)) (node (lf 11879686289) (lf 6443188252) (lf 11879686289) (lf 11879686289)) (node (lf 16443449541) (lf 140752723296278) (lf 16443449541) (lf 16443449541)) (node (lf 141303956185273) (lf 999890386807996438) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1946378261) (lf 1035923580733145134) (lf 1946378261) (lf 1946378261)) (node (lf 9224227824150620029082) (lf 1135001672419639340) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 811043) (lf 1022438074040942648) (lf 811043) (lf 811043)) (node (lf 3326217) (lf 8117396151526836600880) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1220741) (lf 3162439) (lf 999917878491414608) (lf 1220741)) (node (lf 10846892702916925472774) (lf 126450683084807) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5973286983) (lf 1035941170838765646) (lf 5973286983) (lf 5973286983)) (node (lf 2056395) (lf 6789140486433576091660) (lf 2056395) (lf 2056395))) (node (node (lf 774698310208405636) (lf 3473785) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 95119232770189) (lf 1035923578652311580) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912858300615) (lf 1022407284896333838) (lf 114912858300615) (lf 114912858300615)) (node (lf 2056371) (lf 999913476015652878) (lf 2056371) (lf 2056371))) (node (node (lf 10268876947) (lf 138546786828293) (lf 10268876947) (lf 10268876947)) (node (lf 11363716797751741530132) (lf 1135033558256893980) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 12618104419007622332438) (lf 1022408385884373028) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2072701) (lf 7010555466210603302938) (lf 2072701) (lf 2072701))) (node (node (lf 4228112399) (lf 136348368306228) (lf 4228112399) (lf 4228112399)) (node (lf 8523341871) (lf 1135002771931185198) (lf 8523341871) (lf 8523341871)) (node (lf 1099005867797004452) (lf 124809335242844) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3293461) (lf 8117450194722365145136) (lf 3293461) (lf 3293461)))) (node (node (node (lf 204817) (lf 3424599) (lf 204817) (lf 204817)) (node (lf 3825541159) (lf 1144039658604183652) (lf 3825541159) (lf 3825541159)) (node (lf 15638077641) (lf 1144039658134208598) (lf 15638077641) (lf 15638077641)) (node (lf 1958119) (lf 1044938477039058956) (lf 1958119) (lf 1958119))) (node (node (lf 96217938911371) (lf 3539327) (lf 96217938911371) (lf 96217938911371)) (node (lf 34637770711055) (lf 927843783054671900) (lf 34637770711055) (lf 34637770711055)) (node (lf 8781587041621250719886) (lf 1022401787740766228) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2072821) (lf 1153011674492731412) (lf 2072821) (lf 2072821))) (node (node (lf 5972893719) (lf 86870344859678) (lf 5972893719) (lf 5972893719)) (node (lf 16577454231) (lf 9298077834343338311710) (lf 16577454231) (lf 16577454231)) (node (lf 12765696388745191309338) (lf 103365233893414) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 14093884496544902529086) (lf 999920073890824218) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 999886538786652302) (lf 1144016568860000314) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1144019321196232862) (lf 1144027563506122804) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 9076870068535266394310) (lf 1022425980218163268) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3277089) (lf 8117423177522647384120) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 155659) (lf 3408175) (lf 990900782289879110) (lf 155659)) (node (lf 2886000675) (lf 1144027563976278094) (lf 2886000675) (lf 2886000675)) (node (lf 97926681079912863791333380) (lf 102261024571450) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257833) (lf 1044959922616074328) (lf 15638257833) (lf 15638257833))) (node (node (lf 1646745) (lf 3514795) (lf 1646745) (lf 1646745)) (node (lf 3154485291) (lf 86867458637852) (lf 3154485291) (lf 3154485291)) (node (lf 51132458688581) (lf 1144050653250650208) (lf 51132458688581) (lf 51132458688581)) (node (lf 140753462165712) (lf 6493947546356924235790) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 11879456911) (lf 102263641554972) (lf 11879456911) (lf 11879456911)) (node (lf 8781505959783715618958) (lf 1026933971449659420) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6107586627) (lf 1022418280549646358) (lf 6107586627) (lf 6107586627)) (node (lf 13872496542763149099064) (lf 1153029266679037972) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 50031738707979) (lf 1135001673023848492) (lf 50031738707979) (lf 50031738707979)) (node (lf 11585104751532957909018) (lf 9371783753541599313964) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 17047478430) (lf 124809469362224) (lf 17047478430) (lf 17047478430)) (node (lf 3195139) (lf 8560081975002093977638) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335435) (lf 3350935) (lf 1153035866567475262) (lf 1335435)) (node (lf 88255274414891845003001860) (lf 125353386082394) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217785703672605851654) (lf 1026932871938179148) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909387) (lf 6051198665889813790732) (lf 909387) (lf 909387))) (node (node (lf 13624270987) (lf 3285391) (lf 13624270987) (lf 13624270987)) (node (lf 1417261) (lf 1035922479140667420) (lf 1417261) (lf 1417261)) (node (lf 121510062301325) (lf 1022421578413490188) (lf 121510062301325) (lf 121510062301325)) (node (lf 111830139851395718072385586) (lf 846777894545326094) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10403111059) (lf 6442680327) (lf 10403111059) (lf 10403111059)) (node (lf 3557187619) (lf 138546787336220) (lf 3557187619) (lf 3557187619)) (node (lf 14832672917) (lf 1022418280818081818) (lf 14832672917) (lf 14832672917)) (node (lf 9445854497302812360888) (lf 1153018271696814102) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 51129237069845) (lf 1144009971790233646) (lf 51129237069845) (lf 51129237069845)) (node (lf 139100906021037) (lf 9372062976718496792620) (lf 139100906021037) (lf 139100906021037)) (node (lf 1859747) (lf 104466221916222) (lf 1859747) (lf 1859747)) (node (lf 3260685) (lf 855787295105073200) (lf 3260685) (lf 3260685)))) (node (node (node (lf 122887) (lf 3342663) (lf 140752388292696) (lf 122887)) (node (lf 10847144907794593103878) (lf 138547391594592) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7047028805) (lf 9371972923417646891086) (lf 7047028805) (lf 7047028805)) (node (lf 7315693645) (lf 6789194529629104635916) (lf 7315693645) (lf 7315693645))) (node (node (lf 918828891648401540) (lf 3391869) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 103915728511117) (lf 102258474123292) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912858267791) (lf 103363623280654) (lf 114912858267791) (lf 114912858267791)) (node (lf 9224480056518695862450) (lf 6789077440436839301140) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 84023517438318590189256710) (lf 139646903238684) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12416606375) (lf 1144052852273938460) (lf 12416606375) (lf 12416606375)) (node (lf 66526426882121) (lf 124807187562532) (lf 66526426882121) (lf 66526426882121)) (node (lf 1711436586065756252) (lf 7674674281662374150170) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 34636696838159) (lf 139647037456436) (lf 34636696838159) (lf 34636696838159)) (node (lf 69823216705567) (lf 1116988373153349678) (lf 69823216705567) (lf 69823216705567)) (node (lf 1892455) (lf 127555966140515) (lf 1892455) (lf 1892455)) (node (lf 3227927) (lf 999913478297354288) (lf 3227927) (lf 3227927)))) (node (node (node (lf 598041) (lf 3211609) (lf 598041) (lf 598041)) (node (lf 7046766629) (lf 1135033558861054054) (lf 7046766629) (lf 7046766629)) (node (lf 5302231115) (lf 1144050653250650198) (lf 5302231115) (lf 5302231115)) (node (lf 17114718439) (lf 999906878811570188) (lf 17114718439) (lf 17114718439))) (node (node (lf 7600770206283894702214) (lf 125353386082309) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 97318524510351) (lf 1026922976333217820) (lf 97318524510351) (lf 97318524510351)) (node (lf 1712209) (lf 1022418280415428628) (lf 1712209) (lf 1712209)) (node (lf 8121147495) (lf 8117360107336654782484) (lf 8121147495) (lf 8121147495))) (node (node (lf 466969) (lf 1035914784640122910) (lf 466969) (lf 466969)) (node (lf 1107989974287270038) (lf 1116979577060245534) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 53332555817037) (lf 1022431475763118118) (lf 53332555817037) (lf 53332555817037)) (node (lf 141304358953183) (lf 6789194542823244169252) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 253981) (lf 112159112298572) (lf 253981) (lf 253981)) (node (lf 466993) (lf 6443188276) (lf 466993) (lf 466993)) (node (lf 1908841) (lf 124809469526084) (lf 1908841) (lf 1908841)) (node (lf 3260709) (lf 7969885253729721565240) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 548883) (lf 3391797) (lf 990906279848018000) (lf 548883)) (node (lf 12013838499) (lf 9060483158) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311491) (lf 1035930175722487866) (lf 125907840311491) (lf 125907840311491)) (node (lf 136904835899593) (lf 1044959922884509788) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1006739467) (lf 3457381) (lf 1006739467) (lf 1006739467)) (node (lf 3154468899) (lf 1116979577059786780) (lf 3154468899) (lf 3154468899)) (node (lf 44535388872717) (lf 9372063008604333998182) (lf 44535388872717) (lf 44535388872717)) (node (lf 140753059315888) (lf 999883789201260558) (lf 140753059315888) (lf 140753059315888))) (node (node (lf 14027202705) (lf 113258623778844) (lf 14027202705) (lf 14027202705)) (node (lf 3288719401) (lf 1144027563506122780) (lf 3288719401) (lf 3288719401)) (node (lf 14832836819) (lf 1022424877619511318) (lf 14832836819) (lf 14832836819)) (node (lf 136905775325369) (lf 140752387735572) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 85232590957989897477251082) (lf 837765197128482862) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105016045559979) (lf 9371873825534146887724) (lf 105016045559979) (lf 105016045559979)) (node (lf 6510321753) (lf 140749300523056) (lf 6510321753) (lf 6510321753)) (node (lf 3514795) (lf 1153022670817132582) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597603) (lf 3522881) (lf 999920076306743358) (lf 1597603)) (node (lf 774711505958748292) (lf 138547525812314) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 927851487757353094) (lf 1144026463994642508) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 614443) (lf 999880490532110348) (lf 614443) (lf 614443))) (node (node (lf 1155085) (lf 3424627) (lf 1155085) (lf 1155085)) (node (lf 11068262641749675245580) (lf 95661001654300) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 990906280989769868) (lf 1022435872064864268) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2007251) (lf 1153022669206519822) (lf 2007251) (lf 2007251))) (node (node (lf 14161240211) (lf 125351036682247) (lf 14161240211) (lf 14161240211)) (node (lf 1532083) (lf 136347495694364) (lf 1532083) (lf 1532083)) (node (lf 990910679371776148) (lf 1022425977399590938) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 9445854496202495295672) (lf 122058408378390) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 6241361933) (lf 113258623778868) (lf 6241361933) (lf 6241361933)) (node (lf 138551150198956) (lf 837765194645454894) (lf 138551150198956) (lf 138551150198956)) (node (lf 107598678076773038304280644) (lf 124807724630084) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3244303) (lf 972880885416919088) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1171591) (lf 3457359) (lf 1171591) (lf 1171591)) (node (lf 11745419427) (lf 139646433230855) (lf 11745419427) (lf 11745419427)) (node (lf 13490512069) (lf 136347495645270) (lf 13490512069) (lf 13490512069)) (node (lf 7315497005) (lf 7231952416195958210572) (lf 7315497005) (lf 7315497005))) (node (node (lf 81604190059559036492267526) (lf 3506557) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 846773498580123788) (lf 6040223772) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 122609439695047) (lf 1022431474152505358) (lf 122609439695047) (lf 122609439695047)) (node (lf 8121131061) (lf 8117261028144852451348) (lf 8121131061) (lf 8121131061))) (node (node (lf 10268893331) (lf 783713205506916382) (lf 10268893331) (lf 10268893331)) (node (lf 16577454265) (lf 9371729702649489375262) (lf 16577454265) (lf 16577454265)) (node (lf 12691900403601495359512) (lf 1022431475628900388) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 141304224522429) (lf 891816090647707674) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 105014032031887) (lf 102261024309253) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114325179) (lf 9371981913024715604014) (lf 17114325179) (lf 17114325179)) (node (lf 108203214782563847118798886) (lf 17181925564) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162395) (lf 1153042462697816112) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1187975) (lf 3359067) (lf 1187975) (lf 1187975)) (node (lf 89464347826477860678582308) (lf 1144050653720461432) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 6107553867) (lf 138546787385434) (lf 6107553867) (lf 6107553867)) (node (lf 17114718383) (lf 1153042460281896972) (lf 17114718383) (lf 17114718383))) (node (node (lf 1187857) (lf 86863432089607) (lf 1187857) (lf 1187857)) (node (lf 105015240155279) (lf 1144016568389681180) (lf 105015240155279) (lf 105015240155279)) (node (lf 12396576851988690042896) (lf 1022424877485293588) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7986798679) (lf 7231952420594004721684) (lf 7986798679) (lf 7986798679))) (node (node (lf 12416393367) (lf 1144001175831429150) (lf 12416393367) (lf 12416393367)) (node (lf 1515577) (lf 1035914782559698974) (lf 1515577) (lf 1515577)) (node (lf 51133398229021) (lf 1044959919260631078) (lf 51133398229021) (lf 51133398229021)) (node (lf 140204310257855) (lf 1153018272636338212) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 253969) (lf 1035940073407561804) (lf 253969) (lf 253969)) (node (lf 5033746499) (lf 138546787385396) (lf 5033746499) (lf 5033746499)) (node (lf 66527500755017) (lf 1022435875957178438) (lf 66527500755017) (lf 66527500755017)) (node (lf 3227943) (lf 140752388030520) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204357) (lf 3277113) (lf 122060287737944) (lf 1204357)) (node (lf 1351717) (lf 126452897726550) (lf 1351717) (lf 1351717)) (node (lf 15369576645) (lf 8486529196882861523002) (lf 15369576645) (lf 15369576645)) (node (lf 9150634525732254580904) (lf 17181728990) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 5033287691) (lf 3228009) (lf 5033287691) (lf 5033287691)) (node (lf 12550774955) (lf 94561490010140) (lf 12550774955) (lf 12550774955)) (node (lf 100344827939109294114947084) (lf 1022399588180606988) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 958515) (lf 999889286759481358) (lf 958515) (lf 958515))) (node (node (lf 5570207763) (lf 5771591687) (lf 5570207763) (lf 5570207763)) (node (lf 11879702701) (lf 126450683002908) (lf 11879702701) (lf 11879702701)) (node (lf 14161584277) (lf 1022438071759241238) (lf 14161584277) (lf 14161584277)) (node (lf 136905641238745) (lf 846761402407534614) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 86871821664394) (lf 95666437832750) (lf 86871821664394) (lf 86871821664394)) (node (lf 103916399583387) (lf 94564443177004) (lf 103916399583387) (lf 103916399583387)) (node (lf 1859683) (lf 1022424879901212728) (lf 1859683) (lf 1859683)) (node (lf 3211529) (lf 1153025969352065062) (lf 3211529) (lf 3211529)))) (node (node (node (lf 172037) (lf 3227973) (lf 999913479639531588) (lf 172037)) (node (lf 1026915284316102788) (lf 125351037239303) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1035941177349128326) (lf 113256140816462) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1958091) (lf 846761401736445964) (lf 1958091) (lf 1958091))) (node (node (lf 81000834017453136398098436) (lf 3375481) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 11068532859376786243596) (lf 95663283355676) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 44535523106831) (lf 140752723214348) (lf 44535523106831) (lf 44535523106831)) (node (lf 2023635) (lf 999903580410855438) (lf 2023635) (lf 2023635))) (node (node (lf 83417800140907063963435012) (lf 126452897726492) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12550824083) (lf 1117018059967332380) (lf 12550824083) (lf 12550824083)) (node (lf 1098999269854576788) (lf 124809469181978) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 1007675) (lf 140752387751958) (lf 1007675) (lf 1007675))) (node (node (lf 2080595983) (lf 9060483124) (lf 2080595983) (lf 2080595983)) (node (lf 4228341807) (lf 927837187193028654) (lf 4228341807) (lf 4228341807)) (node (lf 134705812644037) (lf 124808529936464) (lf 134705812644037) (lf 134705812644037)) (node (lf 3178773) (lf 140750106263600) (lf 3178773) (lf 3178773)))) (node (node (node (lf 139271) (lf 3244369) (lf 139271) (lf 139271)) (node (lf 8486285992611741450374) (lf 1117018060839911524) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027399365) (lf 136347495694422) (lf 14027399365) (lf 14027399365)) (node (lf 7449927727) (lf 1153022669072302092) (lf 7449927727) (lf 7449927727))) (node (node (lf 96216999387275) (lf 3408255) (lf 96216999387275) (lf 96216999387275)) (node (lf 34637904994343) (lf 136347495333916) (lf 34637904994343) (lf 34637904994343)) (node (lf 131405532684431) (lf 1044959917650018318) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980582645) (lf 846766899831537684) (lf 16980582645) (lf 16980582645))) (node (node (lf 1253401) (lf 927828393583034398) (lf 1253401) (lf 1253401)) (node (lf 12819259543) (lf 837756398552432670) (lf 12819259543) (lf 12819259543)) (node (lf 136354006106264) (lf 1044959919126413348) (lf 136354006106264) (lf 136354006106264)) (node (lf 9445872513900345000124) (lf 140750106083354) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 122606218043535) (lf 1026922978548154426) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819226783) (lf 112156629106740) (lf 12819226783) (lf 12819226783)) (node (lf 135805324288167) (lf 1022438074443595838) (lf 135805324288167) (lf 135805324288167)) (node (lf 3522845) (lf 936852088934760504) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1187973) (lf 3490139) (lf 1187973) (lf 1187973)) (node (lf 15637749927) (lf 1144052852877934716) (lf 15637749927) (lf 15637749927)) (node (lf 13758980291) (lf 1035953265466703968) (lf 13758980291) (lf 13758980291)) (node (lf 16040927409) (lf 999880490666328078) (lf 16040927409) (lf 16040927409))) (node (node (lf 5435957263) (lf 94567060045852) (lf 5435957263) (lf 5435957263)) (node (lf 105015105904783) (lf 1026932871938015260) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912858316945) (lf 1022435872601735188) (lf 114912858316945) (lf 114912858316945)) (node (lf 17114783975) (lf 936852086518841364) (lf 17114783975) (lf 17114783975))) (node (node (lf 14564139161) (lf 918828890909671468) (lf 14564139161) (lf 14564139161)) (node (lf 8120639513) (lf 8486529181489698734110) (lf 8120639513) (lf 8120639513)) (node (lf 68725987057693) (lf 124807187660848) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445881521099197104318) (lf 140750106165284) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 237585) (lf 113258623844430) (lf 237585) (lf 237585)) (node (lf 13624729795) (lf 1144050653250650164) (lf 13624729795) (lf 13624729795)) (node (lf 13282128667113555558440) (lf 140752723689542) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3457321) (lf 972881985733853246) (lf 3457321) (lf 3457321)))))) (node (node (node (node (node (lf 90119) (lf 3457325) (lf 972885284268736580) (lf 90119)) (node (lf 10625756948515482959888) (lf 1035941172919189582) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 55530505150531) (lf 9371873833230728282170) (lf 55530505150531) (lf 55530505150531)) (node (lf 136904835916005) (lf 140752723771472) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1384593) (lf 3408225) (lf 1384593) (lf 1384593)) (node (lf 15637815465) (lf 918821190502694940) (lf 15637815465) (lf 15637815465)) (node (lf 1679437) (lf 1135033558256894048) (lf 1679437) (lf 1679437)) (node (lf 17248886961) (lf 7010438366023221690382) (lf 17248886961) (lf 17248886961))) (node (node (lf 663569) (lf 3489890311) (lf 663569) (lf 663569)) (node (lf 8781505959783715651750) (lf 113255469662236) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 941365585509941392) (lf 1022401787874983958) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 13872496543863466164312) (lf 140750106034196) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 50029725442059) (lf 1026915281966759980) (lf 50029725442059) (lf 50029725442059)) (node (lf 1531963) (lf 94564442865708) (lf 1531963) (lf 1531963)) (node (lf 140202699514015) (lf 1022431476434206768) (lf 140202699514015) (lf 140202699514015)) (node (lf 17249050873) (lf 6789194543922755797030) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1335431) (lf 3473723) (lf 17181687996) (lf 1335431)) (node (lf 55528894341157) (lf 8926265434) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630687899719) (lf 112156629221452) (lf 56630687899719) (lf 56630687899719)) (node (lf 892971) (lf 8117206980551277395980) (lf 892971) (lf 892971))) (node (node (lf 13624254603) (lf 3457387) (lf 13624254603) (lf 13624254603)) (node (lf 12550758563) (lf 94564040146972) (lf 12550758563) (lf 12550758563)) (node (lf 121509793849485) (lf 1022418279878557708) (lf 121509793849485) (lf 121509793849485)) (node (lf 811091) (lf 7674638246268285353998) (lf 811091) (lf 811091))) (node (node (lf 10403094675) (lf 9060433948) (lf 10403094675) (lf 10403094675)) (node (lf 797232803100295312) (lf 125351037190172) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14564237461) (lf 1022407285701640218) (lf 14564237461) (lf 14564237461)) (node (lf 141303956054201) (lf 6789194535126662774806) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1946378253) (lf 1035923580867362862) (lf 1946378253) (lf 1946378253)) (node (lf 9224227824150619963546) (lf 1144008871808598060) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876195) (lf 124809469427768) (lf 1876195) (lf 1876195)) (node (lf 3178765) (lf 999900284157624368) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1351813) (lf 3211591) (lf 999920077514702928) (lf 1351813)) (node (lf 88859811084653856798556166) (lf 126452897726560) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047028807) (lf 1117005965339394126) (lf 7047028807) (lf 7047028807)) (node (lf 1663147) (lf 7010501415318493364236) (lf 1663147) (lf 1663147))) (node (node (lf 918813498284261508) (lf 3187075) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103915460059277) (lf 1116988373152940060) (lf 103915460059277) (lf 103915460059277)) (node (lf 122609573945547) (lf 1022408384407977998) (lf 122609573945547) (lf 122609573945547)) (node (lf 1859795) (lf 1153040261392826382) (lf 1859795) (lf 1859795))) (node (node (lf 83572884127876) (lf 138547391594524) (lf 83572884127876) (lf 83572884127876)) (node (lf 11363716796102272647188) (lf 1144040757645852700) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1777753) (lf 1022413883442593828) (lf 1777753) (lf 1777753)) (node (lf 68727329366109) (lf 1153018271965249562) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 17044242358287) (lf 136347495333895) (lf 17044242358287) (lf 17044242358287)) (node (lf 8523341855) (lf 95663954804782) (lf 8523341855) (lf 8523341855)) (node (lf 1044961022799544484) (lf 138003474776156) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3326229) (lf 1153029268558086192) (lf 3326229) (lf 3326229)))) (node (node (node (lf 335889) (lf 3473751) (lf 335889) (lf 335889)) (node (lf 7046766631) (lf 1144039658134208519) (lf 7046766631) (lf 7046766631)) (node (lf 15638143177) (lf 1117019159478976598) (lf 15638143177) (lf 15638143177)) (node (lf 2089199) (lf 140750105968652) (lf 2089199) (lf 2089199))) (node (node (lf 113810124955787) (lf 8925904903) (lf 113810124955787) (lf 113810124955787)) (node (lf 91277957943850287122169894) (lf 102260353220636) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8781650092566125297806) (lf 1022407285298987028) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2007269) (lf 6789194534027151147028) (lf 2007269) (lf 2007269))) (node (node (lf 204821) (lf 86867861291015) (lf 204821) (lf 204821)) (node (lf 16577257623) (lf 9371864810638310735902) (lf 16577257623) (lf 16577257623)) (node (lf 104576584816600607743361050) (lf 124807187578918) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1720444884832141374) (lf 1153042461221421082) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 999903581552459926) (lf 1144016568994218042) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4228325425) (lf 6443155508) (lf 4228325425) (lf 4228325425)) (node (lf 9076870068535266394278) (lf 1022431477776384068) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3326241) (lf 999903583229427768) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 286731) (lf 3457327) (lf 122059079778374) (lf 286731)) (node (lf 3422871587) (lf 1144027564110495822) (lf 3422871587) (lf 3422871587)) (node (lf 11953940559313576148996) (lf 1026922976333479994) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136904835915945) (lf 140752723837016) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1646761) (lf 3375461) (lf 1646761) (lf 1646761)) (node (lf 3020251171) (lf 86867861291036) (lf 3020251171) (lf 3020251171)) (node (lf 42336231399437) (lf 1144052852273938528) (lf 42336231399437) (lf 42336231399437)) (node (lf 140753462165680) (lf 6789095451536813932558) (lf 140753462165680) (lf 140753462165680))) (node (node (lf 14026940559) (lf 112159112134684) (lf 14026940559) (lf 14026940559)) (node (lf 8781505959233624260750) (lf 1035941170838618140) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6107586579) (lf 103364160151574) (lf 6107586579) (lf 6107586579)) (node (lf 141303956299993) (lf 999917874464882708) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 85231410240267290920763402) (lf 1144008872278605868) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11585104751532957843482) (lf 918828888426643500) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 139652943691934) (lf 1044959919931719728) (lf 139652943691934) (lf 139652943691934)) (node (lf 3227907) (lf 1153018272770555942) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597579) (lf 3375425) (lf 8117540274411494113342) (lf 1597579)) (node (lf 95119098552483) (lf 126452763508826) (lf 95119098552483) (lf 95119098552483)) (node (lf 98531217821732469624815622) (lf 1035940071327137868) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909355) (lf 846758103201513484) (lf 909355) (lf 909355))) (node (node (lf 11476885643) (lf 3482023) (lf 11476885643) (lf 11476885643)) (node (lf 26941055131685) (lf 1116987273641295900) (lf 26941055131685) (lf 26941055131685)) (node (lf 121509793800333) (lf 1022424876948422668) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023669) (lf 7231952417295469838350) (lf 2023669) (lf 2023669))) (node (node (lf 12013723795) (lf 9060483100) (lf 12013723795) (lf 12013723795)) (node (lf 3557187603) (lf 139646433181724) (lf 3557187603) (lf 3557187603)) (node (lf 16443482261) (lf 103364428587034) (lf 16443482261) (lf 16443482261)) (node (lf 9445854497302812229816) (lf 1153022669743390742) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 51129237069837) (lf 1144009971924451374) (lf 51129237069837) (lf 51129237069837)) (node (lf 12685099180) (lf 9372080991117006307372) (lf 12685099180) (lf 12685099180)) (node (lf 1876069) (lf 124807321976894) (lf 1876069) (lf 1876069)) (node (lf 3293453) (lf 882808892869345328) (lf 3293453) (lf 3293453)))) (node (node (node (lf 188423) (lf 3375437) (lf 140752388325468) (lf 188423)) (node (lf 11745435815) (lf 138547525812320) (lf 11745435815) (lf 11745435815)) (node (lf 5973352521) (lf 9372062995410194464846) (lf 5973352521) (lf 5973352521)) (node (lf 7315693613) (lf 846773496364531724) (lf 7315693613) (lf 7315693613))) (node (node (lf 1171471) (lf 3416479) (lf 1171471) (lf 1171471)) (node (lf 103915460010125) (lf 112155286732828) (lf 103915460010125) (lf 103915460010125)) (node (lf 131406606508239) (lf 124807187382286) (lf 131406606508239) (lf 131406606508239)) (node (lf 2007157) (lf 7010438369321756573716) (lf 2007157) (lf 2007157))) (node (node (lf 10256777027746147745798) (lf 139646432673799) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12416606359) (lf 774706003769131038) (lf 12416606359) (lf 12416606359)) (node (lf 66526963769417) (lf 1022421580024102948) (lf 66526963769417) (lf 66526963769417)) (node (lf 1711436586065690716) (lf 1153022670011826202) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 87421577519247) (lf 918836587491065914) (lf 87421577519247) (lf 87421577519247)) (node (lf 69823216607263) (lf 1135002771931267118) (lf 69823216607263) (lf 69823216607263)) (node (lf 65427989127207) (lf 127558584074344) (lf 65427989127207) (lf 65427989127207)) (node (lf 3277079) (lf 1153035865627951152) (lf 3277079) (lf 3277079)))) (node (node (node (lf 598057) (lf 3227993) (lf 598057) (lf 598057)) (node (lf 3825606697) (lf 1144040758115811430) (lf 3825606697) (lf 3825606697)) (node (lf 5167996995) (lf 125351037239386) (lf 5167996995) (lf 5167996995)) (node (lf 16040911055) (lf 999913475881435148) (lf 16040911055) (lf 16040911055))) (node (node (lf 7600842263877932630150) (lf 126452897726469) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 105015240155303) (lf 1035930175722176540) (lf 105015240155303) (lf 105015240155303)) (node (lf 53331750412365) (lf 103364025933844) (lf 53331750412365) (lf 53331750412365)) (node (lf 8121147479) (lf 1153018271562596372) (lf 8121147479) (lf 8121147479))) (node (node (lf 729113) (lf 1116979577932939294) (lf 729113) (lf 729113)) (node (lf 1107986675349635222) (lf 86867861782558) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 68725987057755) (lf 1022435873809694758) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304358953151) (lf 846773497975144484) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 6509813789) (lf 112156629106695) (lf 6509813789) (lf 6509813789)) (node (lf 175926021652528) (lf 125351037239348) (lf 175926021652528) (lf 175926021652528)) (node (lf 66527500755045) (lf 1044959921273897028) (lf 66527500755045) (lf 66527500755045)) (node (lf 3309861) (lf 999907981276004408) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 548899) (lf 3424565) (lf 122059750867024) (lf 548899)) (node (lf 11476983971) (lf 125353251864662) (lf 11476983971) (lf 11476983971)) (node (lf 15369543875) (lf 1116994970223116346) (lf 15369543875) (lf 15369543875)) (node (lf 136904835899561) (lf 140752723869788) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1812045835) (lf 3424615) (lf 1812045835) (lf 1812045835)) (node (lf 3959808043) (lf 1134993975837704220) (lf 3959808043) (lf 3959808043)) (node (lf 51132727140365) (lf 16845865059) (lf 51132727140365) (lf 51132727140365)) (node (lf 974965) (lf 1153006176531857422) (lf 974965) (lf 974965))) (node (node (lf 1204243) (lf 113258757996572) (lf 1204243) (lf 1204243)) (node (lf 11215841098488869093392) (lf 6040502300) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14564352197) (lf 1022425977131155478) (lf 14564352197) (lf 14564352197)) (node (lf 141303956283625) (lf 1153049057888632852) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 102815008776339) (lf 918829990421299246) (lf 102815008776339) (lf 102815008776339)) (node (lf 105016045559963) (lf 94564443144236) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510321745) (lf 140754334122032) (lf 6510321745) (lf 6510321745)) (node (lf 3547567) (lf 990895283255345190) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 1153042463637340222) (lf 7158066364012550996100)) (node (lf 8412490009117514285188) (lf 139646903238746) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486430125394151096454) (lf 9371972922318135263308) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 109412288176133264657432618) (lf 1153002877862707212) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 42334217805837) (lf 3506547) (lf 42334217805837) (lf 42334217805837)) (node (lf 11068532859376786292772) (lf 837765192095219740) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 990904631520952460) (lf 1022438071088152588) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007219) (lf 990895281644732430) (lf 2007219) (lf 2007219))) (node (node (lf 7748434236364146507923) (lf 125353386082332) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466531) (lf 138546787385372) (lf 1466531) (lf 1466531)) (node (lf 1098999269854691476) (lf 1022431474957811738) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 1024123) (lf 140750106050582) (lf 1024123) (lf 1024123))) (node (node (lf 10478164980977407000588) (lf 8926183476) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 138551150198956) (lf 918829987535618094) (lf 138551150198956) (lf 138551150198956)) (node (lf 107598678076773038304280612) (lf 108864268427334) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260687) (lf 990895283926433840) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1237127) (lf 3490127) (lf 1237127) (lf 1237127)) (node (lf 127005338427555) (lf 139647037456480) (lf 127005338427555) (lf 127005338427555)) (node (lf 14027399367) (lf 138546787336278) (lf 14027399367) (lf 14027399367)) (node (lf 1957999) (lf 7674674273965792755724) (lf 1957999) (lf 1957999))) (node (node (lf 81605370651179753903570950) (lf 3539325) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 846771849111306380) (lf 6442876956) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 113813078204559) (lf 1022435872199081998) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389566565) (lf 999883789603913748) (lf 8389566565) (lf 8389566565))) (node (node (lf 10671562903) (lf 86870344499230) (lf 10671562903) (lf 10671562903)) (node (lf 12416508055) (lf 86867861471262) (lf 12416508055) (lf 12416508055)) (node (lf 12691900407449987383320) (lf 1022435873675477028) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 139104664395965) (lf 936852086921494554) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 122606218076303) (lf 102263507648570) (lf 122606218076303) (lf 122606218076303)) (node (lf 105015911243935) (lf 9372062977818008420398) (lf 105015911243935) (lf 105015911243935)) (node (lf 108203214782563297027211302) (lf 1022424880303865918) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3195163) (lf 140752387964976) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1253511) (lf 3391835) (lf 1253511) (lf 1253511)) (node (lf 11342766245) (lf 1144050653250650119) (lf 11342766245) (lf 11342766245)) (node (lf 6107521091) (lf 139646433230938) (lf 6107521091) (lf 6107521091)) (node (lf 16040714415) (lf 140752387670028) (lf 16040714415) (lf 16040714415))) (node (node (lf 1140973581) (lf 86870478536732) (lf 1140973581) (lf 1140973581)) (node (lf 131404458762415) (lf 112155958018076) (lf 131404458762415) (lf 131404458762415)) (node (lf 12396644407632502259728) (lf 1130511268542185492) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 17114800375) (lf 8560117993903508357140) (lf 17114800375) (lf 17114800375))) (node (node (lf 14563877015) (lf 783720902088310828) (lf 14563877015) (lf 14563877015)) (node (lf 3825639465) (lf 1116979577060327454) (lf 3825639465) (lf 3825639465)) (node (lf 68725718605853) (lf 140752723427366) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445881521099734106334) (lf 7969822192339821985828) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 794655) (lf 1117004866700378188) (lf 794655) (lf 794655)) (node (lf 5570650179) (lf 139646433230900) (lf 5570650179) (lf 5570650179)) (node (lf 66527500754985) (lf 1022438074980466758) (lf 66527500754985) (lf 66527500754985)) (node (lf 3260711) (lf 882809993186279486) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1335429) (lf 3309881) (lf 140751985410136) (lf 1335429)) (node (lf 55528894275619) (lf 136348368306262) (lf 55528894275619) (lf 55528894275619)) (node (lf 15369609413) (lf 9371972912422530613306) (lf 15369609413) (lf 15369609413)) (node (lf 909421) (lf 140753059471464) (lf 909421) (lf 909421))) (node (node (lf 2885902347) (lf 3309929) (lf 2885902347) (lf 2885902347)) (node (lf 11611234443) (lf 837764092583575580) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939107644646129676) (lf 1022401787203895308) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1007735) (lf 1153011674090078222) (lf 1007735) (lf 1007735))) (node (node (lf 1812127763) (lf 9060401180) (lf 1812127763) (lf 1812127763)) (node (lf 11879702697) (lf 136347495612444) (lf 11879702697) (lf 11879702697)) (node (lf 14832836805) (lf 124809469149206) (lf 14832836805) (lf 14832836805)) (node (lf 136905641238713) (lf 7010456384819777716246) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 102265185853586) (lf 95666437881902) (lf 102265185853586) (lf 102265185853586)) (node (lf 105015911276699) (lf 1026915279752134700) (lf 105015911276699) (lf 105015911276699)) (node (lf 827491) (lf 1022425979412856888) (lf 827491) (lf 827491)) (node (lf 3227913) (lf 999913477626265638) (lf 3227913) (lf 3227913)))) (node (node (node (lf 303109) (lf 3260741) (lf 999920076709396548) (lf 303109)) (node (lf 1368103) (lf 125353386082400) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 113256140849230) (lf 1646665) (lf 1646665)) (node (lf 1958059) (lf 8117261023746805940236) (lf 1958059) (lf 1958059))) (node (node (lf 112709673787531) (lf 3408249) (lf 112709673787531) (lf 112709673787531)) (node (lf 103915728511147) (lf 95663551791132) (lf 103915728511147) (lf 103915728511147)) (node (lf 12322920481182758551622) (lf 1022398488803180558) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 2023603) (lf 1153025967741452302) (lf 2023603) (lf 2023603))) (node (node (lf 10182728842672787832836) (lf 136348368306204) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 29140480991253) (lf 1135032458745249820) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106488855) (lf 138003608715290) (lf 48934106488855) (lf 48934106488855)) (node (lf 2072827) (lf 846766900234190874) (lf 2072827) (lf 2072827))) (node (node (lf 4228112411) (lf 125353251864628) (lf 4228112411) (lf 4228112411)) (node (lf 4228341791) (lf 95663954772014) (lf 4228341791) (lf 4228341791)) (node (lf 134705812644005) (lf 118759873077336) (lf 134705812644005) (lf 134705812644005)) (node (lf 3195157) (lf 8117423173124600873008) (lf 3195157) (lf 3195157)))) (node (node (node (lf 139269) (lf 3260753) (lf 139269) (lf 139269)) (node (lf 1384489) (lf 1117018059967332359) (lf 1384489) (lf 1384489)) (node (lf 14564270277) (lf 138546787385430) (lf 14564270277) (lf 14564270277)) (node (lf 8523735119) (lf 855787292689154060) (lf 8523735119) (lf 8523735119))) (node (node (lf 96217938927759) (lf 3441023) (lf 96217938927759) (lf 96217938927759)) (node (lf 26941189316623) (lf 138546787024924) (lf 26941189316623) (lf 26941189316623)) (node (lf 131406606491791) (lf 140752723230734) (lf 131406606491791) (lf 131406606491791)) (node (lf 16712114405) (lf 7010501419716539875348) (lf 16712114405) (lf 16712114405))) (node (node (lf 1677910037) (lf 86870344777758) (lf 1677910037) (lf 1677910037)) (node (lf 12013854871) (lf 918821191442595870) (lf 12013854871) (lf 12013854871)) (node (lf 51133398278171) (lf 140752723410980) (lf 51133398278171) (lf 51133398278171)) (node (lf 1139548161054572732) (lf 999903581216161818) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 122608365592727) (lf 1035930177802911802) (lf 122608365592727) (lf 122608365592727)) (node (lf 17114325167) (lf 1144026463994478644) (lf 17114325167) (lf 17114325167)) (node (lf 128108608413863) (lf 124809469476926) (lf 128108608413863) (lf 128108608413863)) (node (lf 3178785) (lf 990895284463304760) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1253509) (lf 3539291) (lf 1253509) (lf 1253509)) (node (lf 11879653541) (lf 774706000279355420) (lf 11879653541) (lf 11879653541)) (node (lf 13758980235) (lf 1117018059967332448) (lf 13758980235) (lf 13758980235)) (node (lf 17248936145) (lf 1153002877996924942) (lf 17248936145) (lf 17248936145))) (node (node (lf 139277) (lf 95666437472284) (lf 139277) (lf 139277)) (node (lf 105015105872015) (lf 1035940071326973980) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027448521) (lf 1022438071625023508) (lf 14027448521) (lf 14027448521)) (node (lf 2089207) (lf 972880883537870868) (lf 2089207) (lf 2089207))) (node (node (lf 1269787) (lf 927836090164428844) (lf 1269787) (lf 1269787)) (node (lf 11511308765289616048152) (lf 9371972897029367824414) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 68725718491165) (lf 138001327194160) (lf 68725718491165) (lf 68725718491165)) (node (lf 9408965512754617893054) (lf 1153025969217847332) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 6509797393) (lf 113258623877198) (lf 6509797393) (lf 6509797393)) (node (lf 14161600707) (lf 918836585008037946) (lf 14161600707) (lf 14161600707)) (node (lf 108807751456828358694338600) (lf 1022435876628267088) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3506473) (lf 990896384243367998) (lf 3506473) (lf 3506473)))))))
set_option maxRecDepth 524288 in
private def p43854 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2052437c8bb10dd474e3ef91d1918e1ec28e7c86f239b22ec3f148678dea150443385d2a39723243d451c983be0dba8e3c3bb06d5471602b805906dd470e231872aa38324dc04851bfa36e37528dec55b0e5d28b65168a2b012146ee51d8a3f012146e62ab87a180e21e8443851b78e860eca8d8d1b10f3d46d6227816f0b32155c27c91b390de46c645d885ca35f0c9404851ad878a268a8d5c055061d46a65328a690121417e087809090fb417c1f7476b82fa02420d0c6f30a16158c43e888d1052238c1c7862f0ed5067e0d0802b033d440633086f32201469e148838ea34b0c74335830aa3470e3c8cd85688a7b0dcc1b5812d02ea056a29ac5350d6a14f28d0c3ff07f214ca8cfc6530e9d467619e833b224544de3a08675226d466e415883710fd46663a086fd0cda1de2432c8c310c9215e4468856a32f118c8cac17d050a464e08a8090a1631cf40c485752161464641b882a913322bc44c51058c6e4414413518f86260ba28c6c8d910421d9639c87650d4a0e2a8c3d0a9119542be39e83bf0316461c1c68635215d462e2858560a3131cf40c58564a30f0efc831510b8b42442a8c2c6f10cb21d8a8c1c10d01d9460621485d2a23b222c88e517f8d6e0cec2998413006d45f61428384a2f713ec272517988c202423eac8c70fa945de3d08070903f220c40f51758a16150a8b9c5df0c391e663cc8800a2e343fc3b1516f8cd61a4a8b6c8a70c6d45ae3338776a2d319ac18351678e6e1bcc3b347938f26233287fc5770e76236446e87990f26232c43b90ff0c4a1d3a8b2c17f2299445639d84710ca244528b1c79911961d2a8b0c2a30c91457e20f84b0a2bb0a74881515b8d6e1b2c29b515991b621d288ec73b0aca158c316911c8ed31ce43b450b38cbe1da23bec6670ef9222e39b88d911ba1e643c988cb10ee42ca3cac795111541f63a1907ca2af04b40ce51558552066488cc3d32231454e5f9820115b945463728536a29f1d5481c51038e860cd4881514d8e860cd41e983a4a277194c89d8762a29714442898036a2931d0c1ed877ea28f1d0c1ea9054a28b19a432451438906120401b5141a21e44fe39c86f10cb21d922ebc5a10bad44f623d90cca277443c3a751398f061de289bc3d90ef144d61ef8778a26716a42d6825ca26341b43b148a38f32228c31b512f8f2a21f2896c5770e9144ae32885730e931ce489387492253232c3cc887511b220d2893c4750cbe1ce434b869b0ec6429c2b05125919e21da891c47f08fa00da853d0a710ed4486019819c880302c42008135006d447e1d682d0912f225c46f511d8d461d8a88dc5ab0b5a00da88cc743066a0eaa88bc6f30ec521464578850a22b23743c9887711b21e6446585730e921a6c2b051138e721d92785cf0b036239aa888c0e905460f5c185510fa1f22362884c739051a442244bc8c3112d443614b82e6914b229431b510b8852175a433c899115e219a884c3c506261dac87a82e6a20f18dc43d9105915e229a881c3d30745440639d829707960624850d0a10ed543fe39d85770ac21a6c3a647638e721d8a427c561093a21d446d884ea1fb05f41c250fb90ea43e646d88caa1ef22bc40750f5901e22bc47047a1915a1e82879c3390d9a04c41b650f187f210da179c0590bb20bcc12e50ef808e09dc1088238818b010c16680c4a1db1efc0cac8c90fc1064e0ca800d032543ae09581290d9943a60338061012e02e2873c66b018a029c1528648a1cb011419c8146a0b31c0482c50e3808a05e404850e18b52178432450df842208d286ec211046d436e02d83fd08f610d286cc4c70a0d435e02c82990536097286ac5a70b561082869c4d507fa10d2867d0cf21a210ec21c84cb07f212c2868c45508ae12c2867c4d520ad43363a1829d0c91432e0be84672189432633790c788f61922862c05904f60242861c12702f2051a860c05b08b6024285fc2cf216d42f60938146a1770b4485b50b9872e066a85bc04301891fae46487ea908b231c42250b58e6e208441487990f2a232c43e90b38ac6159434d86250ea142c61c890af8d56159a856c4650121188631086270d5a0e2c45a88c3104942ae8408635093d42a646d8820a14f1e4c46e50a589de11b424e50818caa4202851c7390796198414b87692143421c1c7507b8b3e1b6c327907aa13f169c2e1509d8f9a22ec3da48358e72197c23a87630d4615823cbc7971069426e22f872aa133062c1c95097866a1b3284ad05d1109424e3a78627071542462d3841f0b95423e36c86530e9542363a183350745422e39c908aa1071ce48418799119641dc411879311ba422e3b387690d2e187c3a55077871a1a7483b50898e7206042be90830f32232c3a686970d3a1d9c1c6908791ba42164678822a1071ce441088d9071a1a943b35081816e0aea83fc32b071541f619a82a3074541ee11385baa0f313bc2cd5077871e189c3a550758e7221d443b87990f26232c46e87490c3e1d8a839c7b1118e2162838c7390ece23743c9887708e2195483786a70ac141be39c8661051a1d94836c63711ba229646788a4a0d71b44328874aa0d3152c37790678daa41961bc870aa0c71cec0c5838ea0c30c4c33083c507de1d9482fc82f20bb236c46c505b8dca1d7a82cc5a90ce2096c2f5505787fa10f282ac6ff0efd414e2368429097d) (q (ReplayFast.packedGroup 6 0xf4c1cb835301d6350c6928cdf038e25ac7b5896c9e2f01cc04091330d7618e432086430d9216a4010808314de26b44a68f1706e60eac90c83c312e6074c0e78a25087213ac5068ff7885237e2155d1f7009247d48df82ab1fee441487cd22d0e6e26fc4c989b10c961b5c87c518d8cd21a3a882c07d00e6008404080830df644144e186090cca229c2f2868d064e43342628434a20b3fdc4c983c5009247d44df907f8dae3daa7fbc6fb1f03272c90283e112ae07dc4dd4f6b8c9645023a6c7370e99391e14b907e901f182437c91fe8d070afc32442ab8df647dc39b804923ea46fc15589a30d0629941e2880f1c8e27727a0c65322822962407c661009247d414b832b0716209c41588af106e203c472913f14b218248ff88a71d3708fc18882e69c8f011402189331e160f4c0f6896a8d0748141f082e392d607dc51d42ab8df647dc36c807d010246fc32582e3064e229c34183b11c8e192c2cf8047055625de1138f7c8557007c00d82ab0e6e263c4bd89771312199c14b832b077a1974324838b08d64412341c07d01020c9c32586d9067e1a0c723ce47044e011c7ba831307d645044d24e478db225dc4c489df878a4502453c609112b1994347468380fa02041938047135a263c18982271ee90cfe1ea920485c747dc8df8703067e0b8c341922d055a192c2cf86d90e6e01140218039008e01249178f811dca392c3a5816701fe06c446988cd115e233c44a88310b6e17b4226920306220fbc1bb8601113a227c45d88830f561e8c05c800700e11a0e8df91f7067e0b8c37d88a7240a26b44f283bd0d05229e1dd91bf23ee0cfc17186fb00fa0114021801d003601cc023868307c203ac0ce83b31e7e3b7474d922724391a0e325859f0db21cdc4d689e5052e0cac1c5882111b6223c40985b7068617b41ba922a85c71bec36c8043008e0a7416b868305c6011402180471efe3b9472583c5036223fa171c33507564814325859f0e6e01f400d8073003e011c04089ad129a277c1e18973146e15dc3a888d3115e225445385b70bda391c12e86650bca438434684c508d603bc5068e9f0cc60b8c31b4e4786e6073c74f82e51ed5277e0228043008e391a341c07d003601cc1e9839701d6011402180471dca3a7c72592211e810cfe8fb91bf067e1a0a43ac50b0ac51a0e37d92050c961b6439b868310ea3fdc3048a6f134a277c1e290f98cc20a5c81dc74b21f246327fbc73700923fdc916903a9fef480c1889205009226b44f283bd24460afc7fb900290eb1bec9028045008621d43048a6f134a24e41e28f0a90eb0a74325804910ea40ec1e289a511fe19942f291ff21c21a34262912d933a44b44cc503ba07616cc8154875853a0cd41d5920510e9215645788548d071bec902864b0db248a491789ad13ca1a0c1de92030bda1232917d141245b0f141e089948d07192c2cf8737009226b44f283bd0d06123415f8ff78b663fda914c64b066a0a741d58875243f1cdc37886590e96486e4658f0d91b623643b1487582fe192c39b894d144a28dc28585770ea2232c46d88750ac50cfe8fb864b0db21cdc1dd8f0d0c120cfc4d2921b2452277a90dc60907a625b40f68938867f01cc78685ed077647dc32586d900fa006c8a0921f091a0f8407583b3008a010c00e801b008e012416c82d70d120a2c32384b303360cfc7698e791c5e069c90e433f803a006c0cd8043067e486c913c1a5036238f290dc737121623cc487838b1246062c2b990b4891b192c2cf86d90e6e010c02489e5243626b414b832b071611ac41088db111e232c2da87510ad6123425b89faa43f0f5478bc3d3243d3c368fb8f0d0b66480c18883bb0c96011436c8737244e3c5a915c6e10e5948a614b832b0716458e8b188209e1b480c18883bb0c96011402486d90e6e3c34913c74b0682489646b879707dd488e4f28a6f135a0a5c195838b0cca17948ff90e1104e1a34262823f115e2834407866305cd48860d5921d837a23ca8a0c73722821d2a341c0430092486c23586490cd21a0c50684b32439487e4b981ed1299487623689faa43727944d6829706560e2c32e9104900b089c4025219808a010c67981b11959122632686db0b3e1cf414b832b0716208441388db115e223c45385b50c6e123c2448cb2a42f0cac1a14edf91ca44fa723cedf0362391a90ac343112a22bc40c5213866a0f441dc83a2a423010c0238893863a0a6416948058db6167c3278313051a16dc15b8893118620128fdc31323f5483e1d982d69017236c405520d84c235d28eed1dd00e1482e17682f50755482603891dd0179481e03e8081064d388e07c8043008e03fc71152058cce1de2901c043008e1a3c900c63f05a547fe33285e6a3fb42a441751fb851a0b9a8fac5a723e947e619a836aa3ef251c52651f58dbe18442e149478402251a8f9c8af11291ec602688c70f62035a8f8c6590ba51e7e45d879f00e147be4308207105a1f9a8f6c4f7236346c403851eb9126230c46851e982ea02428f3c2ef04b9479643587c9918e1f228f1c89910f522ce46788b30d5947862b78748a39b081c8e687cc90db478409f886d0f7f23243df51e18896155a8efc071017247768e5879ca3b715cc2b789f08f5304640a64195832a1ea28ecc43909d5475e02b805906e5475636d88b5918622d43564815919e) (ReplayFast.packedGroup 6 0x144123424980a20922122c05104890936028824c828700f40a1441180821042125c051049504fe01e813e885b014c216442f80a610ba215c053085510c602984308ecf1ce43b345d58b421752401c8cf1005223646788908ffb236c3fe486391b6218a00cc8ad003120fe456883e8fef22b43fb47ed915a1fb23d6c8ad0f591ede45687b690bf22b442f484b915a212a3c7c8bb0f1d212645d889c907b22ec41e47f591761fd23e6c8bb0f991f0645d87c0906f22ec424481b906e206a404c83710111f7641b87dc90d3223443448a1915e45b23d1c8af0f45210e46188c0902f230c40b482d905a210a44fc82d114121ce416887290c320b4430484d905a2132441c883113d204644188108ff3220c3fc47ef91061fba3c6c8c90f1920ee464883a8faf23243eb478b918e1e2a3f8c8c70fe11ab645c86ac8fff22dc35647fd91621ab231bc8ab0c6d1e96454863684eb1ffc13a47a38ffa09d2038c7a500e11e763d180708f371e7403847918f3601c200cc79100311e3e3c780188f1b1e3400c50a18796198439c8189052e4282415c82b106e23948895249879a062c1c686ab0e720e3c31a86a50c5e444c43bc8dd119e21dc2b450b38e7242ca1c5c73d07150e4e39e8392871b1cf41c643918e7a0e423a8c7370ea11d3e39b874ea0d71cdc83545658e7615922b4c73b0ad1158639d85608ac71cec2b145678e76159a2dbc59f0b6d16e62cf85b88b77167c2dd523180b648c2919c05b24650aae3a082aaa40b1d04902518380aa460a8ffc5a923fd458e27d9162a37f1cfc8df51a5853246923bec7410ef945ae3a0916a85e709e417940c58222031282dc73f20b543c602d90f0a23f0a7488f51118cee4442923c65f222d434e02d90d2a1bb09dc86e50c3808a430a85ec045217942fe05190be84bb016412e443980b610e221ec05b087910de02d8436886b016c21a443b80b610ea82bc05b20ad1dee3a0877a8ef31d043bc47778e821dda3bfc7410efd41563a09054846f011c11b43ab8e860eaa3aec73f0eb9032e02180ca818f010c063421b8b5a086a201c5ab0805051e022814681df015407740f380aa03ca2f5c5a90bd5056e02b815a81e3015407840eb80aa03aa076c05501d9032602180c8819b010c06645c58b4e17122e4c5a70b9117a62d485e88bcf16a42f345e58b52179211ac047046908f6023823c8473011c11c423b808e08ea210c04908410e8e3a183a2874b1d0c1d243a78e860e9a1d4c7430751423e39b908e8b8f169c2e345cb8b4e172a3afc73f0ebd1d6e39f875a8eb31cfc3ac522f80aa48ba63dc73718f5009e0238026a267016489950d5809243523c5c78b0031491622191eca48703ac0559241815a192291fc4390b560ffc366523d8d9a04dc91c523ba032166480f52398c8648e2436c16b008221b291cc6410166446a8e4d1c906d548de7f183ed1f7948d632c85d4a45f043c264922ea4671314918c3fd086d48be05680eca45b0a8c1e8830aa457015402c8308901f16a412d880ea4531b7c308872aa447193c11382b698f71cec39c8c7aa44316b4321823905a5487e23684ef098146f637091bca43b0c9478b521987da3fd28a0c6f10de631a27cecebf05be3e7284dc3832281170e36f909b0b8547667a381a71ca51cd6017848323b11cce39986af0e693c2673481b11e1138fe0d281b11c7d484e0bb81750e5d458e334847b09cd45061c08090a20b44140d981b51c69441678881b11ce543e637d861b07021cb2013c079004e08e281dc023004a06727c0cf8103da07dc59b4f8196f2080454b4f6b8cd213ec3494f418dc215643954f178cd214043494edf8df60e0c0ab836c93bf19a430c84ff0d19269641588371dbd25de39b916292db417444748d986ea0d0a410c73720751e663cc88208e971b5c325833f8e6e1d2a177c5a9101d0aae37b920480e70cfc02491f5137e47dc39b864b0dae1d2c46588db11b225b4039921105560cfc4d883b10782401437d82ee92db01cc19f91bf0cd6272c37b913485df0eec89f89c30b520bba4aac6f7226d0cfe0399211067e0aac1d88dd2891b0f1c8a0433fa3ee01cc90891bf05560ec4908866b009247d437d9135067e123453289dd119b0f04802448d808e12347be9005044e0f044bd482386860adc40cc819100f22bc403433f8db2484402491f507760bbc19f86d9008e192c24691411efa089c4c4448d808e25dc4c7433f94ca3d044c342ef8cd618242f382ef114d0aae03982a3242246fc9094073a3ee01248fa91bf055601cc19f86bb21f23e0219fd1f70db201cc15586bb0b5201248fa91bf067e268c4d2864b245e26b490283e112aa07dc4cf433fa3ee01cc15586bb0b5201248fa8047237e0cfc902882314de27941de8d4f1bae29942d9848c90470f146f1433f8556190c023804300e647dc19f83b105a60c4436c8737009247d402283bb1a0a357c1a083ef1062233c46688230e96391c32589dc867f18e436386430d6601f40228043008e012404082d712da0c9c34787290a7101ce15586bb0b5247dc8df8073009247d419f89bf1326270c4e5864b0dae277a4b6c045008e25ae6788d4d0682366a039d1f70db20aac35d85a9009247d48df833f1e2e01cc1e289a3134a192c90f4073808e357c0228d05068236ac6e986d90b5201f400d80731bc6))) (q (ReplayFast.packedGroup 6 0x3ba9e2c13301460e6c0d153c382661b329e0c119027d4efe09f93430f51085610a8238a77b0a0c01890eb277716fc11c53b9801a02e29dbc35b069e1b329dac11b035604fa9d9c4cb08694ec605180c6a75f02bc0ce53ad8c0a10da9d5c7ef0f894ea63de87f104914e9e3e4814ea74b025406b80bb2747472c3d953a1867200da06cc09501b14e7e9b787b4a73b028408580ec8ecb41748548764a73720c4417908520ba1d929ccc6c90d760dba9cbc73d272a228441388e10ec94e5635086a92727444c9c8d08707154e3e08980c6a71b09fc11c538ba2864d029c4c281046d4e1e37d836a911715bc44553858ae615dc57d5383838205849b8811f0f6a1f340a65381841608b412485af0b9a18728bcc04922f133de01e804119ed4dfe4218708a6fb19845e3537b8dde152c2a053798da61bac38488c5117a47cc82e85b50c3e444a3fec7fd1179200e40183eea6ef1a941c55375823e052a9b9c17907094dc604d80d6a6df1f340a5536d8a261b329b5c26304954da638085eaa6cf113c7025365810a0e129b1c7ef0f394d861008b40a6bf32342f78c828ba71bb43688709118a22fc44c87930ba6187c19f535da4fe1d329adc6f1227e225c45753598b061e229abc29705d144ee22a913aa6ab210c46f5353841608a29a8c2cb046d4d3e024804309654d362118544a6970a749a3931ca6930a741d353478d6e0ea2993c335264d4d16887874ca6871efc3e553418cde192299fc0a303394cf6054819ca677042c06653398cc2444a99bc8170689200e4018830a66b0cd41b6533384da45da998d3070eaa4cb289bc3d9054644dc35f83aaa65f1b443a65307866a0f549839308a65b0cd41ea83a4a6571eb43e1532986560e32993c3d1264b0a8c1d5532388e2127a98fd177263d4c863758766a63f21c42aa531d875a1d6a98dc6f30ecd4c6612d8372a62f19443a75315825a056a989c6a30c5a1582988c3c3051a034a987c8e311aa4c363b487670c3e4c2e34b8750a6131bfc1ea8778a60f18fc1d55305852e418a97fc87f225e464447192fea607089c36d85b6a60318d41c952ff879a1da43b3862f0d4a0e4a97ec3cf25f719843b452f98bda16da45dc6ff0cea22ea97bc33704b923261e4829711914bd614c82d4a5e70a6418552f185321922977c22706854bb633a83d90efd4bae1cd86cca5d311c48c452e7a14e1592972d1430c914b8e3a892e1a21e1d9a96fc6d925bb194c3a841a18312068296dc6d90ea14b6636c92d7a0ea4472445c88b0ecd3fb63318feca5ab0aa41d352d383160e4c31a9188a5a31b643a652cf90861c2a069c0d30cc60ba2966c7fd11954b2e3cf87b4a593191c16a52c788ea034c33184c0a58b11ec2c552c381121082960c6350ad14afe87d8564a57b06041c652bb872e067a95cc6770c9142261e69088a56f0a741d152b5878e1d9a959d12f11c61d9a958c6eb0da2486a957c64b0dae1d42956c0ab01e54aae15382a922954aa605290b6a48b1b6490d46078c0e4912953c653067d486e83a85610c4a18b490d8750a54b221c442879320ba1d44951c61f0ec54a8682e85610c5a1d8a94fd1f30b694a768978562a537151c3835299a21e0cfa94bc10f06154a561fc8434a36b46d446a52938376150a948c66d0dfa116423385e481bb0a9406e830aa51f44942b0528d881620b4038528b8dc61d62944c45908b61caa30ac6d30b69170e30a85c28837106c84f528785460c3a3ffd12f0ffd4a1605480eaa5071b748c584670e5d4a0637085590e5d49fe3c988bea4fb05f42ae4f8388523e0a93dc6d30bde1c2293cc84310f149de3ce87f9048949d62a0927390ca21e2938c2670f3d49be0bc8146a4db0a8c1d1526ba4161592934c3cd10564922933c0a901e549968758146a4c720ec205526184e60994460525f8f1a1eca92ec14f0f921e4292dc6e7213d4966371909ea4af02a407652558dee1dda929c56d08e222a2928c56d2345493e2bc924d8ca21d42925c6e7248b107c84f5243a1f61d32463c4ef118d48d636892218ca215cc8d3920ba1f61d42904d187071d47c608780f0a3cf160c3ac51b58f2a166a8d3c50b0ae6468e2388560a33f09fc11e518b8dba1cb28c0c4750ac145fe2a58706a2db04340784fed851a2282271c63d09c53e467c885d11fd944ee1fc8438a27344bc2b05135867a45fa884c0532489439e01d9208a1bf1cf48d1484f8e76213a86cc7372275424e39b9092a19f015492150b18b4e488239ac0230e69219e2d08866a13311c4858453da3ae14f20d0c73d034141de02190e68c47011c86f46218c461882830c73720ed414e39c90608b87169c2e14e47820e46d271fc6f52301236e3309108919f016c86748c98e7a4262463c65b20a5230e25090d89183168491a48bb8e8244d245cc1b31c7d22de3a1920a91631cf472347a9809e1ea2457c5a123e122b602c91e690eb1ce443a48ab8e7a469a454c73b2315227639b919e91231d0489c438f8e7a0e3a2dac59f0b6904f601e813c8ba716842e9422b807e08aa116c03f045908a601f8228881b0104206440b8082102a207c041081d02e601d80b8817700ec05d40bd807602f20a7c04f029d0536027814c82a7013c0a94151809e05420a5c04f0295050601e814081ab013406a40d9809a036206bc04d01ad036e02680da848f) (q (ReplayFast.packedGroup 6 0x1b9c1ab90ef1d6a3a7ca438ec7279214a452fcec114ee39fa4e0c0511d46015c1b3835f06ae3ad40288ea300a63b0c89d8ec114be1b8437390ef1d3e4a0476594870b663b1c4e0852929094a0613e948894bf014c761913b1d6a01447518ce1247e116422d92811d8e297ca45d09f21dd297e7658ec11d3e172452f548988b61872a43c6e70dc2297c3828ec1138e14c4a42c3411cfd52060928146a2e709f48b94a5f8e0a16cc52f547d907e21c253bc3410b6627024d5c0511d46014c76185df04b63b2c3828a77078a26aaa3cc17302ea39fc1a08eb4a3cf1b948f35477822242da9bdc50b26f5512619a870106d9419619d82a7074541362e58283213d2a6e0bd90bc9503044408a84b28c572a04a3e8acb157a18aca138ac115362b1c8268e1d0df62afca368ac90dba51c43ac945b28f21454395504d957a509c3c3906495370f4ca24942728fa2b2c55e86f31582152c19a862b0e861c2c45f88bd0f2641748c28763158a187c2d4870129020cfc5648a9b075a41347fa94770dca4f24a41c605213d520655e947d15961bcc45e905d0ec618b445f9125074a2afca3fc17f288f142c2b44a9ba88e2a6ca13947d15962af4379905d230a2b1438085a90ec6195c4318753156a425c2848541084617942f68605283e2b0aa23c3ad288d51f6315947b8cce451a786cf0d117951e655a8a9b0c2250f456182271f0951de55a8a9b1586089c7c29475850208f2a27c2ef114e51ac13c944ea8e31b7498e546b8cca182434652f9843a4be2a2fc539095e14da315c62b15792a06a358a808c5751ac540862b1596199c2c38ac1157e2aeca2f94691591517e28594270ade508e92191808c57509c560862b20cb51c4564462b8c56142c55f462ba8be509c3798ac10c561d8c46f884311ba2ad48328ac70dba1d648929423157d51ce372875aa8e32afca36c6f30a1651b2a37c569225e238c9235465a5321d8aa2fc6f30c561d8c46f88430de6509ca328abf0a16486c564878728bd519656086f328ca2afaa2fcac10de6509ca2f5465a84e15bc564878728bf2b1c55a90658a964192315d46b1502509c3a1861f0c5a195c315946515961bcc32c865f158a2aec2d48abf1582142ca368ac90f0e2b1ca37856b0ada517c55c86e520b643241cc9424a8df142c379856110f244bc42188e328de1d9aa32d4270b0e1e0c5608abf15762b24a20c50b28c918aea358a810c562b2c1ed858723322aec32d8ac48c57195ca20946b1502509c55f8ac10a1651b4564862b0ad61b943ac462ba84e195ca208ac10a1651b4564865f15761964562862b0c5218b447f856110f244bc42188b511c60ca43b383bb0e0251bc56386dd0c120bbc4ef88a71dbe1cb43468115218951be2a583e90e1551b62b7921aa8831bcca204e3f8b4238faa35c1f7158151a63c19308a8cf199c98454658ade518e3a890fb2301518633985872291517e36388ff12021d0c2b68ab92556431aa2ec6ef0ade152c3a8927f0e0d516e37d9096a8b308fc46054578b06416aa2ac0a3074d43262d490c8a8a710142da50978e86425a848c6e72121514612e836aa83f193c1bc8227283d511e82d878315965144a2386eb15821d9c46e9125157a494c55f544787822adc14e9446a8a3160c55c544f822a0c9aa26d1130c5e0e2aa25c379242d51261bc8ab4a88f0eec84654458c0a199434654438dfe45aa9aad355222551069848acaa87f0de419588b3117e1c22a1ec283047950ee937872ea84f509c560543990aa12faa1bc56f230250be89788d50e9d50b687d8562a84f509ca178ac8a84f509c563942d15961e0415583e1286b07dc54054318f061d628fed1fd07dd50b6a18942d15861b6c55a542da85e2b24a16869b0d9e50d43ac8abf24a244bc47191f50a3e48a437c9185158950d6a178787159150ce148838aa85f1b6455a542d957250b4564942f2863509c563542f8d9e1e1c8f3542d8da21b5c5638ac32857107c8fa54298bda492aa11c56b2845509e36a8ab4a84b1c0436654238ac2160c2388ab8a84315dc5e3537fa6fe237aa0fc5b70e12507644688bea53f4a7c462541b8db20cfaa0cc41f0a75505e30d807301215056304843aa82704bc09894118e3a1c4c366481f86fe207c0a0540f85ca0912a06c34104514d0621c843521b64d02a05c7290e2a0d5c2f35409826204bc36654078142042c85b80c7273a03aca02c47b0cee4bc2a01c84d0f7550063388306a7ff05dc0ad53fd894e19228f7c10723de13ca9fdc33b054e0ea240fc81f0f894f5622083f3027e4f5420542478ba2091a9fcc1070fc6217410384f3037212ec9ce53f78f921fc40a5824503720b6c07553f58076040c3c853f38bb610e29f8c0ff0076013c08c879b0f7e4faa9f7c64709694fb60d880bc8cf719ec32453eb836204fa9f4c11b034a04fa9f3c72908ce172c30e53e5909a1f4a274c3f30815138e27184e89e73014c0278f38902319b43bf43178f3a204418b53e38b3241329f0c08b0ab94f7e28a86cca7bb02142ae53db8296004c12253d98c7a12d29ebc4a90a6d4f5641687c68f63026c3d853d3888e1e7a9e8c7010ce2096c2f34371894619221b4c3710d7e0da29e7c16b023214fc0a753cd8416019403387f9103e1fbc124837f0bde08b29e5c55d0dc21be436653c98a2e149436653c7899a) (ReplayFast.packedGroup 6 0xc441668325063a0fdc2d885cf0cba17c41de88b1104e43dc9ab94b1023a24cc8e054b19bc232ec6818353040a080c0fb8d230232052c04a87cb295f472c05c45f1921a242c9c3411d877a04722e7c939127a02422d8c905121202421fbc8ff1202024208ec6db065617cc2f8873d052e19744588827104a43dc40b82e726ae0d141a180510486173c01e81670b62081445a88a10f3604741fb809d0f195296a508755062a169ca528b3d0b4e16a4a5494ab0c3a119c23294ad9c1e166470354ab86460a248cb54a98c72169c2d5868d0d1e387c1648d5f0b6637c4a53c4a908ba1082a52c2010629528e19182890d1d528618a83ad0d661d643c38783040216742d385a916962b745788b3d16861ce41e0832b0db61bc489f88df11ba22d484288b126522b1c595818b0abe2a541ee8ddca38b1aec36491c4a8170114a05549f9aba340c1a08da8a93b01c441684109d7f2374842838c94bf38540d481b3148e3504681807721790c5652f8ebf0f0e0c52a4dd49b196e06c467f549b836606d464d54978366525aa4ccda907da363aa4bcced292706a40d983ed292552566a485b31b39524e67590bd1a5552466d283ed1b1551e6a3c8cb70362069c67f8a9b1a7551e60da81a90366327c54d8c9aa8b3169c2d48c1317de2cc463e913f11ba4214994818918dd291e70a81a928f11cd64388556862b0c5439a8a46a70f05f40489289850a5242930d09b0e5d291e1e08de28e6b190c2d385ad2926291c39a8239063a0b4a523d4932512498470e83150ec20eb431c86410b5216ac1f2945903c20e049c384392162139408a8a472135524e94492611c3a1acc3ac8761075a18e432085a90b56010ca4983e528b2078421c84e5022612b406380232135524e1ee8e1d0ec2163239ac6430e6a0c64a48c28105a5523e1a8872ca91b044c2835387948624ac4cf9387144d516670e83ad0ec20f940ef86bb0d9216a42d6873528b1522635d86c90b5216b4045817d28b309741b75289a5123872523ca47125e268451493878de24282930d1c324c238743b086390c824a2427281e10b194a263b08588a3871aec35984652385498635d86b325113fde31c86410b52015402d8a4709d628547fb8a0293b30a0411c47a38db616cc1a147358d7649848c543158d661d641d686bb0e7e275c4ed948916ba0c543d189d923164a0c39a9261850e465e6d583ed1b251cd631c85a9232e42c434984ad0226141c06380e70e69465e35d85a90b5a1acc45683250122484c9cc49d993b6275c35d86390d662764395868d232e1a3a4ecc9db0d761b242d486b30c321ca41a98c09247e27566fc8e0b0a7e347a3d1c3ad29122d744ed89d70d92378c1e28bb51dbe1e8c31c8643234a0c7406f83070d261a3c23290c48f471aec364836d02b2446c07291a4862b0eb4a448b5d062a378c4ec88e1113216a460a86bb0c72190c36483c5176a1e8c1c089d506e6077418749d98b52461460a49d58b52305437886390b5a08fc12e88c10bda22be18e868e8f471bc435d86c9231617b4a2c9386862b0eb4a448b5d0b52305432c86f113b227545ed85a718262bac35d86c90b5a0eec0ef81d92226238444c81f903fa0f745da87a3062a1e443e488af06ea0fb48e48d9304f20972457c8df102e169c6098bdb0db62baca47814b29190c5644c86f10be60904112926106291e8e37885f1115e109c6044315862a1e8aa46c5a718262f6c36d8aeb0d661d642b58d07034a5234671548f82760cbc1a2548d91ba449446f881717b604e41a291e70d5630348d18bfea91307b45754ebf94be0eb435d86391d7e2bac60d87810ef20f840f68b5c9d97060c6064ebf94be1aec31c86b31d7e2b5c59c87810ef21d641dd856b164a3b2c9948829225e15942389487a3ce2bea765c18b07c22a3a75fca5f1d7e06240c08ecb0f0231da765c6bb0c7231dc3bc83e116dd3afe52f86bb0c723afc76587810ef21ddc0ec8d429d97297c3598ecb0f0e1d62a42c6c70d6614daa3ccd411c2a06cc0da8d031976502e09392818146446a765c7551a861d545fb8ecb26520fac1f48d931b560b348618cbd03623412765c56b105244bc8f38c77186a11c42b3850b18c13afe75f8ec183da2dea75fca5f075a1e040cf8d429cff21fc8c8838c94bf0eb435d86390d662fcc59a8c1714be3afc3ac856b1cfe32344488ec1105244bc74f8ecb22e707b45bb4ecb8b0e31cc763cc471d8711d42b24ec187764ca44588181179a0f8c5bb4e7f8b5239fc6424ebf8b5232143c18c8d1cff1bc41e086591cfe444a74fc18918e5297e1d68c17166a2fcc2d48c850d76297c53b8c8d227e39fe46e8c73210a33860c4932894ef1e0c8b54a5f87760ef41e08bcd191a19d482a49c78dc61d7a4e0c6730b0e41524d5c45b22e5178e02785e31d151e863d085528bc7014c0288ec31d4627042ef85e10bc629dc4d5872b28161cb24d5ccdf19c2014475180531d8627042f18a770bbe271c4d58ec706be4f2484f49ab80a23a8c1ab8eb513820d8475f91991355271e0288ea306ae3ad466f8ce100a63b0c4e085e314ee50242ef8ecb21de3a7c52f8ec70e0a271ca3c8341028e39fa52fc0511d4643bc74f8cdf19c2014c76189c10bc629dc2ef8ecb06be1b349e4851914bd29de0298ec300a23a8c4e085df1d96178c6708cdf0d6e)))) (q (q (ReplayFast.packedGroup 6 0x1e0c18e825d07d236bc1f291c91b95543607f950b812e02e2a84c5a70b5a541e11c82d0a9fb0fb46be538d8b4e16b49c650d58b06108210fc5a70b52087c86a54f99b7a16646e054f7895a031a86ad4f90d6604743ad875f0c721b1ca7e8691050a43541c2817929ed4356257949721a9541613682671a89540e020803f1aa15406228844d1bcd53f632194fca9ff33c40d28d30a9fb1a2c4ec82d0a9f7160c9d854f9823a190c4ec82d6a9ef05f429c54f1a9e21e6aa7ac0ff020e32caa79d493166953c63df8142a9df2bfc2f78afca9db00f40208cf4a9d732ac0d88cf0a9d3008c03a80c6a9cf38142cc8e0ca9cb1b1ca71c6b30a71538602894df809a331aa6ec0a101dd536ea6d8d8f04c635d2a6dc27104ce3582a6cc4590be1535e70185991c15533e67e859919f553360d28d3ca997069469954b9834a34da671ccf90a7e338a51ec0ff012e28f2a55c8a1104e0e429b2c08726c9525e046808f0709520670881a91a7951660b081671a36291467e535f829a47942a94ac5a17a01dca054a3f834e28fa522c173290128fe07f8097037628f605c8195832a081a121c5a70b52087e144861d011a0e1208ecac5023a1c0c1d68643292e28fc522824313b20b4c10f82850eaa0e14046817d26bd27662d385ad13b1090e08e8ac5148a524c0fe81f9147e16a4a2c8755297a465c29182c904862fc41bc8ca7036233b2121c5a70b5216b415685ef0bea17dc5f78a3d14721e6c191831d06f21fac12e8bc91a9208ac1218d62a927169c2d49485966617bc5985459a8f24dfc0da8cb50e0a329a9bfcda50e0a3822522ca3f292e2b1408e8a4526fe36a41bc8e1f137a26ec56b8755148d4dfe381828526e60e14046817d290a1d549afc315299d291632185a70b5a0b4c4ec9498947f525c562811d075a010c16782cd147e291470f875514be1e0c9bf4a458c72087c520c7550d1d087e38185a70d661d6410f85ef18261e0c9af83c128b1087e1ba85a70b5230545208a4518fa2fc459986d30bf217ec0fc81fd0f3a1e0c3fc8c890782524c6ac8ddd043e0d441248d70a9270cac0d981a9068a4ca4409d0a9102528fe31c85a9232e52643aa9491147e17bc5f88b3306f2524c3489495011a533251fc5a717de2cc451f8379036606a4676940b1a59525e562811d0e0618e432085a70b5252aca4b861d011a11942308385298e1d5434982cd0966532ca5c8bdca997381c6f884951979531e36386b30a65525ea5586b3298e1d643c19496a98f0a1c047811d0e0618e43aa94c70d25525e1438289011604742f68ac5075a4dfca49d491292e524c0d490bd1a594dfe2d385a916662cc456b8b3915d61bb436983c106f24dfc89f54ab823a1c0ca5d54a98056031aa4bd49729214a266968d2706823392562c11d0e06169c2d48ac52512118ca54868529561872a54c6b329521d64562928908c6047438194cb00924354255855d01161a2c85854d58bde3862a69cda707da3632a68d0ef2731532e35994a9158a4a24231811d0e061b1c29d817b0ab9530e41f87cea9534a2408e87030c721d54291868f05920c8c87e86390b4e1a3c1668dab1a0a357ca548cbd068206c456c54c180a6013c68b5289958a0474944808f08ca1174a675289958a047438186390d8e1acca6394cb29861c14a6892890a661d54a5194bea513190c86a858309564a24a6054d1a9861c1438186c70d66533c86a85830a6e4dcca6054cf8e061b1c35985330a721d549b994bea99704743818ac5298e1b1c2d385ad0d66532c11c94cf0d160c54a5f93730a71533e31c86c70c861acc34782d30eaa14cca66c4ab21a9532e08e8703158a531c31c86c70d660c8c34787550f0614cc86a8e0b299313ec2c454c7a6ae1b1c32185a70b521acc34294b50c3a0a1c18a91e701160b4c29c94c5818e00ac0a354c3a9861d5470f54c38b2a3852a60c5951b4952fe70f94bd9c1e1c146d554b986f236aa562c11d0e0652e456286390b4e16a434686930646119c30e4ac5a972047438183ad0c72169c2d48755297652f43c18691063a0c441669479297e2d1c56d8aef158a0f043308379052e4e6c1f754bf8bde1bb456c8b4115da2b0c32c83c12226421c45854bd9c2a165c70254bb8b4e16a423393e10c3952e6a568755296f52dc2cc85971c1152de70085951bfd52d62d385ad050608e2a58c1e1294b13449ce54a18a16158aa44c3250d250c568f390d4823b5294a508755062a0eb408e535780fa021c08981152161470623394ac9213220c3ce45f18b5216ac21c411d840204722e7c1130d25122616f8316823b047430c861b23824d5c18882cd064a0c7434485f10b5a16a412e86bb0d6652c44848489127224f4a4485ce92131aec3598905121252242d854b18d761acc47f890107ee522684d921329121cba244c32b0bda0a5c1de865d07161224854882f29624e64a59c37507dd52c635d86410d66015c9099179012212cc48745f18b5a16a412e86bb0d66243448585f101214d5e2d385ad0c3608e430c86390c861a4c1698043095a044c063802326ad470630d86190c72169c499893723821a4c858811326af426c8cb51c18b4e24dc2d489330d7616b43598325063a024412e85f1a4260e0c9cc411d8d7618e4321859d0b4e16a435982ad0e5a1cac346868f06ea528c0be852308c6) (q (ReplayFast.packedGroup 6 0x570c2d7845b02be013c01e806b005600cc6be8d7f2b8e104441d879b2bc20b149a080c6abc3393c16a810301ee0a647d993c71d49571e0158487018e393c24a90d6ab87057c027803d00d6045c07a87911b961f240d88e4f2aaf567c0a5555582063eca068c53f009e01ac08b802b0f7a1f0c42287c922ee10acaa880f509760344a61c1b92b8d0d8e1b193bb888217747d743639dd2057c027803d00d60d8c7da84670bba3ebc1f98fb9277601c441693cf0b5e103a9e7c03104714eee01580f501fe041c07c8e4f1f663a9426880ed291a075c24384ad1e86555c7db50d79f661a147de471fa7ca10ba2eec0310bb10d8e01883631f5e17662e082388393057c027806b005611942308fb31f5e4fd4aaa8e4e80d700c412f806f2b863ca438f8fa304d609cc7b78fbb00d6116c23384611f623ed47d781c91dd20d8e11c85af21ad072638f8fa304e63eec1358f6f04ca3e246be8d7f277a0d8c1f48fac80d71c7c7d182731f7609ac7b782651f12570c794806f00d6019c12f8117006200cc6be8d7f0bb2049c09593bd1e861abc2ee942505b61bec1b1861d08723eb42d785c11f6207247d783f302961f2c3e7883b0f6e1034a9684871d4a0becacd82d50469435e1f993cf2986103a2ecc025003a00c4015914b0e3e3e8c1398fbb04d63dbc1328f8904be35f46bf823504724eec2e085390a76435c16a8339282217649ee95e0a84b00c412e83392849435e86b85dd2bc70ce436655e1858a4ff406345d98bb219ac12e55df8b821872aeed47d0aa5576e2cc8fb31f724ece22b93b2aba306c4acf8e4e8e3f57447b782611f1200cc1368fbb0e3e318e2ef95d68e3f57447b782611f120d641368fbb067235f46bf8c630e3e4db2631d5d11ede09b47dd95d51f6257447b782611f120d641368fbb0672570c794806f00d6045c0158025003a00c46be8d7f1f6a14fc0a787cb0f9e1f4c3df883b109621cc8a585530d9a1b9c37295db1f5e14c42958ee91f6e050409f82250afa318aaedc06f04be0fcc215842f08161734277861d08ca3ecaaecc1ab2b755746ae18f2900d6045c01995d10e020d6437d8f8904ce3eecaea8fb52bae3ec429f814f0f9620ec037825f006208e42d785c11f5e0fcc20755d788b610e2aeac17d2ba7119c2ae55d18672097c0188d7d1afe144c36686e70471573e26d80eca13f427c11c55cd8e4e3ef2ae5c4af018d570e12f8d7d1afe572c7d1835706b63e2413382611f76570c7b755cb9afa35fc132826b04e63e247b78fbb06ce16fca0455c99f120d5c7d155c781da3a92ae2c487092a031c72755c380624eeca0455c1838206f4794812d1e8556fe2558506ab7b040c24a80baab77025c05d55b9888610aaadbc161037647340a655b585120242ad9c497092a3edcad8c51f1f5d54f62d98b72aa0b057ca9e9504ab5f0254ad6c0f701ad56ae308868eab5350240ad55a782fa4312ad2c35d06ca1b32a58c0ff01f2393ca588ea485571e1415555a388b210d2ad0c1d7280d567e6be8d7f03720704a038ea4ab3b0464a9a559b8142042c0635599839e4c52acbc12503b6056a1aac35506961b324bac5190a524eda4b9c97512e60242acac4630ab94f4e02993d2ab2700740128090ab23006c0118090ab1f074c98a558d893202eaac5c04f02be372aac4c3fb0841561e23193b2ab0b051c37090eaab071be421c558180a60fcc946557f85121872abec66f0bcd55ee135803f02da041c88453e982ce4fa2abcc135034555de05280a70c9155d62e08420aae70b9406a462384ee188aab8c4bd01ad55be0e382df01a955b60e393709b9700f46e5556b807a05ac2278dcaaad30fcc2e8842caacf075494255658dca1d7298ac1772629558e08590b6aac313242698648aabf19cc3bf555d877a22c2aadc6d1067d556626b84dd0c910bb617682f90c91555e08d81ad27a9555621f8089107213a424380c6aaa7074c98a55518a7e0532aa7c11b068204f215ec0350866097215ac2b50c4e0af2aa6c45b0bbe48c28e7c207239e154a2dfc5bf21dd552e02884470ba21e74aa4c7f90491551e01f8165009e114c999554582c2047c0dd91cd0295550e26d8434aa830984105822caa7f136c92b553da68604faa9dc84b22ee00142155539896e141aa9bc0ab05da03baa9ac1b321db081c876813eaa67115426d9294a15b0454856553185e2097401680eeaa5f01042259176aa5b026c06a552b8dc608e2a94c3e91b5d549e16882d70222031aa83c6430b4e16b4a8780c7010e0444a8355258a7e348aa91c3eb1af94fb607f93ecaa4332cc2cc8cb4aa3f02a488d551d8a7e546e07c9382aa3334e42cc8d36a50353a4940421f81f2335208ec6b3023a1d6c3c3821eaa2f1b1c35984050a7102f624a810301792f8e2e88be2aa2b057ca82c11902955406a808def08923812906d505241a3572a88c16f02ce33f26e5d1770f8604fa10fc11d043e372ca7ed4fd1b3553ee08580a101d5372e08e821f29f6366c1918dcaaa1f190c16b938d05a9542669881a7195553ee08e86432a1253ec16b827f05a953ee08e9509010e1acca7d875eaa13169c08e86430b5a5424a8881112a1d544608e86b30ebe53ec08e9510aa27011c02182d6aa23190c2d385ad2a1f08e416b55098c8654226e5c6c90c8604741d4821f0d661d6c35d85a90b5a) (ReplayFast.packedGroup 6 0x5556aaa80411f5e005c0938f430a5a3edc0d48597125155560198017025204ac2088107024a3ca40b081271e8606ec02795e6a9ef116404854a5813655c2208c43f08a2110c7dd84111f614fce01d810702c206ec02795e4882335f46bf8449089e3ebc7da852527e61b320e4d371097610d20aac7150e4243aa00bd4a5082204b47a180171f7607247da845302aa3ba40358117034a53dc7d985992aaa3ebc4368dcb0e0a0144ae45555825a3d0c0d2845300d6045c6e58053009a3ec475295331f7153de7748411025a3d0c0d294a5002e3eec0e48fb508a60554774806b022e00cc6e58053009a3ec42748ea4a987041c07c80ff1f663a949d38e4ea94b56e420880ff1c9e3ee49d380f91d494e9e0ee94a489d3115c26684348823005c7dd81c91f6a114c0aa8ee900d6045c0198f29009e10446e584e90a7e3ee47d885dd8bba115cadc44e9827e4e9c3de44119e52013c00b81c91f6a055477484111f6214fc27454a98956031a274cfbb1f6a114ca5444119e5200ac274808908ae11547d98faf2b8a041c0e48fb51dd2013c00b8fbb08a6055401e806b00621e6c41d84110b5e16cc11c8f6ea95300f4035802b034a06c40d993d51e86393c7db8fb32b9e16643d044e99e5200cca5484e91f72550cae08ea4a953013c00b8fbb03923ed422981551dd200f4035802b0f9e45dc08393d51f65177621a84cb2a863ecc07e8ea489d33ca40aa85dc8393005c7dd84e91f66114408381c91f6211640aa8ee9007a01ac01984350976530c794812d1e8652a4752804d2b824b2c9b854c3820e3ec401e806b022e00cc02787910f92570aa54c4db1f71504e8bb87e5040d13a60e48fb1049700ccaf041c982aa005c7dd8ee900d6045c0158053088e13a47d9846327aa092c79481770392564a125c02b1dd213a47d993d508c6055400b8fbb00d6045c012801d006235f46bf8719282603d407f80f90122393c0a58ea502fa1f443e58fa30ff21efc09e83411ede08d4162956129ba0b6ca548301049552a623183710a0d504e2748fb30e323ba400b8fbb088e014c0aa95e88e3306e438c53d5836206cc7278fb70e3b044ca7b4719805657047dc8ea509a2043c076424b9f12174412547179f7a1c6438794088bbb045c0a545bd834a06ec10344e980a601ac00b8fbb088e05547748107022e13a479493bb1b9513a6029806b002e3eec22381551dd200f408387910f9201ac08b814b2ba2562a0e4c0f51b9505560b38ee881a31c542ae40179dd2059c06881c902aa3dbc77485bd002e3ed4233855d02ee05f47948fa30682045c09e87bd0f92555a00bc5bd01a20724774806b022e04fc3de87c30fe220fc2ee84870e2e3ebc22584e90822102c7d885af002e116c4d5861d1f12173412445dd9dd207242ee80d1295201ac08b80f5022655ac7d94717822e177403584ab1f66041cab545bd8b7a3ed43948723246d16f638e8faf08c203442ee81c91dd201ac08b80330b7a55ac7d984ab0c2210822dec5bd0a8e1c5c068471d9dd2072408b813f0b7a151c3e180d10bba01aca97871781ea00ac012801d0062031c8a5945e8b7b1c5c7de40d19dd207242ee8e4f01a21c747da816b27aa045c09f87c300d600cc07f8dcb2ad654bc2228fb31f5e3ec42de843509f610829eac06b022e10fc23295551b954e3e28284208e3b045c38e85251f5e4e3c794815f027e1ef43e4815f00d6571c7d8844127e14e3e23390d782ee1572068cee91afa35fc068815f02d605a47948fb51f46504caea40d19c9e03fc0e481171dd21774035802b004a007401880331afa35fc6e5843f01a211147d8914b27e6578a068cee902aa3dbc0e48e4f01a23ed4ad990d68813121c21f85af081210847d740d18bba045c0358dcb087e04fc3e187ed0f5a00ac012801d006635f46bf80bb001e004404b80951e863a94096813502663ca436680d11f6a4fcc7d893d508863ebc7d9810f012205f47d1834107d208b47d685af03aa108427d80ec81a3045c0358dcb087e04fc01e80332ad603447d98fb1099a176c21b41c99dd200ac0e493bb1e5206940d881b31e86393c7db81350266567ca618fb52b9e57ac227844b1f663ebc254938eabd7057c02795e9807a579e03581172bcb45dc3e7814aab9f03d408393b1095a3ecaa61c15f007a01ac0158d7d1afe504428f8faf29863ec4ae793dd018d573e2208487095a5604adcc1071f65530e6be8d7f00664fcc29086cc81a3111406841c983923ca49ddc12d18c706947a141c988ce3ed40b584611f5e116c7d883f308ca3ecc21f8089022e00ac29f81c9108a1f24adc9551097612f4a6145dd8066014c0288fb118c63e221b1c0531b9505561b18f29004a0074af285dd1f6611940aa80908bbb57942ee83631e5204b47a18ee92b9e3ed40bb84672775573e08381a502ce01ac08b802b0b32372c8768053009a06e47d88ea52b9e3ee2af2cee906c63ca40968f43034a059c2ee806b022e00cc04480f51b96014c0268fb11d4a550c7dc53bb86c63ca46be8d7f282615729a0c04d1b9517761b18f29025e04c40198d7d1afe10fc9dd8fb10bba3ebc2258fb502ee4f2c21c436386c63ec42ee8faf2682112c7da803308923eccaf0d5871f71571e22d81170066570e7dc95431d4a4f3eae0814aa6830d8c7d885dd1f5e3ba401893cf046a))) (q (q (ReplayFast.packedGroup 6 0x1184aef451d8a3a14c43665257839e495c33b9284a4af073c92b51f183ba47c2ad8c08f011219ac193559f84ce16ccabec20b045554de36f85c4a48304340779537248155562ef8436aa87043c268950583ae495aa61c67709c952c6139817182e21e7aa54c1710e0a155aa0ac041107a1e7c005840aa7bb044438b53d5821a4a12839d07309e54ee609f82ad27714f3e265858aa7930d040a153c3822612b49d853bf899650542ae53bb837a54b2014c049022612ac048802908411c6608987188f631ec43de50ad850e42b2057c0b1015e19229d4c113295102fe05f8036a73f0454283538389a2043c28350c78cd2431a9a9c32b2aba204c1a2525dabba102a8b5c78522d5433e33a83e30ef13eee1bc874b24fe49ea7dac2ed1f670434867449b88da126a7d8c6b50d7a1cba7c4c457086d3ca6ab6811f273d3a968e887c901ae00340a5430d81124f72182c30d0c7e0c1234fc6a10d3e18da6bfcbd120b2322240fc8e50ed11fb629f90108e2f028c85b4411850e1a248bc84b088131b44a3240b381820a7c05942778cca1792097c4290bde219a095c1910faa1ef2068c1192a0901ae0af93c0802f35f46bf8017011e022c0958f2900d63ed438b855c80d701ac222812f1f6101ae068812b1e520494774806b022e09dc7d880531f721024a618dca881304ac794812527763ba213bc03304ee005c047843904a6005c047803308721c042ee4277806604ac7948017011e10e42e680d1024a3ba4035811704fa0a0c1448f891ede3e8c105834127520502097c12b1e5204bc00b808b011e00cc6be8d7f04ee3eec229844d1f6a3ebc2ae9583279109de019812b1e5204c409784111f6601a406881251dd204b47a18017010e01ac08b802b04fa0a0c1448f891ede3e8c1a082771f6a05043e187ad0fda4d4caa082ad081257642258e4f1f5e1c6625580c884ef04ac794812f0262005c045808f1afa35fca08855c82ab0ab411d40d182563ca40928ee9002e022c0478d7d1afe05ac0b48fb51f460344a0487210ab904ae00b808b011e35f46bf812b02be058c0b28ee91f463ed40aa855c8257005c047808b02563ed42ae82770e1e3ef213bc7191f46005c047808b02563ed42ae870300d6045c6be8d7f1d4a09dc7b7925d21d63ba41a0881ea4bb005c047808b02563ed4370855c9d4b1c640a48ea502660dba752c017011e022c0958fb50aba1b840a4802b004a00740188d7d1afe43ac8a58339867204da38cc017011e022c0958fb52b9a15722eec4352afa10e2181c135278504ae095804f002e023c0358117006614fc7d88fb9086a1774aa184cb1d4a3ecc22783031e86049c774803d22ee1f3c9e742c5812a0b12181c12b1f7214fc7d88033002e023c21a95431d4a12ec2ee8117038e4e7c9b842c581ee02ea125c2c50c9104ae027806b022e00cc0b0812b1e8604d409981271dd200f41258fb3020e104492e424b82563d0c0938ee902c2045c015871927aa4efa095c11702fe06ec0a987d10ff2092c75293831f6604acaaa80ff1c9e052400b808700d600ac6be8d7f01de0b6c18194b11f5a0fa47d1827b05023e247b7955784160912181c02b01de03b40f3830305fa0dc4063555589a23ee2095d3831f66013c0b081170376054c3e7812b04963a943e591cb002e023c03580332aaa3ebc0209177088211347d88fbb099a183421b5555802e021c0478fb909a2141c24384ab2b76393a9c1c04f02c2045c0dd81530f9e04ac03581072b6e16642cb8fb51f6e56c4020844922ed04ae00b808700d600ac01981a5034e06a47748e4f1f6e04a40959557018e3ebc25680411f66041c9c1424b822e06ec0a987cf02c2013c00b808700d600ac01980f9049606940d381a91dd2393c7db81290256555c0638faf095a01047d99383882245da125c0f9270612ec08b81bb02a61f3c3db87cb1076472c00b808f0066092c21a8fb08497026c043808f294a3ecc28384870176393c2558faf03930fcc220840a802f01ac00b8127024a04a40958f431e520584aaa8fb32b663a9407c809b2b8607247da95c10226393c0d3824b1f62044c727803b02f635f46bf855d28223eec9e985270a461eac7d7958d1f6d092eaaa8fb30392092c7da41c9ab8656cc75280f9002e04947948161024e3d0c0dd804f00d600ccacf8fb12b8a3edc2968faf0082112c0e48790ab8b03e40b081bb006606a42ca82070fbe07268e881c8ab3f56cc75280f92aaa3ecc00b81251e5205840938f430376013c03581172aa211143e791772a5e00ec7d78e4f0226567aae1d5b31d4a03e4aaa8fb3002e04947948161024e3d0c0dd804f00d6045c22b846308ba3ec47da8faf2aa254bc3e755b3aaaa3ecc00b8d7d1afe043cacf8faf2b823ed4ad98e4f2b861f2c41d95c51f620fccacd844b090e102aae2c10f005600cc22b84cd2b3610dca6e84a30ce24bc485b55c3802e55547d9810f2b823ed40928f2902c2049c7a181bb022e00ccaa88fb11f72115caa155b3802e55547d995c11f6a567c7d781251e5205840938f430376013c0358117006603fc0d395b3040e54bc3e795512bb63ec2ae0c025003a05ecadcc463012156ceacf8faf0082005c0928f2902c2013c03587e30fca1e7ca97843f1f6a05ecac9559faaaa3ecc00b845d028a564a0cac1950175555e0d495cb1f6d) (ReplayFast.packedGroup 6 0x4c46065960b0552446288fc31326211fa688f86870b890cc619983310f161fa411456f183164bfc2b156ef87ba57cab76c299063a5892b75c66909f61a42314c7390c515a2e39e90852d155ba69598874adcf0f74b0356e58e0247fab4dc4fb2d365b02b6cc6612db15b8e19a83d12dae475c88d56e1966e4abc5984eed8eaa3bb2401d5f70626200ab6fd0a723011ab641296de8c5318a435688b523225b7e46f944c8c5318cc31456dd878a2ed2b6dc1eb03ce02a407756d98cbe2ef2ae8d5d111614d1633083c5268a444ab6bc66b22c15b5632995e6ada719ac97856d187820ef45e856cf84f20c9ab66c0f92a895b2e78981b11ce95b261f095c8ad8f1bfc1f09204ad1b5a341d5509989f64262b45d68b11655b163028690ad870efc1c756c189f65922b5fcb6b2d7b161c61e56bb89f611ec25955f187c24152817c3ad2be13f4681783eb1fa15ae60f1877303c95ade1f1955f8b0e557ab2dc0af2cb55ad61ec926cad6719b42f256b1823a4bc2b57c3e106d55ab637185caad57012402385caacb3194c9538313051a596446956a982720d12b53c5a10cb611d445056a58e020daab51c3dd28015a8630293d0987317bc61c481b9036235ab4fc6c30d8e431a7a4c3ed1e915a7635d833507a644640cc91d7032e446ab4dd56309c95a6614683132c8d5a5eabb80caad2b0414b49c27128255a46854968aad1f44648a6968d853a0ee2b45c6330d520e2ab44c149047e0dca1d3c3b9074d3e967df8fa4ad0f2d440f68ab2ad0b4774162568385460f5c1d356818df21792b3fc663114117ae02c805b0bd559f632382d28fef09143fb87ceacf7023c12e567982fe4c9a7dfc3e91f7d59deb258ac6aceb035cb39d1d3040d065604b80ff034e0652b38c11b0279586e1ea961aacab1684b2a5603866e580ab37c1892cd559b61ee9318acd70ef414b838eacd3226471f56678c9e16d2b32c2912c8e0fac4554415806a1054b0a56638776581ab30c5672cbf18d41c7565d84b60daa185c3510615596e18181a2acb3201c15c51fda3fa577ab2bc6311169595637a88b4aca708fc1ba836a8bcf19b437e85e6aca31cf443c887f116a46443198392ac9f1e7c9fc564d8c8e0b5a16cc04700860b62b25c67507be4152b24c47b0969591e05b86550571591608880c8ac873c040d88e609c9f393c0d88ee8ac830a1419343fb87f61212b1fc4750ad158f62528648a64b0f649924f4d9e9a069c72b563b968207b45bf563988e2159ab1bd577018d58d6a9380a305ad58ce1d6915cac630444066562f8c7a12c2b16c6f90bcd41f61e8907ca24300bc8904f09aaee51da718cf09036606d4718562b8bda08742e2562984f60972b13c1130e2d500612d9400a6331c0498c562585aa566c979562380ae01540f5562182b200dab0fc30723060c3ab0ec33b2bd20eaab0dd08d0c7e4152b0cc4b9096a012489156178c4a159ab0ac5cb209a08d2b09c31d222158461e39166ac1f0a8c1eb83aaa13311ec8b19563096918de23886371142464443d9098a51f445c285928f11b958368978564ac17028c0654e9b8cca1a4474d91feac1305d40ad560784b61c049e8836b0bda0dd43845605824a056ab01c2a104aa086ab00c64b0dae16daaffc313034e0ae2afec29d05a157eeaf493faabf32244357875aa9571cf4a554813844e577c409944aabef0c4c1469222abeb19342cf8227051a228c4009080abe719ac14c831d060e43bc1684613919618bc30955f1853a4232af7c18b0ed21d9c317862d0d46437aaf6d05927a2116c21a55eb866a0ea2af4c02d00620672935c4710ae649aaa2ac0cb014a5152af3d2992225578ea0d918711614af619592bcabbf0caca19538184c24e02a0bc619282d4f2e2d493caa71716a49c551358d9644d2adbc7392bbd4976225925ca1db059c876559d82c25672ac0c4412b01552e133954aaa77014ca9d553582ce54d2a0fc6db283d4eb622b93aca47f016c91f484f88e2213aa3ec44528f952c622994b09e53071c794556f823e56daa12d133284910263758408a7e7047c9f953f1813655ba2dec1610b7928f60d38a3ca7cf05849f8539585124f9a314c629272952a622994a8a79305a49e4402988ba00a2aa7c1692a9d529607e94a4aae303f4ab85569889a55a2aa8c1652aa151660b79458947f058451f528180864a02a98c10d2a614fae0b393eaa74b03dc9d2424784ce091aa06c26b28194e162b79384a4f71bb493d4531850614c28f8c4d123e1555622d95548bb30a0c2ec40b388fe02caacbc1732b2d55d62309574aa7f075ca9f550d834e543271fc65b1c7d4d2e1d6934a81b303dc06c535184fe4d42303c6df0c0d230637888c08f53057c3d448ad84f222b2448c66711212ade3158ab6aac70284ab145e3809a178aa6ec10b29b927061f089c090231bf4408529588aa4a52919c457246543c622a90f0a1bb011c86e55e18cee03a418755df8b4241b489f55dd87aa4232a25c6d52895576e1de91fd2ab9576618e92f4aba3464446b874ca2d71bdc8b54613a1520e2a20dc6130835573e1ea82aaa8d3199ca3455cd8f0e51c2415c3c1031220ac1c755c98dfe1de2ae3d0a72225571630f862727251dae142876aab8709fc11a547d82ca0fcc29f840f28fa1552ae0c1130199226e41d889aab67115c265843a8a63)) (q (ReplayFast.packedGroup 6 0x3774646817f1d8e2e8c2bb86ff2df2227446591590ac65fcc2b2850b08ea5afa6eecddd16695fc620b853aa23b4a64bf44ddd82fe4ae4bf488dd224a377462384752fe215a26eecec70e86292c6ee856b0aee15d46458c3128ae1b9423d839d2d3e431c33496c12d36502ca6c85369bbb4ae4bf488dd224a05fc3a1911d0aca322c23897e71862515c1cb839d1bba431abf4c7672c371bcc62e52b9ac362f34bf48c8d078e2ddc6398a492d3a4c9c0bf82a307761d0c62e86f30a164ae489788e32f7646146238c852ff3096caf052b98ad211ac23a92b9188d5cee82e91590a165cec88b57e9afd23b1ca3483b8a217196c88557e9afd2586e1dd8ec717460b6c1e183c506262ddc64683350dfe5fe41d2961b03a62cd41b6837326ca430cb6787171c9d5fe676383b9078a51a4646521b8a161bcc90d4ec7966a3b1c64583ad053a440c8b94ec79d8e5fde5bb81ed16695fd62bf865125b53b1e59a8bf30db20a7488c817f18e615dc3a688cb22b23b1c646887518b93b1e4e08ec6afe715dc0c185632fe3142c62e57efaef2270462357ed814600da959d2b30ac95fae2bb8b34afd341f45e657e78ad6159423885831861207e8c8881ea103089c84057e58d561a8c34d972b8782184eae2972b0c260cfabf1c4db06095f862a09175085a4f940a5412f8cb604babb0c47b2ec15f7e1ed96f8afbb17bc71f57db8d5615a28bfc6ef22fd5f6622d8436af93167cbe4539f8d1a4e7c34757d78c8e12c2beacfc70b663dd2be9c10d05e25b3abe8c5ed2f9f108cb59510d8cca47fcbc3823f22195f3615d8101056d5b9e36786b72dcd4a868ac92a0af97096cb9f52e18dd60f0497057c98c9e3fb2970d2e10e952f169e88bc4af8f0f1497d57c58de62c7abe1d10f0ed10f261e4838ead13067c9d8829d05a94dde3b487670c5e4dda2a2d6890a89599e14b967e92db25b4b3357c186260ad29c0c7f90fde4e02bdfc64b28c559a6b34887aaf7b59ac8c3955aacc7598c3b3565d8d6e1abcb2e510d86224432bddc65f0ec5571eae38874af5311d4bd445c38dbe170a484d4770d25170e33386f70b8518064848600af731384bdbc45908715ed612a82a1060d5ece2028532a41719442b686a30d2e482c928530f8ada44549878767225e1a8c9285195910e2214892905d24a21a8c3b345c38c2256ac91485c30d1a465439657b1a65601aabd7c37907dd5eb61e390b2ab6b1194ada484f8aea213abd5c3790daa1c22bd4c65f251d213e32a80b7109d5e9e2a59066af4b1e0cb6357a38df61cc2b7ac3e12de95e863c296c6af3f15dcbbc579d8dd61d8abcdc139069130562b792ae95df2bbc60a5799a0ba5bcabcbc02d0062068a577c20115dd5e561e38af4a7b71f343fa93daaf27025406a5791859a4f72bc7c05122ed5e3636e8758af17117c0248055021a1daa436c1b110d916f60e080f90b7a474ca96529fa4f617bc94f5789875a416a991c4710caa02dc24e844926453fa61f58fe8af0f1e24347578588f65e0e27d84b0af0300ac04281468fff1cec929850b0ffd1f6e3409576803300643ed818eaeff583c364919d2c395c8696f82272e422342bbec4fb0cd21a32bbdc2a325715de62859180a3d758048f592ae911322242cd53238aea4c8abbbd1dd2a195dd69af80030f415dce08c8dcaaee311c44505707a4fe1d2a924c3cd24915b5e3279706ac3b1d0cb6b53f1854e587207dc0fb27e15dbe3799732ad631cfcb58569d8c865a72981c64f260557e63c195f8a42b193c981822724295db6302924aa83b193c2f79303283a49eabb5c1671b955da607781e8aecf118c28356b38dfa5acabb2d56322765aeabb1c87910fe22d48c8863307215d8627d84e0aebf4494454575d8c0a171abadc4ef09355d6614b838aaeaf47ac3a85755863a1a42ba9c453062d5d461fc8420a60342148929300ae9f17b4457c66b115d5d3633484e4ad8b1994b6254538d2212c42f69452a5371b9c925841f0bda4a6c29952e58cd24b92971c56f25c54d7e0b2935eae9706241c65301a60215a2ba4c2110bb15d1e2cf864d0e7a198414b88a0ae8b5c84412574390861ab2b93c73f2e4d5d0622f853aadbf5b7cb995645a676591424184e6ac4b0a64b1255ef8cee4bca924d249210e57bab9fc2990cd60c74183573da3222394414912f0a16444cb9dc62d0ad15ce618883eeae6f18145995735831258e62ba9638ae67197c889573185320c22b97c63d0d1d5cb614e8326ae575714af35729852e5c8ab93c6772d615c960c48b6eae470e2c8c38750ae231994b885721902e0d0a5c5cb8b211e2f6a99ec1d72679441e2d0865d220d5c7e14290e2ae3b015c02a81e2a66f4cdc468571b8d5e2242b8cc4650a0d5c5e33090a790ea429c88b5715815e068a9c9c3cb0cc20a5c9c95713a7a231c2b2bd0a9111d23260c5873d1192594441296570ad15c46302868eacff11d4b3f477b8dfe1de43bd86730b155c3e37f9204ae1b03a40f5570b865618a2b84c6530811513682e90a928995c1e2f79302ae0b23549685209a4121d32b81c29707214b3619592cd283554c613c9530ae030f24af1530587924c129d0c33727413b067608b38adff0f0484156fdab8258c434956fb86f21bac82956f98cce1dfab7bd05d100147f61bc91fcadeb199c82a560582e65812b79c3c52671) (ReplayFast.packedGroup 6 0x1acc22b923e96ff16ec3c44a798b4e29941888321064a2f4c5d492a711ae1e5c1f783bd0786307cb4e8b7e94e329c42f78a788b770c441ba98310d8e1accc2085bb0092011403998438e4e14e2c20c6bb0d92169c5349225a3ae0eec436d2250e9516eec1887030bda2764c1c87270d1616ec1ba886d307f5a74c1ed8031d8121b618e831110da2fdc60d95db17a121b61d994f88b770c441ba983d0e9616ec4368bf68b771b5c32585bb174e21b61dc94f88b77234440b88d3100e47cc1138d571aaa16ec15a834306921664197886cb07b169c641963b29f25a741d8583b983e5a74b1d58398c721a348e18115213560de35d86c90b5216b41b688ad273160d60ac81db247160ce32182d3063a0c8c8995831991e08045a6582f9aba0ac465d582d9566089c5a05757aeae16d2c15cdf31bca125465857b38ad65ecac14c10b0121609e1ee8de0b04b089c6ae4d939abe364c1588cbcb047357c6d583411a09608613e9132afb316a42d597d8a6c34d84641581f875e42f4993581d8b4e16a470f8d5f1b5634141a08bfcb00b1b2435d836b072e02a495c980507c9606e35d86c905ea0bc41b558198b4e16b4164981784fe08da40cc32b0db60a44113922310320d0ac0acd590b6637aac09c45f0a6d5dde6578d3301fe059cbbb581182ce03fc3cf91770f561f0c05c980f801a4faac06c11d0765602e6a98dfb0b663792c04c1c5037e33746a0951f825a547ac03ccdd1bc20b946ba58058c72190c1278308b00707dc1008a98b003119463f4bfd97fa2fe42f78bfaafff2d2c5a085ef168d5ff631f868ea45b19ac91657fb835206d472157f7836606d471b505f88c6417a9a2c6d126895fce329955aafdf3f541f59036ad1b5a341d257eb806a096421b57e9877241f2772c0450086011c77281b11c955e66bcc88bca66f4cdc3a857e78a164ac2ba5c6190c360242b9ec78723cd4af6892879324a21a6c95e517b8cd2016c02a847b22f55c8e32f979cadf319b437e85eaad4711d494756818c125a02b48c28d0ca60f1433087390ae611c444e88d31196228482e86a12671463e146918eaceb194c1e2933906260a3447088dd100e1e4c15c81b50e9d599e36e945aa4bf497c06b565f83620254b3a563f87d64012a7bc05b29ed588619a825b264e4c641b5961b82ea554ab0bc8dd210a4e461e095de8f3355743cc95f6a68f0a441e588218cc22082980c3ad053a4d1c3af52bd8ae6493295cc36b03a20dba88ec23f113220ca886d2430ac9442e0d88e5e9ec306f475e4c8d8dce1052645c50b2e7a4c041c988dd190b18bc8894c738a1658fa460d13f112e230260bc78311752fce19586d92e452cd634e833e90671bd488547a598e620cc60b87a5191a0f0459a818917e64ca48c888e50f4a3d8464640e78906039c2754bcd87821bcc28581890ad25cf4b2f4b77877a3f0a3d2cbcd191632145bb87a51ca31b94a184c85979a5e9464547a5979a322c3d2912f1066305c0c597e6979b5fac5e64c5d8e7a0cfc46988cb2d22599a5e6ce5116ee2f346428c5c9ca320cc60b87a5225e062cbf590af2322235c3a6874f0d36585a4bbc977072132163d2912f2fdd0f2614b83c898ff16a42d3861c9193142c4644bcd97e620cc60b8e510c4e187c64683c12fca192c63f874506561b64314838b0dd21bc44138c8521ee5a84302910d179939466468833182e0f047284e9fa3e64c0a728cc8d1ca219646428661179a5a8463f86d72239394672888cb191a4174b0d91129ca3506c5f94c47878220864108c470d3a4e42623d1130d2e20823d2cbf31066305c59a8c4719161e9447188292aba2f3414c831d1ca21e0c64683c1257a44fc5bb96a3190939464148b3518e620cc60b955d179a0cacba583c111763232623cb3517e62354968857718e52e8e3298291105223542bb81890ea21a741c847a597461e945d188291066305c4718c47179a0ef4bac966b0d4a5bcc64696c716ee060459a4c47905220cc60b88bb191a0f044558e9f16691e964148833182e238c46a82910e7a4ae45e68f61191a1e0c64592a70ca61d2c34c869d18fe0e2cb508e51190a311c639865b08ea1e9295cc833182e238c41488d5077a5d6434e86a5254e5bcc645878319193d864198c1707825fa27a2d12f11c621fc8c88ec787824dda20bc6e70b4e1bfc3a08299054a452c3669615082e4e82728c833182e0efc4e08b769bbb0cac45886d92e893606141823698630cec15383aa906720cc6ee932690675fdc1e98832949755dc06248339d8e2e8c5e683132fee377495c8b3510664d9488c964105523d1485b81a71ca120ce6c08c8b17e62cd45e68833191a19847638ba306260a34bfb8ddd2572292c524911905520a9c62e86f32de6238440390f72bee591c1738c7f186208fc37184152c420da26c0cbcd10663b1c5d1831325721d143c48fc3257237747b08ec7166a0e9c0d382a928ee39aa419d7f718e61cec1ed8bcd1d8e2e8c189828d25725be41ba9365138259046238d8107de20ccb3f865328d2322ab7cd7f718e60f6c5e68ec717460c4c14692b9066a270437f8c5d188e0dac28584750cc608fc173880d224a5de42b481a9166937766ee8c72ad7f11f4b0e51739e6e070475d4ddd9bba323459a96bf07b645cab5fcddd191a1bfcb5f8c8b1bba224464656bf966a))))) (q (q (q (ReplayFast.packedGroup 6 0x16a42d68d8f194a0a24c108d810c3a116c2308467007603fc6b08d47087e11946c28d831b1201441308d8707e605bc3cd849524c526be3278bd917aa49fc5eb49ad8c020ab4b20837d0b4e27641c19495135a26bc5e98bb32e966092a4ac60107060e041be85a7062652546c7861923515256300837d100a0c4c4e68ec11b1d2d5615686430d92169c1dc83a9218653ac5a0862b100a2b824b9c973147f25341008a5292e75a74b43860126c62d541a9969d06fa190c4ec950f05a60e5c1429803147e090c30c83832e9625cc0f68950947f32ec6918a3f1a812d56b4e860106fa1aec32186c923ae0eac94289d905a660cc142837302ea02448be86191bc2601cc048b54a6c71804321936327ae5a74b43831d13b20b4a9ebd211131d4d8e15697e8a4ff556c93f927a9d830e0c39294168c03180476094fd0c864d8c9c7c2d307714d8e76094fd008660fc1d94d2b9a560fb46964fbb8dda3eea9b0cd0726af0704661533784fa0972760c37d1d82180435d86c907720b34c19836b07660f4cc1e51c788ce31fa8d7c27922653b066e78de38d0e374a6a2c089010e31fa64acd8b1ab20ac465b4c399af235241588ca6980709ac1378d468c0318049c694b514d12e0623385388c031aec3598601296a1cc2300c601238a18e45c08691306e05dc2ac8bfc9703011c8e286bb0c72169c2d686b30c32186c6c0872329121a4c0489213306d299e35d86b30e621a14397460186fa1aec35994b50e5a1a2ca4c45bba2664e621bec5bb06fa180453386bb0bda1acc39884630e5a1a2c2d385ad047208ec87785f10d761b241b7836b008e47142d494fd18720b3c6018c8903ee60d45c04c3998720fb46c285d11ac130e66b185d11b3d300e35d86c906de47142d685ab300a04b401b4a678d7617b42dd86b306fa1cc4300872d0d16299c60185271871324e1dc94fc98071aec35985ed0b760df439686010d16299c3988c030a3e30e6a4a83ed180f351c2d98d8298071aec2f685bb0d660df439686010d1653f435d85ed0b761acc1be87310c02118c396868b0c86169c2d583b905a62d445b3c4ab08412d4636386b30a751806c188a670dae0df435d86b30bda16ec3988703238a18e432085a70b561a44c1b817716ce17c45fe86010092149c210851f096a02d4088809106460c7c13c8c03180e30e45c4896b076207dcb4e8b50989f37dc2cb8df298731b5c11396591765301e5d3965917a1300e2d48d551aa635646a285d10b2e32225fec5a70b5a011c13f91af046d180631c85ed0d22471432085a90b5a180413c825d063a0c84c0d80912986272c9a78a53131e283411389fb09de3552300d4950bda54043004b678d7617b42dd86b306fa1564398460184e6540c0b68a7900a22d9c6aa8d53020e17443004b678b66082c6f38de5020e552a53ccd450b6635a2533c5a726c1298e32885790e9d0df62f68a690b76169c5b38c930bda0df43c494be86fb169c5b38c930b5217b42dd9837192217dc2fa98310d761b242a3817717fa298c8d48321064a44cc8e3837c94c718e423187890d190df62d485a719222f4c32e83110da2299c5318ba9064e194c953828d01ea29e4469837d06f2201c87b879d056e47ec3f7954097fb0c442d485a719221bb43688a6714c61aec3648323063e09e45d48bd306d6194c9539659051a19741dd88d311a2201c87b884301fe0adc8fd870b20ce55041be936296cf60c42d385a90c962d9c6018c952ab6234c4038c0706460c7c5388bd52bee2ff2603c5a9180632542f685bb17f22d9c8e29837180e18e43c4868d303a52f408a81732b71301ec0c87891ba5300e5b387890bda18e434685ef0b52169c2d58c6d1ba660646af85b31be21174210913b09f637f42148c4e97f329bc2f78a74975b30e461d4b7f856232ba5b3c5ed14d318e4bc345bb8bda18e42dd868f14d21e22538cbad0bde2eaa534c5ed0c7216ec3478727306229a434886c70d661d2c5b38b6914e2011429c4b6980922fe2538ca7116cf295c100895094e3232c8548a710bda18e42dd868f0e4e1a4484d935702261b1c32186c90d6614e486183b907525424a918ae115ea577c5594a718bda18e42dd868f0e4e29a4348983108ba2d6453892ae96b31b1c359856b0a6529c631c85ed0b761a4428184ff08ba1a3c393983114d20dd45388ec116ce07dc5b488d1102e234c42886d70c961b1c35981f72eb62d642d9979b0a712d9e0fb8b6694e3234c42886390bda16ec348850309fe1174347872713b21accc188a690dae192c27683750d8e5a745388c0716fe2f7c6f18c02980f1b1c3598be5180e378e29c832b02724cda5bfc64b0c865d6c85285b3016a0b4c1d88d4c94e3234440b88d310a2192c5fb8c1b189630d419587a3093529a62f686390b761a3c34898310b4e29945348a710e4e2dfc5fcc5a70b5611749c7909a96ff169c5fc86d914ca0dd436386b30a7214cc09c856b0e9a234440b8345065660ea538c5ed0c725e1c2ddc5bb16fe378c2d48a710bda18e43468dd3022a0a1436385a70b561accc0c93731abe16cc6f8804908ba10843b593d69bc717b431c8b7f0d1a16ec14285a70b5216b45318a671922324c2fa85f7308a37f42e88d7706a20d5c12e82f11bc6349466f81cd26e6341408c815f02961f3c07c9176b08b1aec36486c10b52) (q (ReplayFast.packedGroup 6 0xec25cdc0450b5a16ac0548127006d2e560ed81369723342c69185d11a2d2e16a0580750e2d2dfe6808cb927ce347a4f3c8191be5273625d90f0935b26b422984511bfd26b69b38e0c9323111c2228e0c931f169c2d594a6903338142e88d6c8b9f18e4320850515021a422cecde50b66354a1d8c3152c1d0df670f8df10b66357a18ac1970332446a014c5ad0b4e00a408e837d0d661e1c87c82370d7618e432083b10b9e4714c1b92830e5a1cbc0bb85f1062a1a2440c974b15020444086832109ca00a43c386bb25060c5435985f10b5a169c08e90f9046e16a42ce8c91189a30dcc15842918c9167635d86b30e5a17b42d4859d131e2fec5ef8be5305610a45f5498f900a089c5c08bba903319042d3804314ca263c4e5934f044e2e044fd45cf876200a408e837d0d661e1c87c86bb0c72190436083830b9e1a348e181152b22564c19389ad10325b8c100894c90330e0c01487870c721a348e185a70d6643e408a91a913220dd418889cd3072279440c89ca939b273440c89e6935b00a43c38a5314ae60e22e7c37d0e520ec434485ed07061acc01487870eb604742d389ad295a173a4d6c02906fa1e1c30c831513592d660889591216d173ec0f85ce932300a43c3811d131e2644c1c86890e5252b45d343b180520df43c386390d1e17b434985a7023a1acc3ad83b100fa043c1d7969d245a600c2e7cba719062fdc4028bd087630df401487870c721a3c30c86b321f2465c1c1959324de00a43c386390d1e186418a86c7232e1ca4a71437d86fa29c4014837d0762173c08e8ab316722d643428d8f06260facc01982715952d660148b390c721a44a5d94b70eaa53e21bec5cf16b21a2c3438e0500520ec41be8b3896b30ec42e78b391c3e1a248e088c694fb119c46348a58362069c672459d8b522eac5c88b9b172a10a4c1543b18b9e00a44528a71076216744528a71005204742d385ad1b0229f4a7e8755292208040d481b5174e34ac38b8ca507da30e253ec59d114a29c43428029023a169c2d68d810b521acc4d793950402047436386b30a66160c3aa80cd16aa30d2538c6390d1e1a4c8cb8a0f85126002452c5cf114a25ce34586891c3d22962e780290c722294463868d076308045298a570761231e1438c7e914b173c014811d0c7222943468467295a2e9c8f39631186a02dc65e48a5810601ec01486870761214e2d385ad302d173e2d48a0f0b9e169c4b945cf8f4a17bc644459d8052047431c859d0b4e16a4044808700fa18742e78a7d0d22044c282850114e232445d48c83186e313432a865b08da58ecb4e8c1f0e7a0a444528853118e3192538c5a70b56022421085ad023a021c11b85a914e22eb46038b59194202dcbff4b598b662dfa53ec0890b52169c043861d0b5a00a408e82370c72190408881150d1a283c53e8a81175a2d64c0a8755170216cc6da4b819aaa328424a8d5096b32d642d984931aa92d6665784971bcd29f632085a70b56435425a8420941f169c2d48c8312e70804bff460186f2576a2e7c0890b52169c043861d005201d403e86390b9e045434686011b9e1d545238b388c0302242d485a7010e1874702837d8b2e0df470a45cf811216a42d380870c3a00a408e86390d22363c2e78ba704022aca2e7c5a70b5a021c0898237305d0ec6523837d8eaa373a014c0290f120ec41be8e1e876300a41218600805325cc53e83b10c0218e401487251d8204442e740298c020e0c1c083b106fa18e436385a70d66283c6e78b850d221a3c0149842941f18041c1838107620df431c8dcf24de2e140158691141e044cac94a0f8112140c0634973876218041be89731702283c5d78b5914d22e146e74b5988ba118c5ac8e150e3a00ac9374baf870205e431c86c70b4e1acc5d78bb30d221a3c01487270a652ece021837506220444c20909a941f18041d8897317020e040bc80430d8e169c2d586b30c321ca45d78533005210845348111170a5d2c860805522f6283c6de8db9097a333a5d7c17924de00acac9871d022229a25c0cb81171b0a249b94b818c722f4c9b949738762180431c8973171a26bc5c08bb3175e2f4e1429786976718e422e8691059a1064b184baf8c0225cc5c689af0762010c1ba86bb0c721b1c36485a70b561acc210945f2f0e05f418881110ed648948d449af8b4e16a414489ae971b25cc1d886010d8e169c2d586b307020e0c0148a69170a2e0423087291713517c2104a698c721a44392869292e70ec430086390d8e1acc4b98b8114d22e14c21868e94d325cc5c083b10c0229a45c2c111059a5e44b20932707692e061be8dce92e718044b989ad8e5253924b9c60105122e021d8c973135a0ec25c0c6c70b4e16a43598b810c392d566558db5092a36f24d7c4610c390ec6300837d0c862764121920f0762373a4d6c9730c020df42d389d907020e0c4d689af055a0ec46e78d4d0c323b048d48227139926be4b986010c8627641be89ad241e18041be899107623b046e749ad86ea190c4d78b5505a626b25aac5a706420c941d88b8517522ebc5c48b8d077a0a5c3258bf31bba32ac0da982c935f0ab44d6c3b11b9e1c946e949738c020df49b18b550c0225cc03e969d13b226b41929686935b190c169968692e74d8c300837506fa169c2d48973055a59044d68bb3062626bc5e94bb38b4e) (ReplayFast.packedGroup 6 0x2d425b881d11032cb42bc8af8903b15ec2be8c2a8913004c67a8427195e12242be8a350b03502c0d48d328913109c596857915f2249c0098cf5008a32bca058d330b4e2c9c2d48b290c861b242d685ab0912030401b81251a2a06ec5468db50e962ecc46583ab07b641748c28028891332bc0098cf5124e502c699956319a206f45468aa70b4e2c9c59686d7195e004c67a892728161b24b2c8db5157e583c1da44278ad6004c67a86b30e8a04743ac85950b2e37a46f394d902f6118c6f28427195e2e14ab195c1022634cc6688487216e06a407c802b2b222484937825f1b3a16040b683ed1102360c9e98bde884f04740da8aa70b4e2c9c2d68ad50476089c6a8437f98a22c5c2be8c568453044c25680cd023a16120e6c055173504f65cb80b71845004e6f6813d0026532c2138caf036637ac9e1837f1b0604140e68d9d091205a440e8de92b1e345408c82290281207609c86c70d66151c29c4427827a06c4009437f827a004c1bf81b1195d0dfe09e801329965e446da413d839a3674137826b17d5004e2138de7039a36740b480131a2a04641bf8caf091204f41148109306e360a244c1cd1b3a169c2d683411aa236d4167823a86ff004c68a8119084e379c0e68d9d02d2169c0818229027a0d04a688d508453013c6f381cd1b3a05a401e85a90b561f0c8bb843f088610e46f24013884e379c0e68d9d02d200f42d4805717ae319440e87c3020e3244668804d0f361fac2448d510682553c09e8d33022e004c114822d1ad232bc1588d8315b60dfc5ea8be49ad316b42d580432fd912262138de7020e2f5c6488cd1039a4e346c1804d1b3a05a401e85a70b5a43bc11d8d69055a1222648c4271bce041c63287c317ae015c0e68d9d02d200f42d385ad1922360c6dc8d51008e547c69990ef296a08ec6da8d691bde0ab41678c37195e472c5dd4db998ca1f0c6488d83084e379c0838bd700ae07346ce8169007a0d04aa7813d1a660024009951f0f36010c3f58caf056208a2648c1cd1b3a4e346a8954f1a66073cc0d93d498cb109c6328c909b3709e417891329923109c6f38bd7039a36740b4803d0c7245dc0298051009a37946b48cd11922023c22d913305e21a42648c03d084e379c5eb81cd1b3a05a48bb804d19a2014c6f285a90b5610dc26d8dec97af10fc2218bd697b30fb46c14bbb812e040405c4427839a36741f68bd8839b04e435986c70a762eec21381cd0c864f0c4ec82d31b6a0ee4626c7551be1307e13893d297f70bd4ab34bbb977607325eccd8317771a2c6f844279a66109c5cac7bf27d1073609c803d0d8e1b242d685ab039a35a40288c651776360c131816707d6375c60f82db05be334402a8c4d17b2010c08580a1006e2e540754bd9989a07346b48bbb1b06098c0288bd9007a32bc5fd9776989b2eec6c181cd1ad200f4028842718ca098c0b383eb1bae307c16f8cd100aa0b6c3df85ad0b56559c054807d021600dc657811727d5307e5ec879f0f6a190418b82ad17f637c46da8caf2ac633449dd8d332c160e5c258875507692fee2d385ad055a0ac49c48d5097772fec6688c1f195e025421381cd1ad231940288bd91bce472c01e8167177606c46a882c504c21e7c3f187b5192207146268dd69923035c2778206989b31341a98d14983f2fec6688285039a35a4632805117b200f42d385ad26a204446a882611b6a0b34bc883271a660b6c04d8167037a1e7c3da80d497f7307c0e68d69084e31944ec8bd902ce1efc8e58caf03624ee46a88261021a0a1419382db17f531966f3810901fa040c6c18cd1195e307e5e98db4839b2f646f3827b2266073408480fd1b060bc46684bd9887e2f620e6c1cd06ae34540af83511bae307c01e91770f9e31920e6c27b22660b6c1a88dd706ae34542d385ad19221f3c3db8d9b1b060bc466881cd2f26036c65784bb097a4d446f28d512fb209b46f74d9b8b4e09a48778d50884f1f2c2138c9186ae0d4468a8dd718cb070ca8a4c0785121ca4c004bd98b4e16a46f3844f2a0237a4394957e884f35a42138bd91bd92ff60e7928497e7041c1034beb9b064e346a84bd982ce0d4c6eb87f3007a2f645f58bf31bde2ff410589d91aa12ff6a078249048a33442e882db03ba03c426d8de497e72f641a98dd702ea01443f9828913b23544105940f048a334416d82dd03ba03ac6c1801b01425644657843f180e1e6a5f5c26304ce360c5ea8dee97b305d402b808917b209841318d5117fa360a5ecc0f501120d4c6eb80510fe6169c2d4879b17b237bcabf89d90e5235446f4820b089e503c6f3810f19a1109e6b480510fe61f2c01e86bb0d921b042d486b31a2a0dcc0af81192a2a053c6268d8304c637b45f5808901ea2fcc91f879b19a2379416f842726d52fae5f581c119a12fce35d86c90d8216a4359808901ea043c91f8bf30f352fae08281bb0f3634ccaa18de72a7e2faa626c1c119a2043417a9567037634ca61bc05104ce1e6a60fc051009e35a41ab8d14980f040c07b8de719a201548564bfb80a23544a81820b24ed2fce6f38beb888637925f2c5ef1bdd2f7e3438dee97b310fc2238bd78be237925eac6871be12f4e05080c4977760646da4bb3b01a0eba5d7c0f9020a33225d6d5291b352eae13e9800975306ec0de8cc087630ec402c86390c860f5c8d583b18d92))) (q (ReplayFast.packedGroup 6 0x4c2308421090e2d9c05f8df30a620a241438d9f07da361205fca030b4e16ac00984610842121c5c48b67296e02fc9c485311a6e2f54a058d190a7e28529c4c07905120a1ca058d2a817f280c2d385ab00261184210848717122d9ca5b80bf035238042988289050e5242298cc7f0e06391a05fc17f0b4e16ac00984610842121c5b380490b5a14c4a2f8c7f0e064e2402b8125017e45e2a2fc289050e4f566d083ed1b0d14c6222805302de169c2d5801308c2108424385a909f2391c42e88610e0621bc3f3861d0a62154c103825f0a7e06e43cf9605007e3422501d3b9140637d29dccc910025280e0098b8916ce52dc23085a70b561084501940b1a7237fc2438641088613e442c91d1272a335c085917908220a249d1cd8907da368a9cac1bd2949280e6ff805500b645ec66b8df5097a280a9c4ce471a6e37cc245c48b1a312da65b489ae9c1f1a14707536ba4c632ec65a8cb7194205bc2ca936a81bb03e42d48013227626449ac94c116ce498c06e8cbb196a32dc64e8cb11942165429f936b84da1e8206ec01316ce498c07c85a70b5611742108487009218e42d68095058a1eac3d3879f23a2097c906922d00b20b6c01b809101aa045406e81c118060d446865367837637aa961c5a90026117489d89912982169c2d58421090e1b1c359853716ce01242d689d924c64b0c02a810f039a00dc871809304be0a149a79363820a03fc652534fa6b24d3c3cd91cb01764d7e65a8595196d26464c88df508a637ea9acc16f02c2346a9a7d1770f361f948e58207017632740dd8c9ea587498ca608cdd19ae33646628c991982334c229816f0b2a09b407f929f8a7e1e826b5c05300a235aa941ce05092e32ea67accf51bed49fe24b82c4a4ef05bc0b68da2a4c700fc01d8ca0a47f013400985a9037a489410382db0fbe1f948e89371097643c49169177007e3554a528d52a45b097c899920ca44b06f4b3993ba843f041c10f520f8b5216b43cd920d175a22b4a7e51c1897a47ba8d5c03d007e339a760c6bb0d9216a42d6825d05fe0db26f8ce0d2a4a37ea6f7cd23088e345a6f6cd391a821c146964deb823e4d7a6f4c725135d379e9c686909bcb12bcacd4dd780aa012432085a70b56117c28f817d084260a425a4db98512438a6dac4cd21e1231e31c88c70d25367631c868c9b07089c6ad4d6989f643c26a8c6390d2134ce0af97728f731fe43dc4d158d0a32f20b8c44502e133d6704853f1a39334636385a70b561accc098420995f1eec43084f6992316a489d4c658a7e4d7a626c57106fd310636b946c985730ac61f8577189130ae2be857118812fae38287a496cf169c2d5845d16cd2f9670184bd1bf12f7e36b864b2ead2f5e2d385ab014612bc96195ca97ab015c0968d6897131b1c2d385ab0d6611845c44b858eaa161251acc210aea30fa39ad3a30171122e29f956e884f551c39a42af82f65652009c013055e37b45c28df080270abc0098cf50d66122c6f484270a4650c2245cde71be2122c15787850b321e92245c2af1bda37c43b98dd709161a1c51a448b9be20abc2458ded170b1dcc6eb868b146b0fac6c1448b802633d46f7848b1bd21c146ce87030c721a444b6c28526e5122e1578ded1be21dcc35d896d08c62244213c427002633d43208523091637aa4b6c01319ea05ec381855c891712c45d942af855e28d46f54489824a446a157c489170a1c0c01484271bda1aec32086c70d921acc2b582af0ae215d42458bb30a6612c45ea8bab180e47242c7448b8bda19042d385a90d6604743ac8685096230b46178b8f0da625b48c242af8ad619042d385ad0d662f5c08e87591b021a1c3428d511b06379c25885970b4e16a45988b3315f62aa4369864d0cb24a7c24582af07ce56da5ebc56b0c822ecc25886851be112265c284270b4e16a46f78a351bd612245eb94930ade2cfc2f78b4497af169c2d485710aee321c2f78c8097674e145eb8bb2891328d46f58def170a109c32085a70b52122465784b7036a2f642b6948497b3169c2d494ee8b9f165c0da8afa8913047431c84892c6257043484489823a004c67a8a350d661d645c286410962173c85b802b24de36742448de902f6051a51acb850e0637c49ac8a350b092e165c28df097af15c42ba8c3297ab1904bc14b9b8f4a15bc2b88b48970b109c6f68641170a1e1c5ea8deb173615dc2ba857118665e0c2c44bd5970a1e1c6f6801319ea148c2c28de9090e53247238de697371e1c2138ded0c821b1c3598deb0a661c9c2c48b9b096e2ece9c28b370ada2c0a5cdcd9d0d661b1c29994d90c7219045cd8bb317aa12c4acd84e497ab1a2ca7e4bb3859a2f625cdc6390c825a6cab195c109c92e16213801319ea19043d28789023a28d46f585710ada2c0425884b70a0a1a2c85b8d8300560fb49378d9c946b1d546da4427946a080421344898e0a1a146f744278912109c6f685a70b5231bc6388c750dae192c6f892af11a6232c8f9905d0b6a46142f780290f4a1dcc1554a35884e122459685a7164e192c36b85a9165237c495788d3119647cc82e85b5230a17bc01487851655122621384891bd5160625695c0891331346da4427802633d42138b25091204740d481b51a662e146574489884e28a4592856b002633d43208c750afe309c2c084b6884f15ac32084270912) (q (ReplayFast.packedGroup 6 0x16e66c78a5f1b15083e0098049028a117410685b901ba173c0b780bf0b520e4c561803b132236d43f88b69041e47724c8c0bf028a004c22e85cf041a012406e8393158600ec2dc816f132235ac52d879f0f562da206ec20d028a015c0128077238a4b0c4ec80dc96d308342e7816f0b4e16ac009814508ba108424380bf009216a41c98ac322762da22dcc5a70b5a16e25b4c03b01760b140078cdd198e552c6694a5b841a173c0b785a70b56004c0a2845d0842121c36386b30a6e02fc02485ad00aa043c1c98ac301fe296c2dcc25f047248321c9c6bb0d662da206cc20d0b9e05bc2d385ab0026051422e8421090e1b1c3598537017e012435d85a9020a0e4c06c8055021e36d44c885b91ad6296c5618b69a1361cc252dc1cd00761e7c3c887ab0176024c006800f012e122469493f71a0d16e610685a90026051406c8db513221b1c359845d0a6e07341c981050b9e05bc2d385ab0842121c05f804914b62b0c2dc8053126a24ec4a085ef1bf516e601d85a721ce1e7c15682b10f564374add8d2681b3004c0a2845d041a0e4c08285cf02de169c2d58421090e02fc02480d90fe2296c561820f0b712b0e65d8cb714bf1654a794a5b8d761acc398838309151fc62d385ab08ba10842d48053009a35a466945b98076169c3cf90e70f560ab415882c521ba33121c9c27104d209bc6ae89d91b51083e00985a91322114c87884cb1c3103660828311041a173c0b785a70b56004c0a2845d0842121c05f94db29c2083c01d80d91aea331c229968481b302fc0a285a70b56004c22e84210b9e0834107803b29c20c44a6d810502de121c06c8cdd08a630dc873879123960c4c3f880bb001e091206cc03b0b520b1416f87ab0f4e1e7c8e88991139a0362107c6430c720c441848cb71932328c2ca82df158108362e7816f0d8e1acc00981450a6e02fc35d86390c861b243449363041e0e4c184820d1946326465b8ca505be1654480862b244a2da464f836f06d607440cf420da9c2004c22e86890b4e16ac21084870b5200ec1068d8b1ac233242ca82c5125e1eac5b48d7904ca05c46c28d8d099643c21c9c20f0d8e1acc29b86bb0d9201545b4836f2b2e0daa107c05914b50836009820d1ae216544978b6907da358a106c6430c72004c22e8689061217b42d385ab0842121c1318a5f058a0b7c3d587a715862adca1387f523a20914bc993bb0416083410781c50726595c2dc4a5f80261aec3648cd90b2a24bc5b48a4506dd173e52f85ce97130a248bc4a5f9c1e051252dcbab16d2299a2e7c6c70d66004c0a2845d0a6e169c2d58421090e02fc65a80ff14be472c2e7803b1c1a296c4c88d6f28b230da52fc0bb058a025c66b81cd1a71296e0a280bf196a173c4c88e0d1bea014c07f803b0b4e16ac009845d0842121c36386b30a6e296c66b81cd1b3634e46c4809704e229149a74a5b81fe00ec2d485ad058a1eac3d391d114b6097416d9793038a07046ed83611a35296e12f827b24ee4f4a2e7c0130b5243c42658e0a891718e432185a90b5a09ec12e90c506a2045494b4145817e190425a81450916382465a84970b9d122e0a280130b4e16ac05f8641096a108422a8461087e023ca5b816f0916154c438885f14b6217c08384f914be00ec24b8df700a645dc139826d1b4a27646ac4a5f8b4e16b4658805304724daa52dc1070026169c2d58641096a1084230843f1c2a4a0c27c448b82de051400985a70b5602fc32084b508421154230843f011e023403d8cd1296e01242d4848b148e38546fd8df12506581457f81b9085247ba245c641096a1aec359848b04e609b451a8a5b0e6236940da849717b22c0252dc9d9241a354c29f83571a1128d665089d9194d122e51a85a70b5a122c11c9262946b2914a60448b82de041ca5b91770f3621c48e585570e06122c51a9373192528d6a5b9492891707342458df7196228d4669448b8c8212d4a5b853f0916554c64e8d1d198228d60da927e8917190431c84e519b62f947088a352925051600985a70b5602fc32084b508421154230843f011a01ec66894b7009238046ff8cb31c0a37cc0b7803b036a03fc029814514b61e8429f848b1a32380caa9923894b709cc1368da113b23552245c53f1a32380c0ee9604828b049c092848b1a6d02fe00980490d8e1acc5b380bf01ea041c082821f1b0e0154050911b14b614dc02a80490142446c0a28a5e94b72e24143814522f102fe36386b3017e14da477c1bd238123b64768d3b034a33fa476c1a903663392213c04b0b4e109c2f785f711da01c2213c04b0b4e16a452d88ef0bf601c205fc427002602fc6f651b39a6206a46e2448980ae12226f6c14714bf00ac5b380490c72190c2d385ad0d22297c062935128ee1064a934a5f8056009431c869128ee04441918090884f004c5b380bf135a52dc02486c70b4e16b42d586b3011a022c03b815d084214dc0a28487148a49bc5628239006e02842138a5f1a8248fc66e4a5f935a297c91f8cd519ae332c3828e4694bf34e469b8ded1c8d109e009804914be324c8d981a91a72349c2138d06a36738246ac84271a39324e6f681a926fd02fe00980490d76169c2d685ab08c22e2421080bf011601dc0a2817918fe00dc8de80c10d0e1e1c64940bf802616a489d80be9407113c27991b30aa502fe50185a70b56) (ReplayFast.packedGroup 6 0x51400980bf131e539c68189d9041d0d8e0868bfa841f019c009920d245a35741a882db04d20d5c6f08d8f1a46070c6cd951519ba1f3c2de87b71a825e4c5eb8cba802b38341368d56800b004c05f852d000a33f4a888145041e083400980bf131e37fc08389ad072634e400a8bd7196900560028013017e263c4d6951119fa37fc0838145041e08341c98d39007a38346fa93d30fc6005402481b127ce081c68d80572a3e0d4c66b81c51bb5083e00a8013017e263c0028dff020e05141ba89ad0b4e16a42d590f108aa12ec210852d090e12bca888cfd09e632d41b181b110ba24b43cf4015802616a489d814506ea00541b18005196a004c05f898f1bfe041c4d6820d041e121c218c013017e263c2969511299e1e6c0d891cb017600346e5420f802602fc4c794d71bfe041c2d385ab084214b40469511299e4f9c1c98d1b2aa6546200ac013017e263c0028dff020e05144d685a70b5614b42579511299e10840448455041a0e4c9d89518800b004c05f898f041e00142cc8145002602fc4c789ad277208340b785a70b5621bc01e879b00e2472c3df884d1032108404484310726546400a93b1196500566f993eb27ce005468c842f06ae279a40cc013017e263c2cc8487095e2064659486f800a004c05f898f0a5a533a0aac79b2396109a002c145002602fc4c789ad277208340aa816f06ea169c2d58005090e1084296808d10de21c41b1879f0f421f8c4c88c9b19c63404aa988a519ca081c0df835319e52646106816f06ea0d8c8dc87a1011a0e4c4c89493036232c429f8c9d2aa632e24c8cc9f114a524a438c0bf0026263c4d68145277216ac2d38005090e14b4437887108420234044820d02de2f5cacd80c70056024c4c8803d07261e7c3d08d3519861ed429f95711a0e06e40ad499199f2339465f84bd195e4e52438c20d02de004c4c7843119f600f43d0486f8026263c10f959b29e9001600980bf131e083c05f8013131e26b40a2815527720014106816f06ea21bc438836300e221844c7852d09f233ea4a0c10d2a0921c6009898f0a5a12bc67d8cf9097a566c65f486f817e004c4c789ad028a4ee4106816f007a01c443087a109f210c240cc1b10b73603c05d4427834e56ea1b1c03f007628d2106cd6b06ae5302002c16f0026263c02485a7041a0d8c21884f310ba21843e0886f0aae109c002852d19f200f49f480711a6a0134a60951f19a5001641b93d3000a10b42f78a38886305bc009898f1be6014c29f8e031a3205d4aa98d37072614b467d4393834a173a1b1c013131e083e07a821f29ea0284ae5420d82de154c4358845041a041c082821f1be6361c2188d9b103108362a98871140654ec6f94155802616a489d816f002602fc4c794e702aa32ec1078e05020e26b46fd805300761e7c3f1820703721e6c3df81450a5a1e846818df127d605d408b815a82ab37ec0298013017e263c702810729ce05bc4d6852d1a0600f41b14145802602fc4c789ad0b4e16ac93b8155028a08347068e051976539c083852d095e340c210803d08aa37ec02983638f421e6c6f887bf17aa4fa46a0420d802602fc0aa814524ee263c4d685a70b5614b41068da31b42329c6768599020e12bc01e842108aa367c02987a10f3614fc3df8d0d27d22f54696420d802602fc4c7852d0b7205540a286bb0d661cc493b89ad041a01341c983630b3232cc6f28cd4841b02fc009852d131e25046ff8cfd196a041c5eb820d0f362e54a8c4941817e004c296898f0e0a1e942cc94cf196612bc5eb959b2972546410f85cf8236372a2dcc6391bce46aa1c9c013017e05540a286bb0d661cc40268beb06c732d46f28cd6841b02fc009879b00e21efc43994a919fa32d49f48bd71a7105560aa827104e609b46bc938d1a9105566d4826f04d6363c9c68d5c828b051407f803b0d761acc3989277002602fc4c789ad0b5216b41068e0d1b52083c29681551a060fa4a4c83791bc2050c45687c32f1e35d2107c013036214b4681420d817e004c106820f036214b4676420f828a1aec359873129e508360a286bb0d661cc400980bf041a2fac2968cfc841b051435d86b30e6206c4a794155928246e20a2d277002602fc4c789ad0b52539c06c94cf028a368c0aa81ffa27637d20aac273036203fc01d85a70b5a014c9e9879b0f561efc9f593c9001a355c0aa80b8828b004c05f898f29ce0364a6781b129ae03fc01d9277135a01242cc8da104e605149dc8df300a61e6c3df86390c8201ac68c805703a6547c272858a828b06c400980bf131e03fca8c8145192237ca0a2c11b06c50366009852d017f1b1c35980bf0a6e0364106935f036a069c69d90c3028a036410681fb03fe07bc36386b3002614dc2d4803b036a069c7048e151b4a34ec229870504e6073466c804d012a52c403887b510e656b42aa84bb21e2291467a420d81b21b1c3598537041a00ec07f81b5034e382469d816f039a430c66c8da5009a051470a84530e0a09cc8dc414581b206d436386b3028a14dc0d38d3b21861a24a48420d81b21b1c35981450a6e02fc65b81a9193e430c68a8ca7196a1aec3598cbb0e622faa06eca6718fd03662e786c70d66004c0a2845d0a6e169c2d58421017e012435d86c90b5216b410680d901ba14141c98ac301fe083c2dc88ad04f2438c048817306d9)))) (q (q (ReplayFast.packedGroup 6 0x121c31c86430b52033c16282df06121eac4d387f50122091c140820b19cd036600280130b52083c6da80d91a69083ea6c8cd281b316a46da95431bf102fe6a08cdd2a863862036c013000a147c2938cd10c8201b425a8689009216a405f80551b6a366c9c6920d01b2550ca8f8e191bf2111c5bf40d98026001428f852719a2190403684b50d1202fc6cd938d241a16a46da8d6b01b21a2c0b38013000a147c2938cd10c8201b425a86891c3e32f46a18dfd01fe083a05fc0d900da004c002851f0a4e334424384f329b2108405f8c991986051607f93e92656109a05fc013000a147c2938cd10c8201b425a80bf08be1a243f880d902ce0454243804901f2051402b81772472024408b825f027e372c3e187ad058a32ec2238cb089e7004c002851f0a4e3344320806d096a1a2c70e442181b2004c002845f0a3e149c668864100da12d4344811500925364ac78145193233746698cc1088e4f9c13982671996569c663414581b2004c002851f0a4e3344320806d096a02fc243814508420b143d587c100d61a2c692442181a232720a2c0f902ce00f400980050a3e149c668864100da12d434480bf090e16a42d681c1038a32746f78d231a260b1445691cb186e342a06cc013000a147c2938cd10c8201b425a868b1a0901b600980050a3e149c5b3806d01b233fc2cb8cfa81b301b406c979100262d9c002851f028a10842cb8cd91a764fa4a6c87bd189e47449ca442180262d9c0a2821f02ce01b406c97910b5a169c9a880050a3e355466a8d37009a381ca6c8687189e3814136820f888e0e4a0a2c16700da0364bc8811100262d9c05f80050a3e117c29380490d8e1b2402a80a11b36446c08b813702ee17c40488d6b189e097c14381451b96110c2238e04828b0814036c0d92f2204442d685a726a2004c5b380050a4e117c02486c70d9201b4083821f19f6355469b80550142366cbc593e9223635b46d087c5026e0d040bb8091050e4f34702406d81b25e440098b67017e001428f852719a2121c0a28cfb19ca083c65f81bd08421eec8e888610fbe081c03684f3192212f467c4421837a004c00285270b524e549b889cd19f1083e2d685a726a2004c0028527028a339c5b38cfb235602fc28f8cd1090e117c6cd978b19d233b4028826102da17c467c84432c9d05160888013017e0014024814500aa0284bc5911b022e43b40dc981b01d5051606c9791022216b42d3935100262d9c05f800508be01240a2876b041e10842188d070b5a169c9a88013000a149c088804908be1dac06c979125122d9c69b86390c8216a40bb85f10122139414382791a5234d46a084bd17c510c608d81bd21d910860b38013000a117c6658cc319aa331413585f119a6014c2218392841f0524107414582ce015c02d8421028a083e08c90ed17524d5a0a2c013000a147c2938cd1090e345c6608d07088623ba06cc1110b5a169c9a8801316ce02fc002845f009203640a2978b0ed6087c02b820f1a22046487681c1199d108610f8013000a147c7008cd51a320704ace420f80b601640258057043e004c002851f189e36f400980050a3e165c2218d591a3a35c41308d32828b03640b38013000a149c2d685a726a246ac05f851f12d6050c3e18145040a083c2cb8d591b4a09aca6c8df700a608de2219176841f004c5b38dbc83ff111c8bb414580262d9c0a281071b790516009800501b202fc0b385ad0b4e4d44293896b02861efc3e08b670b522eb44568dbd1bc6373c00980050a4e46ac28f8cd1090e114461b920f27f2537a06cc013000a149c67840bf8026001428f852729360054bc88cf10026001428f81b31b89005600980050a3e149c47640058026169c2d580bf131e001423084210a5a121c2578015050e03640a2853119fa06c465a40d9802602fc4c7800508c2169c00a8687295a16ac86a85ed0ad6083a00ac013000a02fc4c7801514d226ba00ac015002602fc4c785a70b5600142308421095e53d4243852d21aa17b42b585a901b237fc67e8cb51b4635bc6c4803d036209bc028820f0862110c0ff420f96622f7c59b40d9802602fc4c7800508c2169c2d58421095e14b424390d50c860364a7581450a620a0c9c74145996606c467d40d9802602fc4c780050bda15ac2d380d917be2cc40a2820e81b316ac2d38013017e001423090d5131e2cdc06c820f8b32361a0a2c013017e263c2d385ab000a118421084af29ea121c49a8b31126216646d08cb304de10c42a48b1a81b3004c05f898f0b4e16ac0028461084212bca7a848721aa25244a28b370b323684659826f086215245904015817e004c2d385ab000a11842108487131e012413e8c7f002a29a406c853127a90366009800508c209f405f898f0092005463f8a692745005613e8c7f3042016435d86b30d0e0c8493040058b4e16a42d6800504be0364706801504e2099c6c48d6f26a208dc12e40d981b200140a28013017e263c4d685a70b56083c13685bd095e108422a87b706a20d5c4ec8ce71aaa353c6848d530b3204640e18c648f6f169c2d694db26a248322dec005028a16f406c8005041e09b40a2825f04e2206403383570f6d20664ec8d468f6f16a42d6825d05b60d446cd823719ce32846a78d09198a070cbc9909d2a2908de2d385ad046e6064aec45bd93b24832107c0d9000a) (q (ReplayFast.packedGroup 6 0x32c41f985d103e632741858c9f023e06ec06c820f085e4f940a9420f80da32c400284050c8214fc65c8cb509a2118c291953881b3017407f81f3193a01a4a7a80f91932004c6cd8ca30d1232ec0368cb10ba20c2c64f81bb041e00141f9805501ea326c10f853f196a118c06c430baa8632e210fc71f0f5107ce07f805d002653d43448cbb01f232646cd8ca300da32c42e8820f00aa547c0f9420f800a169c2d4804714b216cc65041f381fe017464f80131956606402e80ff002603e464c8d9b1946328400294f50d1232ec2d9806d196217442d385a903e632b40df8b7d03ba32e20f9c2f523e232e202ec013020e017410f8bd31b79051610580672a91017600980f900ba1a2c66f40d98ed660da036c4cd0319017602e86b327860014202805528161b1c29d4065800a10142ce85d114f1017602a80430142446c0098d9b0d1216b42d3935100ba03d4364806500da460c07782db116e05140c68159022e00142d48d071a12342c68b8b9104160fcc1238aef01b21fca0c6c5a90b563e220a2c973002501b62d680130b4e4d4434480a100aa010c88d811700ca12ec26884cd00d9036600280410b4e16a410585b30f1a063463c406d8d92004c6cd805d01ea001402086430b4e16a46b98d5b1a7a347c6fc8e19041601b41f985b30ba255a45be8c79108e076c3c683ab031a3072036c1b9037e03ac17a8dde80cb01940dc81bb273a134469e40658026028402a80432236366c07a806d01de12ec26884cd1ae6045c032814b00261f3c4258df9000a55a43448e18817f0fcc215406d81420154021911b00da045c032814a80db004c16d80a1018a366c2d685a726a2019c3e887f91ace555c6a640158fee052a009c10526c62ebc0838d872ac6363402180a101ea169c268939d01de07841d8980d2be50016009806d000a4d8c5b38420800b004c00285270a3e0054a4d8cd10c8212d40f9816700da121c2d385ad01b213cc12f820f028a16e405f87ab0f82050c035830b04721a14906949f06ae348a2dcc27104e609b440c8d78841f004c002851f0a4e334432084b500da3294138820e81b300540f98013000a147c2938cd1090e03640a294d91961036600980050a4e147c00a949b19a2190425a81f3090e16a406c85b900d61f0c3d682c5227632c22dcc013000a117c2dc85f11bf116e6a6c8d172b1e34d2279c013000a149c28f8015293616e46688641096a07cc0b3803d090e014c211879b088e083c0a280bf0f561f04035830b0d0a350470c958f1bdd0c2e70e8d252b1e350a05fc013000a147c2938cd1090e07cc32084b5041e0514a4d806d0b4e16b416293ed055a02fc3428d811b25083e65e86851975005610781f300da004c002851f08be2d9c27985f117aa313c2fa805327d21f0c00a85971b0e0c2c7034015802600140f98b6709e62f542fa93e90f8600542dc87b30a3e083c22f85f1189e014c0bb805702ce00f40248e0108864e548bb8cd904be60a2279c01316ce083c0f98167007a01b4002851f0f761f0c2798e011b1634740278e1729b2313c221917704e209bc70a8de91b4913ce0098b670f761f0c107806d000a147c2cb8d871a32381c02794d9189e0c2e27981f302ce00f40098de91c0a0c2c0ff47bb841e07cc3dd81b30b2e01ac68c47bb841e07cc0b3803d00da004c002851f1c02362c68e804f00d607bca6c8c4f08861eec8bb87cf2a291eee2d385ad04be09a411c8d588b73004c00281f30f7e4fa4107851f0a4e3344243853100d616e45b385f517aa34642cb8d1c8beb083c00980050a3e34dc2cb8d3a8b73001464f8c9d2b1e32e2107c1f302ce00f40368013000a147c2938cd1090e083c5b39363293616e49dc85f50fc21f8c2988ca5183e32c22fac013000a149c28f820f16ce526c036936303e6334424385f50f7e14c40358ca50f7632741f58353195917d60f98167002600141078b6700da4d8c9dc85b90bda00f422f80490b4e16a43e2817d0916536c106879b088e37f439387a50bf217d463e47c583e6059c00980050a4e147c1078b67293601b49b18207037216e401e8cd1090e16a43dd81451a5644ec98a94c10f8a09cc1f6879b088e36123e2c1f300da35e46cf8d0d04e2111c9f347bb80da16f665283ed194d16e6107806d0b7216f434291968b7b16e403694988b73004c002820f08be05f46038e1f0e4e1572298d1cb0f7e16e2107c63900da083c348430b80da001400986390c8616a42d6825f29b6375c185825c841f01b4009800508be18e42d385a90d261c8c30e808b041d13ce1f68da0884301b408381051b0d083e009800508be15720f9c00529b2004c002852719f207cc0368ceb0c720fb46768d051bd21a420f9c013000a149c0f98d030026001429386851a0907ce00980050a4e2d9c64d803b0a3e526c029806d19d60414668848708be012431c86430b5209c4223842119da05f4245820f19d2043c2e88309197e0b1416f87ab0f4e2f2c3cf91d103e65e4a210c06d002600142938ceb04e22d9c64d803b0a3e526c0828cd1090e05b49e987ab058a109c6808cbf2a863392107c06d002600142938ceb16ce326c28f949b08be012432185a902fa431467485d1041e32fc02a905f270e0a0467382b11559083e00980050a4e117c0be8049218a33a42e88c9b0a3e526c0368ceb19a2) (ReplayFast.packedGroup 6 0x17c428493d111e623b48c2893091db238446f91f3108623b2498c8ef024123ce36785f1024217bc477c3c115dd228e0c181210be21b3c0f786eb0ece238446f88dd23e6210c892908524a2142435588ed0bda17bc9e888a291db1b4c022804926061c1c2a38539116f1b944e448a3a8662bba438c8710ada11c446e91252cf21592438c121230a21c229ec2a3264e0cd412d87012bc214f2438c56d024211c42f886cf0da61bac993833502fe159443c88432c0e1eee10089388307048436786eb003a006c9088183225e238c8c2876713120eec3dd897b05464c9cbfc819c8f770f040904183a42223ec2b6847124a21594284817f030606244a987bb12f5212e908897e83df17c409092bd117e1b3c369856d2562488442581ef12bd212e2f88509024244548c286cf0da64884375807f008a0124041855d14365b9c29c47bb80fe011402480832c1e1adc40c46cf927e08043d245f18be21c7c51d45f18e3e080449943f58242212c02390910d9e17b443883f514c217bc9e88a6c87eb048443880472122010c02483f51476192cb5d87ba87eb048436788710da21bac023909111460fd490888ed0be222dc50248ed8c9604844ff88b78cbe51921fac1210bda0fd432585ef23c24f4450343f5824228141fa91e09147010c02496ba90e3010c0248749ad76212c53980472122297432587a50e922822367c1211096011c848804300924844b5d86cf0f4a29745398a090c961d268f08a308d9f010c02496bb1096011c84886cf0be21d243ddca010cbe10223a4c0472122212c02180492d761b3c2f886d10dd6011443887070a8e14d43dd856b14561d2450248718da2010c02496bb117e22f43c9905d0ea215bc3e8d72313fd1eee02390910be21b4402280490a6a15ac3a891eb11964174b91897f044e26d2367ca61131a282cb9188e123e64c0c4e4412182421b3c3dd89fb109629ec423856b0fa1211e03f80450092020c423484b80fe011402480830b06211e2ae85348f77048438f8a65146e294c2b6847127ae1b3c53a807f0086020404187bb10f22194512855d0a964dec2119059129a18745fc80b71ce11eee090856502fe4c9c3dd89e48fa3272c09086cf0e3e29949eb92df11a647cc98185ed27a22fe238fc04700921b9c2e546cf824228dc0248a2514a61b3c4fd9253225e235443d91f310f215b44e586fb0a161cec370802927ae47d440792df14ca29bc53d86db2606595439f87870bda0ca43ac93df0e551b3e09089cb009228940218021008e020c8488a6527ae5aec4078227141a10d42c48f8314dd0f8e2cf91d482431f4409088a307c65adc42543e380fe011402480830d5e211a090c8a300fe0114023804901060f8c38f855d0a6a15ac0908a1f141228c4bbc912f11aa4abc52e90910b0904861f1871f0da20114024807f1146020c2ae85350ad6011c0908a13144e21c491a909113d904861f1871f0d9e0114024807f1146020c2ae85350ad61b443e880470b960482367c3e30e3e228c3e8807f008a012404186cf0dce157429a856b10e2048450f8a0914ba28c4325944090e3284c5138a011476142cbdf4121824228ac5028a1728820fd690885f082431cdc2cf92af11a2232c432884322b221c44fe89ff0a961bbc285917f26f622a42a188b50bf217bc1fa816102425f82438c64b00fe020c2ae808124220e14438898328822602438c04710e226e4508822706f2152c7bb48718c96518c43886ab06f25c821f1c7d110961b94451807f008a012404183e30aba14e435e88908e3f228c3e8807f008a01240418971149a282c53983e30aba288c29a856b14665de443c886526f610a4536871f2331228e43083e3055521c64dd89b5136e21be285943690c31f44425c9650fa2080447941ef808a012403f80830aba14d43a280470b0a42440f78043009224fc491893312361b4432594412d762452423c6bd1033157429c47f78ca249aa3f8c6af0d7a14ea3f1c78511751f460fb81ed12551f1673f85628f7706244a647359c5e069c769471f87be592c9e8905904b61c7c34397e28e3f0084af645f593ba10dc4f145f18c96194c4c345b98da25172279c09501ee1cd4bc944dd8b3e228c400922288ab1e1cbc644378dc65aaa215c05900ae1b2c35e83728603016402a86470c7a0c3a17dc10f099a141a10bc4552ea1038e0268e8900a23c9479c8d211a3e10ac044821705f60c0407184f30c91085e10b804d1d1210ac087810d010e02240288f251e72348468f95592fd609742f08436842f0134744842b021a043c04380511e4a3ce431f821704ba10de2ef8690885701447928f391a42013474485b9086e17c42ef84dd099a1a4421597d28be33ce40288f250b7234840268e89086e347caac821709ba133412e827904fa1a4221bc0ef005e00b405580ad21c259ec21b45b9809a3a240288f251e72348468f82fb05e20c04aac86492a9a1a449e892328b3b065c19e960e89e755349e89230885701447928f391a42347c21582bf1e6910ae17895592a6217849204421a81a4eacaa741cb839654b2185c73f236d087e28c85290d99083e16092a882a7054c00241f38aee31ba0c6c0052786054e2028b5081b3132c0c6406d800a1014a63405daa2e0012009c06901ea001407f80f900260174a7a8c990d12366c65d8ca300da))) (q (q (ReplayFast.packedGroup 6 0x2602300c3f70bea18044bc898b06561bac9c946018aa20fdc19885f50c020b6402180472c9a10dc024867d137e271437596f311c21d9434584b313665d1c23889b88ecb0cc41fb85510bea51cc300467d87ee16de1e586610b6d18064c68a7305b20c44a89829d139218044f145f586621544236898d05b201cca8986870d1617d414e89e28beb11b42a889c907ee0a5c1e586610aa20cacaae9393104e1ba437890f71d3629b2236c6dd11450cc62a88331149a15444a34331916e0cc4236846f8eaa211a236c3ad07ee11b4188846f0bab27844d886eb06f20f1443e933888df0fdc33083cb08de16de40f88b088df241410089ba88db020403f838507ee1984021804705a6480c14585ed08da11bc48289c50dd620ac4dc446f87ee010c19593930d2e1bac49f846f08e701141f68ee506823bba237d35303623972236c3f70aa227842fa89b10dd61b4c1bc97990e110cc645b83ad0662242c10089d68663020c39f88b708aa1e1c26284370086011c23682d32ffa17b42c187b306621bcc3788a1a86630fdc1e58661052e4e5c3b2888f00724ce49c988e10d3a0cac44c89b311ce26fc4e1847308de16dc2ea8241066111b61fb82970796020c39f84550f0e131408e84370cc2010c02482bf08da19a4b5d86490f6611ac9cb446d86220fdc14b83cb0f0e115421b873f0cc2160c3d9939708d6192433e88f327260cac4d9846d136923ce1fb83cb0cc20a5c9cd86e92966462a3d9c01f0102026412e83f711e60cac9c986f10f6619344fa48f3936619344df44c58cca182445382ef2d0251ac15f90e1098a12849cf48b791f608044c248a38f0e1d6a1fbc09900fe01f4040808307ee08044cf48218796208240cc29d22311d2633094648aa3228c40c86610e92154432897c3067d228e36b86d9109520663a485510ca202644c986d910322674971899e90330264379899a8e93154438f87490dae02641e2899b244226722a8c5510e3e27cc04c88a3132d154602180492d76154438f87490c960f1404c88b68e9302648d645518e92187c325884b0db201fc03e808101061c7c8dd876911ba1e4c2a8874c8e93010c02496bb0e9226d44dd91e113711d2636c8749253220623a4c04300925aec37586f30de21d240108083086a286c476c6652d01208614b8820916f44b447f48a38cc20f14be1874a8e93010c024874913ed21c6330840890971c7c4df48198132010c02493392226265c32f96bb13311f4602380492eb91ece02491f505de2962367d0a920ba0f349bb45f190fa1da20f7c2a307a250020c1c0491f8a1d547d741219e8a494204cc1ef0306026409092111319048615683b88133060c0908099139241f44f192112c2e263204cc099024246144078a6c830717c436781828be31b3c3a58121119641748c285f124222622367c0490242010c2f886cf230a286c4e186f3248e1b643b18a072d7627d491087b28d9f012404c88dd0f26423c3a591f5137d17c6407809883df17c42cf809902425cf40f789ed13d226cc4f586db0d9e461440789f48d9f142c09086f313661ce446f88dd116a449419589cf264e243c0bf857110e907be0f789b70132010c02392110f0e260411387d1123507be04c81210d9e289c0f78659101e290a0f7c471024207bc94746cf8d9e26e404c8043008e48443c38983044e248c3e8c0b71c951ece04c81210cb2203c51746cf82421bcc28584710ada4a3c950862f0cb2200404c9211101e270c4c49081127117c621b8099024201fc03e808101065cf450b8a2d13e611c451d856d251e19644078a588aa315f4499449b809247d45304183813201248fa8182880f013c69943f58df2182439541ef8aea24aa0c1d211130d0266022804907ea17c404c81830bda48444be81ef13f2101c29a856b23d6089c4d9440780fe020c2ae41ef87ea026404185f1030617b44f686cf0da6048403f804500921b9442389eb0ad620643758509254227a445e917e83070fd404c89ed0be21b3c369812127a227d42f7918511be210c8bf89e881331b3c2f88099030617b42f793d1145d060e0c1809902421b3c2f881ef0fa2060c04c81210d9e1bac2f881ef230a1d9c1dd8121145e14f41e089d283df1b4c46f884322fe28420c1ca27013301fc04185f10d9e02642ae86d30242011402485350ad6060cbf38a128307048402280490a6a15ac23886eb149a1b9429c85090d96284c94792a10ac2196445e912f1486238cb31409988e217c432686cf0b3e048439c82db007215b40c181ef0a96153c2a889fd0cbe13bcb9188e111ba214442a88a1224a429424d84bf098202649288565034e03fc20380532776143c3da87b30f1e1e7c8e5828f21d107be00d83f50042060c24281210be21b3c0f7856d008600744518a0b1096211c48a8871034602dc4e881891c7a1d547214871808e0124040808310e258743648c7f06fa1d5493648a3a0f24254b9148718ada04841dd83d7232a41e40fb895c8307060c1dd83d11145060e0c181ef0ada17c436786d302421bac2d7804500920204041887111da17b430e88b70e0e1c242a3837511e6597429c48f382421bac3659606916f048436786eb0be201fc02280490106231445e91f325424c0c28488b7103123b64518183024207bc4769251225e238c8c293d1126123b609086cf0dd6) (ReplayFast.packedGroup 6 0x1c6e0ef815a8e2305bc0d48595040d1c368b684df1f65164eb2586ff03ba0dca25fc65f0a1611d4b6f85410b2612fa078c60d112902ae91780f101da02ac33586488cfb006cada4155807605520a6c1bb029910c607c84308cdb0fcc220840e8c6f1124020810702da1e6a300c03b01ee1e42266c4cd01d917e60f68379028517d63bd858c8bcb136c9ce45d588524dea2e7c36925ee0db22e5c0e90cee0f5c9434551a7de4f6425c82d30b821a42248c7110e360c0a213c0ff084d10e6285857728c510de1ef97ca868f0d1c647857b16990d1e2bc857f16710cc6148832b044e1b6c32788d311a2232c8f98807102e42a483d82b72f9a0aec90b83470722113413781ab02d2173a197c01b0d8a46748b042e39e0e06c47334033805e00cc0d1422587da3fa204ec10f278d0266225840a810700fc99940819052464489788d70ace01fe312874e80fb456485490ae80e7006c048876b050e1cb2024c01b022a42b43b5872c808f1844a9b404587fa575a021c01b00ae47a201cc1ab2a9d0086020849508924a3200fc8d30e9d007636c972880370cc400d809d1396007c198801b13921b4400e803911a2210c010403980360cc44e4874b109500864dd917f136d007604e801b13960cc400e801f80e6271200ec331003627242f6801f137e02744e58099132601fc04087030bde0e144e186fd0aa2255c3a588cb215200744d893051371007603f801d0041006e04e801b147d00861ea833502b60db200fc0470092171a00dc047009200842e38437010201fc1c284910036008401c801f013209744d48a5d0c96010c4f083bd2bc5010e37f83d523f100e604c89a90cce020c2d487d10dfa179452e874b11a6232c40390a92bee55744c589e1219a434c8a34021886e0264040807f070a124400d89a90086011c2f6871f14ba20143a5898b119642a4aae89e1053a519c34382d280371b641bc80210c961d2c46988d123e6205c421801b0bda1c2498196010b6a1c3435286ef044a112c1a280450d0e1a140b5803905c606c403e42e3808600e47268e57020a166447587a080fb03fcc088007001202e499593ea808b010c01c8e5d036223a4c08401b86f200843a588d1108649ec40b88d323e61b6404c807d008a010c01c801b008e012417180eb065e3de472d8feb1dee3acc981870d044a06c4026844b30210cbe1bc8045008600e402485fb0bf20cbc83d8ef51caa3abc0b381b101fe013404a91de865f17e42fd8379008a010c02385b30f463b6c7228e991c460cbc0b381b126810b8e2a887bb1485008602380490b96171c2e58379013201fc00f80210102020c51d82e30aa2097452c84390aba285c2a58f911fe1172e03f807d0102020c2e5871f2375172e36c85ed013201fc00e801f008e012404080830aba17d43e885cb04ba175435786b702b60dba2fac0450092285c29a917f0ad64d722eac099003e011c02480810106097430e85cb0d5e1adcb5745518dfa199c01080830bca270421a4491866247da237c32b2e8a557221bc331013a10dc0398a7a886f1b64198843700e601248fa809d00fe01f40218081010646a44fd8a250c965aec5298a0d288228da21bc331086e01ce3c28072886f0274512809d0db2294c2bc874d119645649298a3687ef0bbc30486fb0f0a523c155433187ee51cc3c1833087ef11bc24883310dfe154400e801b23ce068c333877907760f841fb843688df124423743f787ee175221bc9d703ee25621fbc07f0106157421b83f7149228ec4dd8a2712ca284c369832b0dde23221fbc3f7138a25bc50f8a3113ee0cac0c5850b0ada1f121fbc5f507ee256c4f4818b0a963d8a1fbc29708e215b4300975907ee20a434d91388c031aac19590df0316255a1fbd75923360fda2fac1f712c10fde92886a708e20fdc2b6918912bd175621b80991346267c4d48993132a266c4ce89970b3e1b4c19583f68aa31244237808100fe12441c283310132007c37f9309066a0f54336945089bb0cd41b9449b87b60aaa248c3310f025b1c43044738db64bba1fbc6ef0ffd0cc604e8a3e85b31cec31b42b38c9e13720c1c32b272502762a8833113920cc421b89bf07ee0f1433082d905661bacb7988e121ee463c2cf864f20de0274146831305ce201c3818331055a0264903807f00fa0114040808305720adc07c81831dd206c42d84183808a011c0248081010611cc0c18fc72faa123c7ec80bb27021eba0c1c46b008601243aa84b7121e1244247818288e706c40da8eed1ddd0ace19889c50aa20fdc19883c505b2198418984732de6238487b89c9231e0ab404c9207008a010c02380490f0e3dd47778fc71ca6364482982b301ee02540b481b120de123c05d87ab0f82050a239c3310aa22724378833105b20ab404c84730f0e513c4e14473938a0cc616c82ad0132481c1fb8313078a0a3433085510e72011cb7d83310de211cc39f843709362974535864f0f32089c2d4866509ba27847b78f7108d60e54324449b886e0ab404c9207008e1e1ca278f75044e2962239ca7314da126c17795f7047e200440591fa86630fdc16c96fb055a0264903855120a65bcc47088072bee0cc424d8a72866310dc52e878708e624ca16cc3f7066217d4300867d05b2544c188829d0ba919f61fb85f512f2262c37596f311be210c83389850a96)) (q (ReplayFast.packedGroup 6 0x8d252cc44f1bd5294e320863909c900060278ea501ae00043c84a4d80b6116c6dc4a4982261174adf4a4782de473a521c12d2c1128fe39b92cc8b270cac36c8592937f4a8446589be94773d145e64a398dd64ad251bc16102de150a51ace8d03823c62519c1890722466c43a4a3183121f12517c1a9145b06947884a2b83c6079c0748588944f0434048418183022a3cb928b5c830306047658aea830306040c58b24944b38d472c83411c91288e02b805906d1287e02c827d0121286e291943a942f1984afa438d831258341c64a13a7c64122508ce6303623c0a506c5b313f1282e28587c4941310a45c94a07ab22564c0d14a059e42070474a42d98522195416c4a038caa268a17ec2fd245e19223a3c6250d361d1c2b04a018dd65eaa4ffd10b1df527f62f697aa93f70cac1c549f9973e080455549f78f06479a3d0c2710f4127d6366853313e7101400249eda87221ea1d2c33d032e0e924f5c8cb0e9d27a633882a307a2096c993853d2c3e02a418749e78522311a4f2c651285e494a4f1c44b081d27864af82552bc127761dd913e93af0cac1f142a584b60a9229bd7410a6d274e265858893a30f0488990872651273e380913a939b0ea49fd86c9067a26124e1d55f02b523662d386df0d991a9637586f30de2319c46c8981143a270c63486dd28b61a944e4c97b22311a9637886f3163a314c4e686a50d4605fc62d89c5a53a26e24e1c6f30de223641e98335138a0a7458e83ab18a605fc4e149c58de21bcc352869717324a9c465905d138a4c9c97d8bc0938b1bc437989c491b31bc446c46a58de21a9446cca9304022dd2352c6f30de20f1435286e9a64e2f02352c6f10de61bac63389c9163a1ba419a86dd1302516c62989cd22aa1a9434b86a3078a2f0446c8be8939b15c462d48d982fe0eec8eb856310f2205c4ad960304aa087446c92b893931bcc3788c69078a2f0499389c582fe314c58e89c38d2e1a8c2bb8930937f1d3c3a6861f0d2e45c2337c9b90ece1da48979312802b04e429b400f84c64f6c3da80d5001a003c00a443381ee59cc47542a58cde4da421980e907ba0c3c15282a1130600dc0ac966c93770f2c99c485788e215d42b044bf937221a442b8429097d26e64dc88e311aa15bc98642fb88ae0bea4dcc9c3137e26ec47189b8938726ec47191410ecd26e63b387690de626e24dfc9bb11c64c844e189bf18d5270e471932111aa15bc4e149bb91c61d9c379882908aa4c844e2438d83120e32414c9bb10521d544e488e3227e1d9c3b486e90de6195c1008b1d13671b7430488a728d617ac8c5872b08c605f40244829939211b44dd438d91c620a41c686ab1365272e355838c9393238c99089bf138b080458f49c38ece1bcc4e149bb91c64c6c4719321137615ac46a89c38ece1da434b861f0ea231aa4ddc56b11c623544dd89bf0ece1da434b861f0ea226e24dfc8e3263526ee471931b11c61da42b588e311aa187c4dd930b0ecd26ee471913f18d126e63308609178926de5578add2bbe2bc24dac3ad0cd213ecbbe8f6b050e26a419349b38f8a0e3c3528c8493630ef462e49af831215dc90444c58e7e1e1c23684c508a926b6abb80c88c1b094c30696e4898b1314a2747b991f61ee412249a988f62a04086913b09c9269e32a880710a202dc85549a38e765dc223ec055021636e2201c47d0805267e0a38031046926764ad8402933700ec01f8041007a3b8c71684af1dc12666238928e932f196488b49958aee1d3a4c9c3c12226237484287930e9a1a7484948979c7e225c9234991801a000c07e92cb01ad263e080826323ba2eea245cbb3103a31d200dc01b0915122600d8488931b006c82f43b180360ec218ac01b0629105e00d84169317006cba54989803653da2e1c01b0b85261e00d977e930b006c972498380364e824c0c01b2d391dae00d876a92ff006c856497d8036291a4bdc01b255525e600d938a92e7006c8584971803648f24b7c01b2471100600d840092cb006c84d4961803644d24afc01b2285257600d912292b7006c8a549598036446a4abc01b2189254e00d90ca929b006c8604037803600da048c01b0121251e0b2929e921f1984487493f872e0eca49cc01b0d8a0cf419d829d25c924ce41988972edd24c69218562925754ac3ad49238036118c8c9491b82c6052a11bc053046d14c607f8530803b0cac00e417180a605c248ac6f31915243e37995c692171b6c90a48e78cd2239a218c1a5086124163a1977a81bb119406e48ff8db2485a40ec57110391fa62ba93228ceb1b8c3f443378cea0cda266c10f099902fe22080be8a7b0f4429e48fb81f24eea479c5ab2d7d23ae07b979281c7013c07148e98de64a4a473c47b2d35232636c95d0916f1cecb3f47e98fd24c72451c3ed1f7d225623293be911f0104ac04021837a0652003c495282a1eac05d800700220082430c2cb27b908de083823690971254213484787d23f8a415c793210a0caca0d86270715202e1d689c68fff006c20f85132296448c06084b68b271bccb954337866e0f8415082550b260c3a1e4c18107911f46872821e8f771b743af47b383164bfc8c447af82de05b438547a388c2107c30e47659f920fb47f7471faefa3dac14384fb0cd211ecb6084b102221014002913d2c3a0c9a210c20b0841137e26f84d90c91) (ReplayFast.packedGroup 6 0x18e42734cb59bb2068a657ccaf196938f63a192ea9c731d0c1cd83150d992fce2cb8bf29c6f028c38b83ad034538ce0da8e769c5f0d047c24e2d9b7a42da362c6c50d92339a715c6e72831125e24b90471ce6125481f400781fe001a658ccb11f4e0fac7f34e27a73a53ecacd956308f65c9a712d67d05a618fc2704e238b5616a432086392f71387ea408d611a7e501a24bc4971cda124c7374497892e126481e4e1393065a92707c107020a3f32705c167027d358670581a9036a390218dc1e906ca079218cc31b063202421aec1e906ba0792517ca2f1ac23c02517cd61034a3d62516ca2d145e06cc76b4a2d945a3d9269fce13035234fa706cd3319ce19142584e0b9ce6069c7b24e0987d23ab24e4c9c9212d086602c8219155508ce11995369beb30342b98c189bdf3da40dd8f3c9bdb5fec73a81a71ecd37ae0d98f069bd35fdcb654d8f880e05a47974b999732363c76c4de79bca1b941d94de58eb20eca66fc2172b12139266eccdd0462337a6f1cf2d03863f0a6f0cf2d1bbf03447774ddb8362394a6ecc11d060536966d28f1303523b626ebc1a51eb936f616386489b1b36347ec4db987d23eaa6dac52709712ea65d493609a4f385c0d48d42917322e469381a9036a38aa6d2c1a503663d9a6d1c5110bb9367e25a851f096506ae0d58e6699cb1aec9fe8ce49b1f06c47214d8d9f1e17447e54d8b8dba1d6a3aec6dd0eb934d669a857f1a6a15d45b842f585ea45b2039c11100e536260a381291a11361e2948ce69b0b01ec03b855c8917122c6934d75951e2a342b68a869ae75e3440e8e16998f0b34b184b5f96be3a5c0e08f2296cb5f547ec4b5f837a06ec7454a35946a06f40dd8e8292b3331c4ac8b650ade2d7a6b8c10d00e535be1f68ef89917322c7a3439387263bba6b4c3a70769358e77781a51e8d2076245881c9aaf355c53f8653152d35860d981a91da5356e17883689aaf2a545478a8d151616e454b4d55828e561401590b71a5927962b789e49a9f2a3c6a3c56f1519350623d915e9a73074498a40c98146032268ecd1d1cc2069c7ac4d3596ca15dc5af4ce399c639ea699c641096134b632084b695572574555899c977741941d28bba91030e5c1da481d97662204592448b903a122c2bf8577184d04de36486c7026d34ae1f48fde9a5306047ac4cbb87d63f9265accb519763db41368fa89a4f22e476a81a71c6534960098005111e37641f48d9e9a4739940d88f049a43023c9f048a5914a326c0d28c9e9a3b06d40d48e3c9a373ba41f68ef09a330a1c5134c6583fa319268bc17d292e157268ad4d914a531960f6820118c9344ea2d83b29a1342f4b4683b29a0f07b4100896885af190c16b4cffa28e0eca67ec2c10c9133ee32182d499f312c40634cf59dfa06947ab4cdf92b6337a679d643036606d47174ceb88b210ea674c2c30c91339e0bd926499cb58f43f84ca5814655e22f3c7410bce5acc65290e099c706c40d98e2698cb0fac6324cb187da0fa47e04c659f4a3194ace8cb099bf1b9cbf8803699bb1b9c2e24cd792be139266ac3d5266926764ce803699a31c8cae94cc3822225ba660ccd11fb905a60b48dca9963330c660439382ce0e4a10ad09f042a32c2668c3e91ff532d665d8cb4999711642ae4cc796c2331c5b74cc9a9f6161ca6e4cc78ae62de24acc56d0af22dc209bc13712b1331692d90ee98a704146294cc387da0fac7794c5d82ce3172660ceeb07d23b9a65fc11b21d932ee138826904de32bc7bc401180821e7c3d584992b1a00449464cb5995e32b2658c5ad0d9932bea458bd2995b09ac1398f72994b0ff421a4c9d807e16cc226949c9933124c616427980b209e40484c93ab5e4dc471c4c919d5607047964c8b83763cb2642c03d29e1289e02a8a26975b3d1c729884b1f8d2e7e5cf8bad038a070c7404c798ef21632634c0ff020e03e47124c659e4e0fa47954c5d82da05847664c5381f2041c75345eb88ba17aa627c5971f9d1c667558eef08623d1a2f5c1130e31091633885ea841308241224c47837a56ba506c2b11419053e08c814e983f4a5421a8c1d87fe14ea4a3c04f128d1c66ac8871883ff014c0ff4c07812652ba31bc7bf0c6d20fe2b7857d165d002e0b393e907261f0c005883f08152fee9a1806a97f3116486b4beb80824a3231dc7410c761cfc3c487230d212fa63b9878897c719042594bd7a80602fa081c1030f221e7c8e887ab2b5e13bc05d4bd397a62f5c13882631f252f5e5e98f8704ce3ea25e9c26504e609bc7c64bc59f2a098c7d54bc1aaee42da5ddd2d5006d2ebe973979c8e6b489c39a4bad9e3e07047494b9f837e06f40dd8e86801f0b7c0074b99834e069471b4b7f837a06ec7444b7d96fa2d5c1008a8296fb07dc0f68ad696d32d3c1008a7e81735ec405c41c7838e03425b3ceab097a3f2a5a8c26b04de3dd2003c449000d2cd62b692e89587044cb1b4aab882600da34dc653051a1cdc23a86631556228443d88d323021a6c96e4aab8d4e1a64a314a7ba21e4b7253cc843253529d628592752ef129ce37e889094df0a443298b35071529b60c5915921524b0483147b38ada11c43d94a6b876224122e1c7850b8526ce37c89b294cb2574866432f8d920cba530c80721ee268c174c2b9274a0ba252fc653268d2976093933e931b01544c64a5b8426)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44942b4863508e230b49118bdc8c0318044b04ee786565a2a4ebc73d13ad274e4e98ee68243142c0904f2ba062165481a4017a0b6005a3fec7fd2f4d3c06118804693cf194c4f34eeb86a25e8a773d01b0b32405272bc6b50d7a1caa723c98b0e55274e2ca8597202526b614d803692c3411c2cc904a927313ec86396c10c7e0b0434946018b2a165c822401793a6005c4b08601127240842c484bb0b1a06e48a6960b03ae07647308eb71ffe395c69590c31e0124e6810858d12721622300c961002e274c3a1901b02de166480a902520421a2c342867f0b1a162426889391f6e408c4d681b909763adc13884531cc256bc8e88600935b044c4d649398e860a7449c89cd03b24ada4b0c01713a6391c3c489612041391e38f8589209d315e893946c92c31d0c2c48669218e5b0489e82a911ce51dc46786092dd5005e4e9881d18ae005c63d8e4712c215dc6288b9d0de659d45e3866b065e49b41eb81ed16dd258663d881d16322aa4379865312c21e243d2871f1dd5258640e896128562c2c598865f0dae5192723c743053a431c2c4901d204e121c3c487031c8e405c345867f1dce0dc49644017903a317c63a8c8f0de63cac145829d05460a9c1548505174a2f3c20f841306265bcc640803711c2167c3278017116e51dcb608c489e57440c7c04f2788ea21dcbdd4ef588ea21dcb994c579e4e274c799858912c319a43a1881d0dc25e14863913d08261064154897b11ce2584ac189f4982311ac2b44bcda4a644bc4dc49d3979a274c7958bcd18ae30442b88ef498af2f347938f2b1e72315c2b88b209e733ce41008b2c9e732074a1585710a162d3459f8adf07821bcc36d970a9e67165480e4f2b979a3cac4e9d0252036166480a90210d1616342c489d309a23edc25d900d1d6e0fac7ff81d903be3d64a8e8f329e5715bc2be8ae90afa15bc597856f1e4e0dfc1e0857d0ade459c40e88dd28561e4c3a58b269e4f1e242ca901e98f73cec63b4bcd979a31ec6048c1b18322f6c6068df58de6142c9224c7b9e5631ec6fa8c5f18ea323c1e081a1166d37d67938df518c22fdc285832b0db21d3446888cb2caa42a4644955d101e2f426facf270782420c0c48fff2042420c2c681df03c23cccb668eb6979b3cac5e68c09183630645ed8df50de61b64a158c130c96519432c866115de203c5da4bcd9e72317c63a8bcd191d3ce679385771e723cee2bb8b389e732c642c9c59315ad3cd6b9d88ca9e4f3c9c5f64bcd9e8a2f3459b4f2b8f4a3cac62f8c1917ea31d464786ef0a161b5419583c10c513cae3c49025204e16347958f5d03523cbe58c8ad715d6164c59c4f2b8372074c0ec81d71e6e401475d884707d603e47de959d22fa05e47834f2798a2164c63b4f2595222a542f78a929e47043cbb34d538c7a1a4a64ec005193a223c6a94f218d1e3c5c50f4eaf8cd213ec7578f6a9e3f1614762956322c53c6e882871714593c6678a81b11ced3b162c2851f2d75003e7628fcd1f3e003c79d4f139c6a148c6b0446f97ee306c5e883790daa11ba788c0c115553c16567856d15a93bf6580856d16553be61b886929def4e7405584b89deb2bcc2b78ae89de730d42ba8c769de330d405b8ba698cb31947184e359de23b5c0d38e349de306c40d28e409ddb19fcb1741f38e9607ca775cb391616197c59b8aa92e122ce2282c64705525f5c25b8505216d12d625a8ee78cfe1922772c0050932124c65948c78c72231c3464a61916e2982771c6eb07820cacba190669dc3577c843932089bb0cd426e836c8157043c0554edb96ae2de45b98fbb16e937d66fa8bfe9db3199c3494e8f82fa45f226ec17d26ca525c4ab84dc997759f4169829f1339228e4518cbb1f49390e14c88af0cd6390a5c5cf1b03823a3a537c76711ba42143c98b8b1db220ac5378b869db32fd4aef8ba497172e2c60c4ed588ce118c3484ed388c64e0a766c46708c61a52765c005089a11046fd4eb38c721a3c39491969d5f3ed42724ead80aa016c2714ea79d320ee219dc33b067a0e644c24ea39fe60fa481b4e9f863e0c84048407f8ade01fa74dc3b51d330c8c19280909d2f15f496847478e9e1d1c3a64e9383d60e5c0f24e8d8cd6037c9794e8b89421a4a03fd7e5078219bc7a288dd0ac21e4c03f4e899ed61c8cb754e87877a5d62653c05703c9328e89391290e9922169508884994323743374c9b8c9627e2198c8d306623a7a210cca7193e326c6508421194535c602a8d709b3f11ec6cf46458c8a596a741c523209d3a061bc8b5685d70bac17b86489cff3e7416e82e11d45376e1f98441085d2dfe6ed8eee940b2dfc5024bd384da09cc5e990ef1ed9053608f814c9cf704b499f414f80d61ef43e4814e9ceb260c1b64e7182fa05dc66a49398d9224e220bc2a1082d395e0b38e568d8b1adc3624e6f8e765a9a0a6c1610299180602686008a6306c42984e6d87a258820a7c15f029d335637f8cd4995b09bc6564e658e52575272ec2612af9185e33497608467185c1194e5b82ca5dd2024c4630091055607f81549caf03fcb2f4e55a4323f5a726c1a9034e32da725ce3d033d38b6abb8e2c9c930efcbca4e45820a223a5dbc1eb2c4604b401b457b8af62ee42ba8bc68af715ec2b88bb69c87287c1834e2f9e2a38bc7fa4db9844a36e47e14cb58e7e0eb465a4dd98c82) (q (ReplayFast.packedGroup 6 0x30cc74f80b7179e0f1473449958de626545148e9f1c89265637991712e76187c46589949c8b2f1cb3a8b9c9c6b3a2471a4e3d8b0a3b149ee8e88937b009c2c485590ab607640bf8e3d137a3a643798a14937b38f474c8a4f145245ec4de91db25b138f674485851c6b207445187272fdd33466068c1918122ed42bb9716994f5bfc62f8a6198ea44045e743198cee0c649794a038b065922318c74b18dd1316628857718bd122e73381b52049009e8b5802709162c64592863116721bcc497855b0ab229846538e9f0f0e2aa456084c523ce5bcc146866116662bec47085a11405298659c86f3125e0c440dc8b37194e3a7c5548ac10ca65bcc14686610fe30f1447094650d322982318c17f09162c64592850b16721bcc4978027062206e42ad85591d323a7c5548ac12de60a3433083c511c2237489285690c4a18c4530448b8916009c3c3846d08aa479c66385230fe238d2653c3231d32289c65347f18916115429185150f0e479c23685590ab6009c3f8846d198e1bec6688d139a0206c465c4cd188da1b7471e83ae91031cfc2c18515019a566c08e888096b35e4408894572761122e66880270ab615645ac848b1a2637b4719c1111c66262c74c977d2c6138ce8bd94e89a27161469f8f1e891719a42ac855b0e1e1a2c7118ead1d323c7c84c96451a3a122c74d87431b0d2d6637085590ab633440138d131e262d6414290f90d1651dc5ac9563005e09fc0f483d32b460ed48078f7b1fc2405c75c84bd2af53346013855b0ab233447198ec5153644123f8c323064a1fc474c4e33a7ba04449d88d3fa2f63a62668c5590ab6009c68993dd07723342689c31d1d32293c50a8a5714521bccb6c917099a33e1c2918a10997f3c647198e82996b07a41a981e4803b0ef400e4caf908e401231dc0a3196a1c5a269d1050eaa2842013c6e1004e18ec39f878708aa479c28a8e551d661ca444086950d1e134c7914c1f995e28b231dc027037218ec8df8c1f1caa3acc38a8f691fae04146c38cbf1e29307e31d91bf004e307c7b58e450d2a1a3c31c866b19a228b46b094dd0636361a668c523095a38d260fc6fb183d18ee2ad85470e4e334431d8b3916322cdc5928cb10de6142c1dd876711be44544328afb0a825bac2118b0b11da10a4599463b8e1e156c66880270dc2307c31d8a2d1a7e32bea408d868c775bac28a85231c6a12b431d86910c7219ac36694dd06b9307e2c2881d145a384469f8d86910307a4ad281e48e27492c117c74b1661009e3708713045e2ce40bf8b37004e22047eb493f8cb22cca440d02707d640e4841839715d5009e3938027196222047d740278e1e156c6688727045e2cdc58c892f167215642c98aeb0e86065c0cc831519620e5c1cf8caf043e009a117c6e1045e1c4e3c3845523ce145428f91f5068e391438947f1940e0e5cb11471388da1e1c34786392cce0eba1a3c45508da1e1c39f931d023a307cbcb83470e26186cb2d823924010d1e34a972f2ffa451416983472ecd08be1179027077208bc3f8893f246e1ca4bfe82d501461b8434a97fd1eca12ac6898a9b0a75344e8819578927f24fc34a97fd27860b5249fc729246d1fc654d822f1a2646fc2ac855b02a63c0c88282c7059e4f140618ef90cd639147b594dd01461b8434a84ab0fe214ec3968511127e255c10d8bb69e073c0c394881d127e228a781c6951eca4412689c5151a2639163948e549a271b8434786391a25307e8df93c3278a1a543498639282108be393822f07723eba117c70f0ab6334437085591fba32bc7228743032e06640138ce71fee0c52013c29d05aa57f43708f032dd650ac0618c1f004e02441178aaa9e0720748104e45953633cc0a980a3194a068c29d8303275218ea657c55b19a21c9c37085230a3e161424396eb1c8a57f46628caf05de33aa722c0332b4632be6578fb91e06402480781671c893f7639383b3072e32c26f5cdeb20493f367ae8dd703523c1c29190249f93558c39a4d5b815204340e78d5b01dd3f166a98cd11ebd3efe40e8fd49f1743e4048464585c20b947c545e1831231422eec63d0d19139e27184591c4600cc2ee97b70bc219142734fb58aee429a7d4c42914e93de65e88cad877a306a4cec95f13392f4e6568bd31ef209a47d44fb398ee062460d49a19452295c4d090a113b53076bdb913b18393ebe7f083ed1f7139d65118e749f4b06f49d24f9f84ca09bc7c74f9d8dc2516c7c9c3351f252f4e1388bd297c700142028be29f2b256c8a84f9392f60eaa7c8c6b30d921b1c4fa440394460db473a86cb08053d8635986bb0e6138a604b809b1c513d7e31e86909e7b188c79e44b7a52a436c25b4ecf82ca05ac7674e959d2a06fc7b04e959ebe071474a463f8c7e1a42095c11b025659c27a4d63f1f793d0e7a48f429f1b2de42bb8b6e8e931b643a44f87a04206d47314f838a16215a7bbc99918653dce5df8bcf2fce2f1a63dcc7b191d3a963778c60868f021c11c4003868e30d2000cea500021e443da800326dd3db60898f6d2b813dc6557854b15493dbe10582e50f713db695483709ecf11d4a3746b98d621ae43984f6582264ec27b1c25b06d13cf652d8308879f0f3c79dd07d0c551f6e3ed94769937194c64d4f398daa3c363758f0d0e113cce3698708802f01b400b49618a165cec88b880111ba) (ReplayFast.packedGroup 6 0x329c3ac83bb02fe4ec4bb384d30a4e125c61a8bff07ba428c0d04ca7804e268453781d90eaa3b342ae817d1ca929be4d0873f004e0c34bcb803314de329c3878153195a19a4b60847b1c5932b637287590e7e162440c84d301460b1c31d8bb719ca19aca6e4ca79342009c3728a6f0eb20c349d88ca70cd23b542ae817b1c6226ec07491a5075d329e18693b11a4216242699373196129be4d080270eaa266252fc9bb1e1527762c4976722de5b6a4ddcebf1ef126860138d2106321e241cb89992f221fc4762871f1bd220749b98ea293333b3493e8db8922b162451648818b123c4a18cc02706321e241d98a9b1bd520662c48f1a8e1f0abc293817b1f8a12c218cc027061a148c38783190e2e0ed417143198e1e009c291817f0f4a16141d98dd31baa0b8c25396d3194e0c623f8c589197d1c3e01387888823162450842bd857a0da21a3c6e50a461d54440873486333ecc63d8c61191e31dc997850b285904a675f8cac81870a5c1de90de804f5e84061812916722c643798347004e151c3c3845523ce15ac2c48b2515f619a42858471136615845998879225e196443288e322ea5bcc889814915820eec515421f8ad6160c592899915f504a60618b3716722c6437980270372156c2ac81291552194c10f8589164a38d45608661051a5bcc18987f0843f009c061855b02522cdc5548559163224bc59c8aeb0b122c947a28a5f234e2b0457d8e9f1d1104a60618b37068e04a440c8aea825315642ad80c3125e3a6459c8b190de6009c2a38589164a087c334850b15f6469c43c912f10ca238c2a089bb08462b0447680e925e6277459940c38252030c1a38319174e1154630858318ee30d4285885710f621fc40391912d322f449938c1b1f66599218cc12901860d1c01384550ab2156c63085830b1231dc61a850b10ae21fc8c8881914ae306c7d9966b06322f42061c129191e31841a380270186104445c852723ea320c36b858918ee5b0448a4411825229bc5d380c3005231841a380270b12104433487430e1e3c24744470f8e1e2682537c129191e009c5fb86d918c2162463b821f122b488461a4411991e31dc63d850b0821030e09483470a46030c48a8735076a1454370802928b524560948c8f0186147c28a856b0dc200a405a91f5122a516c60d491599064abc4698807174e194c14882bb044e2fda208cc7718363ecc94e8ba28187145437081290052516c2b58129191e009c06185850ab2156c6308a570b123ecc63b8d9f0a1613f42b18091225e08cc46a92af1905030e0948c8f0ad615642ad8c610b0a295c0618fb318ee024428582330ac6320c89788d5255d04a6208845502521e1c29195cd068e009c2c185150b1219a4b7e88a52ccd104620881290e86009c48a8a6f0b1219a474496c111ce51dca6c957694df24542088129068e009c3878ded13430334b188f170b111c3e370870f262222e44c0874319cd24562ac855b082204a41a38027122a26842c48ec51c663a224d0c5230a2a1b8498888a528b52456291841102521d0c1a38027122a558c98884ad0b1234543ed8e88922b0ee439a441182520d1c40c4129825211b401385890f0e19a44d98ead075e1e1c4ef84550ab6160c208831d13423a62208d21d13be19a4349868f1e423b4c4c59731134104a609480270b1229bc1a3855b0dc2245469f8e8922f65b0423d977d0222104269fc347004e162453781290dc224541da8d1d2b8258c4ab180cb1aa65d3434a802f0c125eda48ac70f076a28bc2939785103a371c6e28ce682530d1c0948914843f15642ad8d3f1d1104a61a380270b1229bc2ad870f076628bc29381472f0a00ac094881d2a0e371c10f4a6f8b0a156c2ac851f1d1245ec23d8e9915023a7cb678ebf05de3ab45374ebfada25b7275cc66b1d670c743494dd79bae3c1a756c6f30de2316a74dc8b90eaa1cd268dcd1b034a3d0a741cc232d322efa503cc510de6281a734c3ad269139162ba89989c7b2ed45e38a3b177d33466048bff1f0630320d0cbb5178e15ec0d08bbe86330f7418c463191ba43fc3c98630863303a418c491587663f32487d17117d915fe2bf8bdc868f009c0bf8347167224bc58c891515d60c542c48b250a1619a437985470ab6156471a8ac1078a5bcc48788df0ad6219422a8541103a108c89e88e6922b0d1c6688b39163205fc1e08915164933461958ad6994f329c6684c33875a1d7a4cac3c11d7e1da21a3c17f004e156c2ac86e1132a31842c48c770a1630cc3c3845523ce15ac28a851f186a158c8fa887b10fe0d1c4039191174e5a64b328bd11c6a306a619c99518c231dc285817f191e31ec2b1912f11aa30cc44e8ba69867009c4ca8c6118ee142c0bf8c7b0ac644bc46a887f2322323c2c48a570ab2156c0eb81d9234a3a645e892af1d1259ac64185851836184445181970332430c66e4a1780063bc4b058e60932b1b842ac855b004e05fc39c89950f0e11b422a91e70ad6145428f858923ea19a44d98347075e38d46198c5118462e5c5df8c5917ce11c450b4e35a222172c02c8e9e98671bcc5038875225e238cb7991851795281e6138b9d178e26f6b7996f72d310d1e3c395cd243a0d1c1918a06932b009c2c485590ab607640bf89bd1c7a38d49ee96c1103a30cc4ca8c51142a308c5cb8e9f2d222efa619ca4f174a))) (q (ReplayFast.packedGroup 6 0x1e9437f8b190a161b443779291086e1574560817702fa0ef44d8836d06521882071c981139100ce01997a5001d00ce0078027061a348401980e307b6086433389c1074e0a8c15482bd01de3b5486b81e28433003c07183db006630c43a08027061a361414e83ab0d7e1b2419e86c50cce29942c296371171038e00783e10066003c013830d1a42270407183b50432157422f8463076a086433387410dfe0afc18c87352a121f4218cc0cd20ee34cc29194fe857f0c9c76a421982ee05ec7e481e281c7009c007866700663614b7a86ff057e33ac07191a501ca0cdc18e973f03ba256c76a855d02fa05ec1b6833907660864b1240e3804e003c01982bf19d61bfcb7a86670e820c346c28d21063207740bb80e30aba574c18d8ed5059a0b2c1608347199e35346d791af1ace1edc7b74347ac6e1f449fe8a2e81c707740bb815912de1f44071431b8cce33240f181770aba574c231845f1daa496c16682cb1eae3a447aa8f5b1ea63cfc25e85b318850afeb7a9291086e15740bb817b03c63324071c3b30e69029e06690b71eda4ff4b1e80a7096100ce0198027001e0f6cb7a86ff2b1e1372019c00f07c200cc0078741004e0c343d286672be2270437f80e32b1e568c15f86ed0dde316a071c00f004e1e940bf866700661d041868d210a8e57c44e086ff03ae563cad1831b076a0afc07196bd18a2317c2628c09172e11d4b068ba281c7038c63a8c49190e142c23a84290a8249cc2b440e38da2038c61f8b9d18e210a4bf98ff911a20fa4967431ba34a0afc18cd0fd0b9d0afe2d4936904ee02bc4a98e7481c7142c36885770ac621e4897886511aa150496e8a091741003e01387a50a8e036c0078b391632038c18d83190676416cb4182be86770eb456b8aa92df64c9c560431996722bac1e0932111be210c18c431b801e2c6459c80270f4a036c2a3817f164a5cec45e8319a0ce2b5a15fc21f0cc22b02071c00f16322ce4013830d1b0a1e9459b80e30f122c94bf3856b103a164c57589870e3e0f4c8aa85892ed1038e00780270f4a05fc0718b3716322ce406d8b252fce142c2b5881d2d823c9c58540e382fe009c3d2800f166e1b4458c8b3901b60c342a393b1164a5cec45e88cb0e0e17b4389400f804e0c3400780e3057e1cfca39905b28ae148c1a387350b1203340638669023a55da15fc0e3001e009c18c40e3801e009c1868d851a420c6c071873f06ba220415f83ad064e0ec419d960e857f009c007831b01c60d741d788810e7e1e9406d8547063a047415f89bb218e13240d086612226237c421906717b6134e8508bec8993036c6308c1b18ee30d45fb8fb30a165cd436a832b2ca10d7639f8cc7018a0b342c191e7014e1a2c3ed89f30961038e071830d1b0a348466382cd076a261c193431b801e009c186831b0e8613241d6835d110219a476a855d02ee05ec45c88a51d361a4c24b83950c92558446181e486bb0c346c2835c89930c6c013878907a6266218dc00f004e0ecc18d88810cd23b542ae817b1d362e6224bc1e309a2079a18dc3b30e7e0c346c2831b06bb033485b92a90b0600b4015870f02a6261448a431b87661b9439f830d023a0b1c18d8583218e1c3c48a431bab3658dc334858906360d749ef8c1e882312b42c243198f123f32071c7891732148c6f640db8dd63a92007c027061a348400780db01c6440c15ec2a32e59038e06d8199032e009c6c2800f1a42038c18c905b0a3e148c208866922223b542ae817702fa125c8328037057a267218cc7891d9a49f491b40e3804e0c348ae871681b7003c013830d06321b94a39905b28ae148c9d8841101c61a2c34380db03b2075427140db8632009c007905b28e6038c343830d28ae4ec42918d230d16104425d81b913fe26ec16d80e918d2345c660845109ee21648e880db1c11038e0078319004e416c291830d28ae4ec4071849783b22842071c0270632003c82d8523061a515c9d88e4f07d627fa007c027061a361469089a10e7e003c18a8197075a0e7471b8a9b01c60c9c24b80e71031125e6c283151a420c341d68327073a065c39f87550fe2039e4c282550b95038e4d0800f1536009c68b830d032e38dc1cb839d075a361418a80e3103219a476a855d02ee3192071c73f061a160c3aa8ecd0aba05dc4ee86690d26192426488c31d25003e4d086e5001e2d6407181d903aa039c3ac868b0d021a1c27184971b6a134a271c03309c6139c38097b681cf038c0ec89a1001e2d643aa8cbe81c700ccbcb89a1004e003c5ac86e5061a361407187590d16039cb609619024e32b2073c6e50eb21a1c340868b2f2e2d6439f849701ce075c68a80af2e2a55e4093853b0a6e38c466f89bb0b8a0c74ae140e780665e5c39f802701ce388c4dd9715024e38c224bc0330e7e1624ad184d30a4e049c24b81a32e2a3084054863b97ca336a071c9a1001e148c3aa80e3063a0eba073c0e9176e5c345fc80e681c72d6452f400f9342009c372830d14de07640ea8ca70eb2003c33491631daa4ec42ae817b09a5003e4d080270dca329c3ac830d14de076401981d51a721cfc69081b92b46038c69f84870e1e20642698ca5217e0b1c31d8e371a2e38ac29d8ce5022e3174524866b0cf2383ca128bd3001e1d9422184f910ba1f343cf814b007a3b4269fc027061a268453781d90dca) (q (ReplayFast.packedGroup 6 0xa743a183b10b3a0f5c335831d2da65cfc915895d04220b4c77c837127fa1e247af872511450fee1fd8c51177e43fcbe343fb8de6138c465874f25a2187c48741a1800620741fd853318be2f3c63a86f30cc20682299c5330a6e232a1fdc585103a0a743a183b107ae0c74b699613234a5cfc05685892b360fec82782d30f1247d48774537a0ba45642718c5118462efcb7986a310ad14ce98b92d117b911fe20f847e89ef194c2bb8bed0e922f1a273c1492699138e379905d0ec619845e3850b2541137626e88cb113a2f3cb8b8c7489bb1bcc82e973b26fa1d8a18dcba5173a2e5c18d8b8689631bcc3b181a111ba31d43c9889c88ff1b9cb0a446f81fa41cc9b8445fac520dca20ec47b14d50ffe1e9833513023e7437d91d6871f5bec3d24383973a2f1c63796f32dee57da1c0c3ad22990c6e2bb8df4834345c47bb412f86ea4722072c5ed112d000e00180e518123034097945703420ebc6048c0d0a16306c379873f023a5b4ca02846b180a5eec46e9125025106862c184550f4a142c60d86f3176a26ecb7988df11ba239442191250f2e2f6c1bc97ab07de17b409483112dd611d4602412f81ca306c60486f319a244bc47196f3176a276c8c2924715de0a9460241298ac206a42b440e58006003c09787a5025231847d98c770a160394a2b83af18c231dc2858fb30052036c39f8bf706561b541a381a118225b4a0d0cbf7137611bc670821d104a42444eb8c8281cb31dc01486e50e7e30d4b1c887b10fe201c8c896652cd62e9c5e883ff01c904a6001812f0f4a036c372873f001e04a4a2b8583075e047418d8e3d07ba5b4c18c94052e7e0c0423f858920ae09547ca8aab148a049c0f34129800604bc3d286e503420ebc3af856b0252000c06d873f06560e3c33583dd083a06241c08383172e5a841e0881318b110766138b9d078202dc6d796971cbd0686001812f0f4a036c372873f001e047420e831b01ca26ec0d040e587ba5b4cb9f91a50602095407280e912b60fec299441d80060ffc1c7812887ff19ac1ee831d234a589474680e90eaa1a4cb8c88ae871f036c4dd818303410e0e19586d50706308c5cb8c5b08e2195414885a10cb252aa1c1c50b068e21d21c0c189146618bc85343478e7a5d8a19bcbc7177e2ef40c48c7286331c0482c93d1048a0a9422d91a1086904be00186e50f0e479c001800f0f0e0fd423686fb0e5e1cac1d783830bda186418c89bb066e295c7d98c8913163a6478b812e866f3ab40d0831b830604a218cc3dd063a3a3472142bf9bca1d7210cc3dd05322784b93412f98c231dc2858c4b08ea38fc8f1856882532f9c51d8bec81bf458cbb2861680671aec7c8400380660f740018c1b18121bcc60c80df0f4a0ffc0978aee81bf0f7433589db1836003c370880f15de196409480470c2247d4bd1841d07060e044b28e9f01be3a3479e412997b61b6460d8c090de6304c32594648067000c5da8c1b18121bcc60c8bdb025200ca097d18521fe3032019d33911ba1e4c15f92d0804f19443258bff2eda304a001c00318be009c1ee8c8f0de600cc1d98789119900ce5fa880f190e196410c89d0804f2984647400380660eec01383dd17a20a5c18c8003119642a47d9838e80071d2c641942b00064c5c61a4033804e2fdc09787a5004e31840198c890dea3eec64186e70636234440b8843289658acbd5431b8f4a31ec997412f804e003c3708bf707661b64097831b008e1844a15821d2f46000c1ba874d103623fa18dcbf714aa320cb77874b06622e9a097cbd113762324af180030c9650ac6414033801e009c01987a50da2036c2e68a5706362f446bf82a509625a849e892950d6e1b2c64185ed0992192c09788be8637009c5fb832b18c23ecc63b8c7b2e06142c0404033901e2f444dd8bf718f62322013c03306363ab41dd845f07ba3ab41dd8337004e0cac1a386510c962f74a158bee80670c6c00783bb07ba13743d280db0065137637082ef0c123baa258c6d12d42096cb03973f117e1e4c269431b863612c43d280db07fe0f0422fc7a50da2117a1ffc6d1001e1c04b5093d120b2096c122860b2e7e0a9494a843507fe134c46888430991134e3a5833f0ca627e2264d3d10bda5b9c384853906ea29147b144b18636203c75680270782117e30983470656189c4d78bec804f1b640138bf1285619642bf8992868f184caf3832b0cb22fc218dc31b1d5a26ec19b832b09a62ec219bd3930c261b645d8431b801e06e418d87a501b600cc1e5833680671e943688613065600ca19bd4211ee500ce5d88be70cc200cc5f6431b85de18241d989bb1ffa400c2298db10e061c042d486e10e620e0c1ab95851d9e3cc477d855723ca545218cc7a50da226bc63b42bf8aee303210cc18918e904be36b888d0f2616d4bd98750806706247da40278db21b5c5f7400f8a8e009c3d2800f00662c64377821907b62c9409786e5286215ac15f412f80662c64013800f164a142c3d286ef0a8e2cdcb7a858716160c645998429025e4e1453a4319804e003c10c92911ce2157210cc00f2f4a086215fc78314e61df459985871f522c2a10cc03315d6003c58c80270f4a151c59b86d107c25bd42c38b0b164a142c9108afb025e2ccc94882190aba2aa40bb817d0ca63d8c4d88ac0825f196c214812f10ce0af6a148b308433) (ReplayFast.packedGroup 6 0x21ea00ac509002a0d1210fc81104b2074c1b941b7887230120d7c33f119645640c485770aca158c31a86ab12ed036e9258c6e8187317c60c8c75179e31240c4850b08ea030a010d0a922b20cac74383368007000c56b80db0042000c58c8b39001e2c9439f892f035e1e941bc86d52c662aa4b7d8ac107620a8c2ce961d08d606dc32c865f16662c2c2e5825712f106de28586f30ec6087c46f88dd102e44942b4817f2c1e0ca4b54915a835f1b9422a8787043e0fd449f40db80062bac56b832b00422ce458c86f30e720f043568183158219ac59287670a1623741f18ee7210a2cc436a93910f4a2aa43c3831d2b55008606d968f0041036e0018b3715ae2ce458c817f164a036c5548f35211d036e0018b1900422c94285892f062a1d0c06d817f16720a748638f671615036e0018b3715ae1b6458c8afb24422c92010c0031e5e2cda001c021000608840db8a57001e036c1c0898717a22e9c189828d18ee1cec5fb91e70b0606bc3c3858918961e9423a866306f20acc641847f083e492c01885350d0e49bc7d340db8042000c1108bf702fe58cc0108ba718c231dc2858003044206dc00786e523ce160c0d7878718961e9423a80db0ad221ec43c88071132210cbd585ed2496320cafb97dd17a20c64644422180420884630800317ee09d4b474301866a5a3213acc7b18ee323c5d3865325b6232c8ac850b02fe158a110c02117ee000c14e802118f644646308c770a16323c0bf8563225e5c120dbc021001e000c630830106922e9c7788bf7036e4c9c61a8c7708e231842858ef3174e2f44b4c880122b215820dbcc350caa00a452a8a5102fe066463b8ef30a1611c4b1c887b10fe44bc42888070fba1fa424e849f2d3206dc276840517a207f40fc813907ae19acb0e86e50a6a14e4365851124da12143aa84bb0b96444434691ed047e0c442f68377044209d21a4c0032c660c06010800306020d221c1d12f11aa4c5a1a4c585186a0ee450b8ba7191e2fdc1dc97f52d06234c5e888072d310c060108c61000630d463b850b191e0a745fb97f51196456429d963885770ec41eb961d0602261a0d0d61d0dba599c37d90f9080248a411e960281cf1b643fb40e598be31d46398c488043000c3a1800f0342039cb19802107620a8c1eb88f32c3a431c2358301130e05fc07282bb172e30f432f973d0f4a5c8c46f88dd102e44942b486ab17ce1b541bc8f0d0bda492c2398c588577142c2b4912f11c6491c8c295ed188903966288bed173a30fc379924711be210c07287a506f25eac2f6924b18de5074b89413da8ea580a072c6dd08aa1e1c1fa84a10bba03946384021800606840739633001e04f401081afa2f613ec3a186e523ce515c2c180331406426447390c70fb6233c4bd83992dd6176c4fa41298f0e11b4a2789b48043121c2c496d9004215ac22a87a501b61d8c46e9125035e0aec5f3812917c10aeeb6c876311ba449446f8843102e1b541bc97ab2df617b45df8bbd2496142c23a8bc90ad2089c0d68348835f5b643b188dd224a2e5c5c981298a1611d40944021adb206bc15d802117cd0aee0108bbf078a5bec3d2878707a640e2010d6d90de6142c94784e3222e429c31a862508ea200447088df177a43dc43283c50626463c51b8021057106be5cb96a3172504f66288bed178e2e7437996fb0706414c3d283750f0e184439940e78342000c3a183fb05760ec4151859d07ae19acb0e969708d60c0409e856b08aa1e94073857518462f745c783790dca1d640d791110b96261418886870c4630c412b85c502fe30bc32c8960835f15d4611850b0ad630841c79247035e21da073c1a100060fec15d866b0e860ec4b4b813d0ad611543d283d72c3a0c042ce82a317da2e746138379016e039c1c7c5891cb249bc9b28818827b0f5c1d8961d0602167415187430962137409e838e89bb0ec4b0e846b251e196432f84dd07ae0ec4b0e83010b3a0a8c3a180e70b12308405b831a89bb2e4c29e8ba089630f5c1d8961d060216741518743173a309c05b838f8636039c2c4431b9cee39cc3aa8e628577281c1c78a0709620a2c18d8bbf17062ec45dc850b09c6195405b8471109e200415c82bb251e13b418882270cb218fc5e4860517950c6e33083c50ed2238446e8807224a0c6c43a850b251e215c31295ff171d0e3e2b585750af611545ee838f171d12c650384b1172e308c5df8e83051a19542388661078a202434f907089631bcc271880109622374892853b10e912c6b7987630ece2e0c5dc862f07d6591a1fdc0032c66068218dce83172d0686001800f03420ee418d84b109ba0fec2b584c50de613dc527801689bb0ec42ce83d72c3a4194180895c87f70684001831b07720fec62f916509b914ce0d3965889630684001831b0772003c40e858509620f5ca2a8e61016e27c400b44b18342207418d853318be2f3c33084b08a67207429941a180061d0c007829d034214dc2b584c50de6155c5278c750a1600cc8638c49248e11d446e857f224a2f3c2b4817f130d15feb7988dd224a14ec2b44557898a1bcc3a1857714522fb42ab8bc7076216741eb96d3280a5cfc4ae8c2b0422491c84886308aaf1b6433083c52de6579c46f864b108631bca15924b13fa1e9229bc1a100060a7429b83fb18be2f3c63a8661214e14ee0bf91188a6f)))) (q (q (ReplayFast.packedGroup 6 0xc2c3408481145e15ac39a82ad0d3e16143a084ad095e129ca038cf50962013407e8dd717d21dc42718cfd049613dc31f869105c214ec26484dd062e09a479f81a51db91ac618586811bad1aa633396370226522234fc7891bad0c2e1d9830b0d3312041dbc7830b190c2e34c83b3023a0c2c24086a9076e1a7a354c3b31bce160c3548de70d3229141d9811d06161a0424086a11db20c8c18e870d26e614b45af8201090206043d28e8116c238ec7a684951e951aa635086670766047418584810b16131c34183b31bce1a6429686a10cce0c2c08e84810eae162c2638ce9228a0a6c26586ff24ca43ac03b8cba8d4312042c646998766047418584810d320b3434fc2c70c160dc4349469997321a06240819e8cf3070c0df8f1c8cc73cc40dd8f508cbb12b4a46463f98c63ba2318c08524c9188631f85db2e99185e043808b2989183e7888584876f0b342c983b68c1b5aec23d913b1d5d182e33386690b1d179e02e93fc8bc32d7c2b890248bbb48747b580c68baf5aec29696c08ba712040cf8f6d13a634a229bc02b24de14da2b8cf8d0ae215f45b841999776066401b45cf8dd64d54385408d811a18722e3c29d255106b67ae8f07035a40922dcd3c305c516d677781b31fa9167673f8fc31f1e0b947554593a3ce032a2bfc7271d1d15ee088820f2c6d159e2ef93368aaf06d40d98e2086e30dc456145458cfe3db229dce651a3514de02e85390d6255da27bd4ed133633dc12544e7809e396a271cf51034a3bea26ec44f0892401a264c16f02ce3bfa262c59914b1130e7cb8fff05ca3ada258ce79034a3a42250c52d0965083e088820f27f90af69b28a4502f2439415e4439865610e224fc3d31dbe3e2a24ec66b2dd9120e2c49026890308040074473808e0b24ad544398a1628c220bc66b2d620c7420b41a1ab9a1e1c22a86dd264e516c28a81a0886f30a451d8c00882f11543c38e8a87fb01e403b838514450fee1d6945687eb379cab24219ae4e120c240811d0dba1cfc37d821913064db21ebc3af08d90ec63c3866513650e668bf85b9117e1894baf438f8bda108cb598aee869311d45d743478796207cbac43378e7219841469130863303a41ee91a4862b19a423d873f0f0e11b408e86831ed50c3e1dc8fbc860f259487c91bd0121032e065978101990afe016847e857b0dcc1b6949712ad0ace2d0865d1345087e19a821e854b0a3423a873b054a1a8c353906d2e650a9623a873b23025b7c43d86a11fd909ee189828d056d030e21488d3018623420f9c47103e60b6213ac6dd057d096614b83cb272d07ce34c81f284af399c0d38f5c84a30944307962c84431c0411042458de615dc28589be84430914152421fa0b2139c98c40819e8a5f6c4ca4027afca0f04040906121f6009a0f9c6a70d421aa41a38566836f424494d82310ffd06be375933881cb434421d40db84aa0c1c6ad830e8007000c4e0800301ca51a40078b0b1632000c0728b2508ea06bc59984750a160f6c37f83352dea036c18041af87b60aac3d286ef164a142c39d8a73166e1b4491a8afb2eda2cc42cf874b11a2232c45a9159065215a40bf968c81cb003c58c800315d6039459997a507c20aac3d286f5166e1b44592850b24422bec56b85a10e7a3eec15e802081cb000cbd2800f00062cdc1f0800f00062c6415587a5164a1b44377850b246a2becbb68b310b3e192c51f8ad6801f003cbd2800281872264432825680431b54a1f400f801e008464380c300060f6c62f8c750a16199c4e086ff20aa0cd4624830108ea036e0bf81d30ad208841b940c38042003c6438003183231d40c48c5f0dea293c33383e113820aac62480c301ca1e9423a84290cb621ec42a88990986175cbee80cf047e320420b830e8043000c37f800300420f6c15587a50da25184180817f01b631442628c3d0e9a11d495f40db800600841ed82ab0f4a0c040bf86d101b615dc285893081b70084007800328c230fc638842907b60cd48eb9155240a0aac3d2866722922fb4b4683791f76065c0e981f301b6174c637837319aa0ee45c285ed19ba09ec9b94021800606bc36881b71812008462841b78006003c0d786d1138206dc01083b317da0de40f940218aee490c01041f398e230fc5f680db0852174c7dd8585103a40342f68c6f2276496a0dbcc0d180a15dc285942281b731c461f84290ba617bc2f680da835f5e843d2400f80065e843d286fd001e2fd41bc8c5f0dde5be42d4866707c2270482a81af066a4554736968d179e05fc0cb821f01ca00dc4ad887b10f2425c40388430dce5eac64085ed2bee5acc5d283fd219906be0618c19086e4f44b50832b174a17b44858c80801f000c37e800f07b6199c8a494612f421e9419a860d1cda5a340bf81d319aa0dd4a4b81af0c0a5acc2f39295053a296c2e341af8da206bc0f9874c835f232c8ac81af0aee15942b184750a1630f20d7c8d11086234c4038c5117da2f1c63786ef2bee3ccc5ce85ed053a179a013c9cb2cc100860c48577035e18942b2400f80062704bd087a50da2009c007874d103a5db40f9400f8006270436888cb22b2003c5f08bed2f3e2f9a007c8cb21522344421800307c2199c4e085a90e82003c010832b2bda416428883fd252a1924264828b0dde17841c840279812303401381b684af15144194221a23a) (q (ReplayFast.packedGroup 6 0x1774305c11d0eaa0e6a2eec4110902163c392805d0bba276469880050b4e29146888d4d29f2373c0dd953c8bbb001420286390d8e0ee429b82cd0e3a1a422c7c05d0b1e542424086430d92164c08e83af07560f542c645938d761acc395828924de00940bc85dd07721a2430594168b1f1b04019848100ba05e435d86b30e5618c42c9858e8c6312b408994e90cf9164e08e85928b1f52b402e86430d92163c1d481811a61163e35d86b30e5605e436483b31a120ee499383d50c1653ec5268a530b1d182e31c94888bcf34f40d38cb88bc3300c6bc45dd92e60ee22ebc051009e342a2e9c02f2bad122608984ad2c6d05ce1be8d9313f102ce0b980570c823a6405985030b09030624480c10b090e7e31c839e8aaf001420286410a7712cc2c2452b859a1602250c63909421a3a27bc07b00f231fa272cbab2731138e68281a50362350cbc88cbc89bb393469d81b5193d13260b0816d1a1912865078692876f077cb0243a39cd63dfc1588fc2872f2dec1e08b5c84bb05dc5fc959509c9083e81685992065039e0ec92ba816712842c24089841e039c05985a90b4e1b24321863904ba0ea41cb93dd0e2e589c04480870c3a1a421cbc0b30c861b24107825d074604745f48dd284bb02cc32186c901ce083c12e811d072e1d541db83ab0ee609741cb87550166039c08e8481000a101431c858f2f0a331c06695c11a8a1a421dbc005080a582cb138d32872f083c05986392612039c059825d023a1acc3ac85810902389c31c85ad0d261a3446380c500f6116c0158cd70b1d09761dc80b30c72190c36485a70b52039c1078743059a0b3c12e83970ee65a345628bd5076e4f0c2c286910bce121c12194d91daa317430e825f1a490ede05980e7041e1b24b468bd5000a101435d86410b5216b40518cd508064d948d2954319f10e5e07380b3041e0b34167825d0c724c2212ec4810c721e24349868f048660045be808b304642f430b84ad1a4d02ce107825d01660e5a1d0d3490ee64d2a1cdd457019502ce35084810166083c1d680e70e860e6c3a987710eda1dccabb90b7010a4d943a18cd521e6056a1cdc6a10736083a059c25d041e02cc1cbd32d0d410c067cf8bc48167039c1dc8397016609741078301094e43343b89306872f083c073874309020c043c483970b1d0c062c280b38166097410780e70e861204a03932d090228bc52287890bc102ce12e820f0602083c12e930704ba0ee4073820f0e861204a0383a101660b342ee858e8743039c107825d07420c065f48300874312043a1940707720b342408da5148a185c5af93731a6a3f541f68ff28737097498343978cd2292c7b5425d8902083c073825d072e4f0c3a1860b0af60edc349439784ba416c12e80e7041e1d0c1ce9791075a582c1cb86670f063be21cbc0e7041e09741d68743073a582c86384810b1d097624080e7072e4cfc09695e90b0a129c10787430c1658749fe90cd25520e84043936504b90e5e1cb848101ce028c107839b17d21e2433384c90e2e4d948ab8cd48993433495b813301610e6e1cb848101ce29746f54397841e1d0c1cb839d218e12042c5439781ce4ec49b283b92f22083c1cb839b073a120405184c90f12455c3b6836c89931d0c18b86a90b21117e375934481cf039c10786a108be1e0c3b9830088bf1a84a33820e873f3b5486b43178cd21924263869285372e2c0de81bb1d09039e24080e70d660a6c18b83b70eb50c5e14d820f0902039c35d83971122163214dc481041e1d0c073829b000a101422f858481cf0e7c0738317090257e42c6439f873e1204258c7730b19039e0738481041e1d0c2c2839f0f121db43b880af033a0c0c295845fad76162a1cfc3170902083c1cf82e3024e4ebc846439f81ce0c5c240820f0e860e7c171852f0a361b343ba858c862f120418b858a8807117c1b6431789020c5c339858c862f039c18b820f0eaa4c24350431781ce1614107839d09021d0c863858a81cf039c82d80e719e6430c522820f19aa1e2424540b181620672073c20f072e039c350824bae3650c2073c4810b16083c3a183170cce02bc240819d024e0e5c1ce817f2d82137c125820101cd0c5e107839d09021d0c3c48de9024e42f403b95e9130a163a185c005012244cc0ae94e105c3223c64e8dfa853751e4019425d86d2512412e40e796de2d845bc80e716ad092e12581c51c61092e2ab8ce2841f1204340824b075e0c5c107873f04960a6c1d784810c16515cb4b420f8536092c1d786810902182c1708be90f121db43a0820f148a361c18585712aee174c85b852f0c61083e517858527fa083c95493651a350b86240860b0536092c2c687412aee3db4484429b89020b841db824b075e0a6a170c24b075e120434082e10e690c2e33c866284971a04240830b04960c5e69882010301092e2408317076e092a18bc24b061651ca15ec02d004600ac14f898485371a0412b424b84962914185868109020c5c2c68741280e12c45f487710eda2e7c15e857109ba15ecabb9407234a29146c384c90a5a12b49fe869105360da42b3840289bb34ac7ff44c98b0a58dc7ac811313a60602258c31709021a04185824b148a16343a094071eba17847e681810b0a12b491d431784960c2c340848105c334742c285d70b15092e185868129fe092c34c86b08497) (ReplayFast.packedGroup 6 0x18e42c74193800202f4025872302e616a42d597b7031a00147038d5f1a0a350c6d5826b0c6e553a0b9c0bd00961c8c8cb40bd8096000435d85a70b5216ac359872702fa1ca43078193017a118c00d920d2f6e3b2c10693c30e52183c393864305a6001420285a702e508360248057127a24dc0098b9100ca101c681419380961c9c39480bd08c616a42d597b71d960834307817d0036483400080131a0a350c08d976a81bb1ca430787270002001420285a706fa2cc205ec04b0e521c9c6ce404b8d8202f47b0804b00ba08a406e8193006508a604590bc8327017402580bd0d661aec3978787000a10143208ac50a75012e3608033017a3d8435986bb0e5e1a1c025418d831a366c6b54147948a60da025c04b017a53f2025c0bd14ce1acc35d80bd0e5e3d84343804a818b047c0dd814a80971acc35d80bd0e5e1d541dc804b002602f47b094b5039a190c16980c529ae17b493b86b30d761cbc02580012a321d5400280410c861b242d481f707660e1c1d583bb0ee600a40a381930fb21e7c029935b1275051e2b580050b5219bc414858511ba44bc2438793111e1d1c9ad8b44818b1acc35d80bd0e5e1d5402e80bd24ee000449685a716622cdc36b864b0b522ccc522800500821b24a0981b9175212341d994fb264a00a205ec05d02f242f43608033017a01744ec8229028e0b5c06287250d1607ee3058d7c818b01740bc80bd2386006c4ec86bb0d661cac3448001045203140a3c229028e1d5434585e0828f2914c228179028e009411489d90d76190c359872b0d1219f416985010b76164c1d793310b11031600280411b8234c42708cab1a9a35f46b3844b056201444c740bd80ba430c3608033018a017400081fb0e4a18eca9094f9009627640bc800500821b242d485ad148a1d5468483b90bc2004c9ac88ad055a48342eb80bc8c770004062805d03f618ec0bc83750d92169c3aa8d0916622cdc2f083bb062221b20fdc001018a52b40fd863b800a101432084b316aa2bea0fdd4ad000a101432080c5096601744ec80010b4e2b5c57d8b311702089c554811d0b2503160fd8725018a18ea1cdc11d073518ee009804b29f2000438185a70b522cc44968b33000a01046e084e11b9e17cc8dc40c580ba49bc01580c483f70174a5686bb0d6607ec0bc8001125e391a307c005080a1aec36386c10b4e1acc14082148c1700142d38cab1a9a28346e745e7aa4636ba2f0c64313b24e3a2eec6430d920eac1d940bd8f36472c002950b017a34da2ddc0010b4e27545698b1b1b062a9229bcd5f04c235da275c2d7000a101432084b30b4e2d546a68afd159e089c55044e182de37020fdc63902221a4a0e6c5e1180609a46a4418d80a60134669404b800a11242258dfe800313840c685e709c2063400085a90b565edc08981cd0a4646cc9d884870026502c02c804b000a13ac43086890f6e341c00781fb05c113ae0c681cd09c2000429191b3281601e40518bd5022618e432190bb245627642dd41cd89c2063454d818d09c2148c35d86c1183e07343c384e1039a06340bd84810b1a1dcc6c441cd831a13842918d26831b00040e694eb031a53fa0e6c153039a344c0e688a501ce1384ac786bb0d9213ac393836c89d7039c35d86390ef21a820e6c5a90b561384bdb80010b5a1c742c0802300560474307400189c200042f3800109c2001420281cd0a4634cc3dd881d1b8913760028405024e148c26e41cd8c72073427080010d22001420286bb0d66331c2918e0c8003120400044dd9a664a02000c4dd1a26138426e8e230b5216acbdb81cd273a13ac393853717aa53042648013000a1014a808e031b4e37e470c8cdb1a3e12f413981c1000114de26e94cd1a0113ae70e84dd89ba1e142c644dd9b3a073627087231c3a138439186bb0c7214dc2ee84eb0a4613740e681d91a2a1de42c444eb89c214dc0bd872308ce001420286bb0c721acc2918d3309d5177627085370bba179e29194788bbb138400284050a46162c699959b1a2914de24085368b1f4e34349453789c21c8c35d86390a6e53ac45280e718f114dea5a84e10e46119c35d86430d66156c29b91e70b16163468a8d7129f6042c05090bb12aa0eca29bc4e10e46119c35d86390d6613aea7480730d25138602e858f09c207342758f6114ce535c6ec97d9001e58144ea85dc89d7017486184e189c2163c2f344e18b1e017431c86410d8213840e6940b17aa01ec02d89d509d600cc50a865d29ad13862c7805d0d761acc29b872f1ec21a14a6b800f2c0a535c31c86410b5216acaeb84e113aa4e745028b6a8a6f01b411485370b1e535c24086430d920ea40c08d3c8a6f01b43638005080a18e429b871d018b031453445dd8c7630f22c7c05d0d761acc2c78ac50bba1cbc03687870b0a299c5f145dd80ba430c2c7c58f14ce163c2ee84dd0d661aec39795090eaa155a2eec6c10066163c35986bb0e5e017430586b30d76163c3978f610d0a177424086430d920ea469894f903011776240856b0d661aec2c7872f0c861b242d483b307560eec3b980290bba23743b486610ece1bcc8c286e88bbb1e4c5be92d11f01163e02e86430d9216a41ba817913b2163c03685dd2a1229143aa83b3077212049378d0905a600ac1dd8773062200a418e832501d62ea4352863190fa1d9a2eec58f00ba))) (q (q (ReplayFast.packedGroup 6 0x37411d811d09c1037603280b30c72190c16885810d21030600094f281670194121407380023512032c00100520e7c3aa87890c7233fa014c0c100e61acc0148215039a01cc01481930a46019406e813710a6148c09b85a70b5a4d44059983681bb01cc0c9808d82f20232014c19300e6051c06086b301ba1d6c0e6819306ea1e0c014852329f200042d385a90f4a2cc459994930da6196478640dd832601cc0a38065039a36740c980dd018201cc0008179050a2fa43c48229024a088cb8f8a27198508a636480010d76169c2d483731b365ae45d48f251b9d088e00284050d7616a42d58523024a270c21e8468842b1a2c3ad4193832601cc34580c11ba5057608a815c832701cc06081cd0326047410a885309d5085608e94572c61064e03980c100ca169c2d6819326a2155a0c9c005080a54040e680010b4e16a410a896b120e2b7456c8adb0bde004c0c98d031aba101c6d442159b3a03662bf805c818301cc000808900ca03644b680c10a46606409bc68b0002001420285a7297e0df459e40d981b21d5409b80e70d7618e43bc811d0d8e1acc1d78e390b19063608a805d02bb118c3b5413781b201cc060852b022a000435d86390c821b1c36486c10d6601742c18ed32ece09744b840d9877203040398065022a0364c0c831d064648b409b85852a86121c2818013061504de032807330320004044831d245a0304295983306460ab406c8ecb031a0014020805d124605740bb817d002604dc2108c070f350306032863901821d5434640c180ca01cc0608557000218e432197910d1a2fa46b440c180e60b342ab406580e6000434380650d1229f4359875b295a00043d285a70b52022456b8b3116663eec59b408d800245f2032c07300021a242d3868714fa00142028089303252b45988065023a0d742c18aa915f62e041138ad680cb01cc0008a7d01121a242d38687295a01744b69277166217b4188856b000a037459b864b255e234c8f988072c0201945548223011a0ae40038e06811b169c598864b00021e94317828d052210245608aeb226e00a2032d8190d121a1c166983300c901ce0608073011a047416b821483f753f44ec81fa842b01cc6a8408d8c722902039c073000216a42d382150452023485e421580e6030410a839b0d661d6c34285a7023a16b46c0950909d508563aa839e839b000404440dda816155a060c001073e03045f485e6818301cc291863900e6030434880d9073e0004044800517d210c493b821501ba07340098b85090e0b8210ac005080a1aec36386c10b4e1acc10a808b1b1110c60008be921861772060c39f00e61a1421880010c862fa40608d68886300142028641170a502c25940c180022e34a5a86bb0c861b2416980c106d90e7e0008a7080e701cc1cf811d0c72090c34882d784760b5a121c24329f90e7e03987550002017431c8ed5073e1a3c46384a109c908ee2d385ad047501ce21880730c72169c2d68691091a08ec2088cfa891b18e4348864305a20b5e2c081fa80e7017435d86c9091a01ccac780e706d901ce02e8431091a536476580010112001402086bb0c721b1c36486c10d6614dc348839f05ae004c26494c1026e25c40498ed300e6121c3cd91cb017616f229bc6390c860ee416984e188221a42246c0010c7205f476a855c8863000402e846718fe09f42d485a7073e55fc9cc420da9f20832121c001048508366788d310862333a05ec3c115e101ce12f8ec129b501960028e07197a14dc003404b8c86169c1698c9513f1000610691c50001006e0028d4d0b66373a000c001148a02f41069836800301cc05e868b091a00142028641017a2a04243820d271a006c4b5804b00e61c8c00085a70b5216ac2ac855b2f6e09e456c8adb241a01940098193111e37ea246c04b0ab2156c05e938d0036000474c963109d501ce10691c50096156c05e938d0d761acc106872d0d12012c233801b000201cc275440784d63212106c0bd00961c9c394817d0d761acc0028405271a00042d38d9d00920df449b40bd803653f402586390e4e1ca4347401b8096001420286bb0c821b0405e801b041a05ec2038d2d15020b346aa4407817a115402580bd0036101c0009819198e1c8c345881d000a169c7008d591c2a32dc2d9849515f9101e05e8d7282e7001422084491be5006e05e804b000a101400d87270f0a05ccbc2858929a505ce203801b0f0e207206ec005080a169c029980b1269006e203804b02e6118c05e85a90b565edc00280410d761accbc6848d0e5a05f400d94db103a121c06e80131bfa080cac0448d80961ca424684870b5216acbdb94b5039a37f40028041002656040b68daa891b02f4bc6881d080f02f402584070e4e5242203c0bd1c2d05ce31c81730d21083605e815282e702f400284051a66012c3918d72817b012c29186bb0d6602f40b9820d0d121a2c396420d841a012c0b9856b09da1d542a38001080e1e1401444078b4e101c2d4918516762ccc58e8b450b361bcc36b92a4880f237447187930f2a166cb7042d7859e1602106c0bd232d05ce05e86bb0d6605cc3968755041a0014202864107720b3429d419382ce064a106c63902e61a420c9c16d19d905ce02586bb0c721c8c106819302e64954073877882e7012c233872302e61aec359855b1ae234542c48e1c841b) (ReplayFast.packedGroup 6 0x6e406781bd192239ec7a342839b2e044c255843c80031c742c080010cb909f6144894c8257121c0d4817f050e0a247d5816d05063dd401f827d1f1e014412f8087019e03e4095860b019a1812305c28705123eac0b6808b010e01e4156860b0b2a3f4c4c595d28c1728f430b8e5282573aac7a3809b1dde1c641a0856d0255181672984991f8e149c7e985950e2218143ef8fcb23a20fe410b8c9309764eb2302c4450026504c79681b92c090c1e37086fb13be0c1a2a8d0912496515c8f38583059e0b243428550886f2c046128387086d17e637988db2ca6414a2f3c47b0cd23dac1be84f728ed01961e283bd15e9013604a804d01fe00ec03294128bc3132c7c4425d84ba286a26fc4df0dee16322eec4fb28d5175e23584088b9f42a40c583bf139629b22e2c60523fe188c2e240159dc6151c19586ad102e1b541bc80150c5116f61e686cf1056232c46e908a8a9f15bc85743459846080457b416ba8960d14833870902d6153c13682051b9515ee956857b01e516ee55f8abd0b7a2adc2dd8acb07822b044dc912f00fe2b2492991e7157116f62dd8acb15822adc03f8ac90b7a16ec5658ac1156e0f0499088df10862af48348ab48b7b1e1c56345bb9582509c2dd8abf0b9e2aec23a8abd0a1616f42b792430ac1173e56089c1286916f63c18ac88b772b04b6394348b73142c53645b3967215b459745ad8daa0de42e745ab82a62c8c3778b4a853f0a7c4d645a99cfa06f476b45a788a6291a2c9ceb90b1f0e8491791a48af702b41284557875a57ec14e934b2c6a24ac043827f2d1115162dc8dd6857b2ca429e8abe8003000415e44898002122229dc0010af50dc600083708a6f0004306431780020c5a0d0c001034114ae0008dbc8a3b00042a2450580021f42053c001014d140e000893889fb00043ed44f7800233f2275c00122891396000966689c7000477b42eb80020baa25ac001096913860008e2c89bf000472544dd800256a2264c0010d0512fe0009696896f0004b2d44b38002339a250c00114c9124e0008bc085fb000417e449180025c52246c0010921121600084de88d3000448240ab800202aa233c001276d10f60009636886300044ba442180022612208c00122791026000961c815f00040574407800250121d0c0012da50e7e000851c87370004863437d800255da1b9c0012ac10bb600082ec86ab0004ad0430380020c0a1a3c00106a90c8e00094088617000484b42e18002501a16bc00125e10b56000867a85a300049de425d800243aa12cc00121990946000864884870004366423baf522c82114cab325be2b82111c763230a1bcc58e41f3a64e18aa0c4c18903e508563359754841b59a4bbc41fb806a00b424241cd9686225c58841a78a7a18aa0ccd0650331064e38487a10e1500a614e8028831b01f44f54173824e4cf20a9c6eb2f89051e1e08a84826f0004ad2411d8002516a081c66104b10396330834681bb415c07240d9ad8212da060c56f18ad02ce14e8504811b0eb41d04073834e3e92036c67104a101960268102809700244c8403389fa26a2014c7431399006e0b385f8802711144a340119446384a002c6f5097d000600280010d82006c6c28032800b006c0028405002234cc0148001055e006c0a94011800200a400d8153055e004402580131dca03640368597036a32ca009c5ed0c72207408e96310d210046014801b02a6004400082ae802300a4025801b000a00444be8e050926165c57d4011811a0a0c12f85a7000216a4233957f0036054c0bd8073143e29f40098005016601942cb8d6d1b4232cca6c805102da06d40b9801080cb190c1698ee50026001402089ef15f62e3c0da8c39196605b422491b100c902ce03980cd023a2072025c02900360004002840502a6012c1578d328097006c014815302f6030423180b301ba012a059c01b0d16385a025c01b005202cc70a804b13b2524206ec1130c2e0242025c01b000a1014c0a804a8183006c0148153003638040598e15000200142d385a901823844a6c8df701ba13bc24a8cb72b3607345298b0f162217bc58640dd800a0fcc00d8e011c2a1134009863908161a4441d883d10b61eac27a84bb097a33644a0959b1a76212c65b40c18036380470a80050c72030434880d9092a32dc26e8cc72365036600087a50b4e16a461685ef185d02ce00d80010b4e16a453e84672afe5242046c001238d01b65ec80011601019624984f880bb04640e090ec805301b400dc01b00ee01ec000855d003601740e6802880bb000427b805b00ae169c2d48d8513aa288450c94d5143900a600084f700b6015c2d385a9123e250c49b893d0bde37c200dc0650036051c032808d00370194059805d005253ac06e811d10a603644b585a700362b6206cc6b301b21d6a06ec065016600a46e9868b0aad00a606e802907721d5470e40dd80ca606406e80b3000a10142d3805d026e1a2c271837d30462b6209bc11d0aad0376032818d023a155c059c0650b4e16b49a880b300ba00042d480dd27ba1604ab194ff026e25ac56c8adb15ba17bc6e7413780020a1487e820c81bb00a403285a70b5a4d44059805d000218e408e84110d1a1e2406c896b2dea2df2059c0650c720b342c0805d0d1a1d541dc405d800229f402e40658c8602cc03280dd05aa07ea06ec0b30c72)) (q (ReplayFast.packedGroup 6 0x23c0dc8d970002566c7e78eab02d2110c5b3804a82d303b47e580530192097c0478d970002566c7e78c530902185c22181691ddd08d62208fd30a3e3f1a104cfd703b203241ba8db881db03b406483751fae077c6dc41638c763aaa076c0ed1f963f5c0dc80c906ea121c7ea8f2d02c602a40738f4704123aac0f08db884133cb412f80f904120534a8d956f0f9612ec62791cb111e109c7e38a491ca50826796811f00a6097c29f8fd3111e3f1c11a85270f7a3bbc8e88d8f084a4dc2076c0ed1ca6121c7e580c904be05b407f82091f9e12a44478fc684133f2c02981b9088605549fa8f4723a20824ad786291d5508263148b6681db121c7e580c9095a12bc7e78fc702da041c12f888e8193097c0458087011e06e47d5895705020a247c78f751fb2082c07685b501923f3c1878fcb0412121c1c984af1f8e2d941f9840d108220e43fc8845048e55a416d84bb29ba2d9a1c9cd8d1f9e041c7ba803f1f1e01447ea80a9189e504c0b781671fa63bbc293852916ca58bc2e485e918f908267e78107051216d41408f75007e021c047808b12ae3e3c028825f04123f540548c4f282605bc0b38fd31dde149c2948fc716ca172464c420984be021c9d88f47041205bc0b385811fa50826083803f00a21e448e8939504110c3e7d580c91f9e041c14480ed0b6a0a047ba803f010e023c04589571f1e014412f81b909f245dc3cd87e50fd6180c18793b11e8e183c29683928c1f3f647ba8fc72b3e0ab4066430f83723eac0648fcf09f20a047ba803f04be0a2407685b5010e023c04589571f1e014408391770fca180c7ec830f095e5f52301cfd501522fca187cfab051203b42da82811eea00fc043808f0116255c7c7805101923f3c083825f09f21e6c3f58e5d23ce0ab418744f9810e01e4047816102de3cb47e9896517f103267d5828901da16d41408087011e022c4ab825f05063f1c5b280c9291a197424380f101ba3f647e58d8d07e617f444d840c81933eac0768283037212ec140828916ca3f1c2da8f75007e021c047808b12ae3e3c0288fd904be3dac33494a3019213e499d8f471d564dc43da883710921e7cab4860302c205bc7e587031e5a2fe47e94283949219a414145b59fb211442268fcf1f8e463452440ed9f560a047ba803f010e023c04589571f1e01441448fd91ca616d43078fd703be07640f08f2d1e8e3aac3208451089a111c0768fce8c8303fc12f8087011e1e449f9815523a23f3c2438c470976141a31fcb7f21864762307c16106a63cb22dace5305023dd4043808f0116255c7c7820b04be06e47e185b51d56183c796863b83ba3f5a307c1b904be021c047808b12ae0a241408f751f1e082c7298fc30b6a3aac07f8fd902c2183c7e995470f9e18e69ba86379e8e18a60eb8fd68c1f05840a48e5301fe0a247ec8087011e022c4ab8f8f0502097c3078b7f1bc1183e7ba803f00a2149c7e3844d22ee1f3c9ba90c31e8d16d607f8f8f012a55cc3da87f5281d164626880aa8b03148c77741ff84e607fa27cc0ff01f2394c99d8eaa860314b47e34261897655b211ac52700d63bba104d59b1d5504b67a380e781ce02a40968fc304123cb411a83572b323e3c755830505ca16ea11ac0e704123cb47ea8fd30b2a000c521420981ce430c104412d81ce430c77780a906a63cb45fd801b01ce0d4c79690c30259082677780a900360342096d5151ddd039e6dc9237257636e40ec8fd681533f542da81a9036a3d1c729848114b9006e6cb81b90036322c6488fd701520b840b98b7e8153039c00d8c911fae322caa18fcf01e606e4054862f1bc607dc2c08e53267a448408b81271dde09841048fd91c161f0c11a8487092a3f1caba812c84c3006c6458c911e5a3f5c99e81271dde045c0dc95431f9e03cc054862f2b1504b67ba8261025908d642f84f88413099c096c3511f1d039e00d8fd7191648dc0738de281e7110c2248fcb2a663f1a00dc01b1fad00e61b08300803706e401c8fcf003613442c891f08037183c7e980391f9e04b40dc960501e6056c0ba8eef0bc63aac07c81c51f860d8418081f7003504b6225844501db3f1c7e580eb87f24eca00dcfab007a06e430591770f86006c8dc4039837203cc0ad81750c1e00e401780ed1d5606f40e28f4701d63f0a076cfd30b32041c0ba96051dde00f4042860b01da12ec26d812d06c236e2096cfcb0602442201cc1b901e6056c042805700723f0c0df81c51e8e3aac0549257250a5ed401b40398c1e3f4c2278107037203cc0ad81751f565814777803d010a022c02b860b06c23e3c18080510f3a1e7c8bb87f90f561f0c01c8eab037a3d1c075c0e7246d00e677780eb005a02840548e5316fe3d1ca858039055a08d47ba40eb81d600dc16d820881e7183c7e981b90c1600ac092812d1ac63d1c0de81bf1d563f0c31780f309a2136c7e78fcb089e014c1a983651f56049477781170062365c19186e71b96097c11c8b5081e704b47a381bd1d5600ac0dc80f28c1f06e430786291fae3f0c7d5958f27fe3d1c0158117024a0d840de8eef1ac63e3c1808eab00a218bc31b80f381e6164645d85908c6f134426d8fcf1f96110c0b4462f81ea041c07684d11f9d18a630783531f85183e0df8f470c1b563c7eb460b82c2059c79696051ddd16060dc8d970b0218161708eaa8b03) (ReplayFast.packedGroup 6 0x2d82013ca8f00ba2de41c385710302009c5b7405d870e01741d7945680bb017439f8b4f16c22a3c05b8387033e06045b785750312195c25f80891c8101765a78a8f08aa0ec45ba85a10cb2160c5b082d916dd014e1ea877a8073000c547402f835255ba015c6692919006e0289270801700e47a3800b0ad6039a005cfd500563f4c2918eef00363f3c0178e5301fe002c28f8fc708921254298885b1fae162c25d84f4803700e47a3802b1fa6002c00d93151e59006e7eb802b1fa6006c02980730a463bbc02e802f1ca603fc0058d970b22020c755405d80723d1c02e8eab2a863f5a02ec0391e8e00ac7e9805d0c1a3cb202ec02f1ca602540158fd300e6148c777856b09da03fc029801b1b2a364428f805d00d602e47e387bd0caa123c8e880d711d63fb44444083812a02ec04187aa80e700e4096402f80723d1c0158fd30016365c7eb933f026a04cc017923700e6023c38a8721048501ce0058072805f00e47a3800b1fae4cfc09a802f00e6023e01c8f4700563f4c005801b00a63f5c0cf8a890b1a0c3433993b108221c5a029c0391e8e00ac7e980a90a462dfc0298fd681071f34a8a40398016365c01c80ff01f2020a01cc00b0036023c0548a8f00563f4c01c808f1faa313c1578455011e3f5400d800b1fae162c7b58958811f00ac7e9852300733f5c0bf8d631dde046c00d90ed27d21ef48e887c90faa023c3e1803d0016365c04c8fcf0072025c04d80838c0a394a01cc00b0c16006c0418eab0b16136c7e58237009a3cb42fa83530071020e00d800b01050266015801b0016365c276859b0b22221c7559125210a026c06b88fb031e06448c083bd0d565d62047c01b0016365c6278fd70b223aac04d808381ae01ce25d858a80573ef4039802b0036002c5478a950a962a2a039cfd70016020c03980f91d56028431740839ca603fc039c0730016006c0158a8b0056002c00d8a8f0b323f3c7a38fd701063bbc5228f2d0a7e4f3c7e540839fae006c00593e90f7a47442c584bb09a24dc4755407380563f5c2a3801b0016365c547802f033e166409a8e57073a3f3c05882d480573f5c2a3800b0056476431f8fbd01123ec4017402b81523f5c2a38d9700a63d1c6b18fbd011200ac0398fce80571c74000802b08ca49bc39940739b2e002c5228f2d05c23aac7eb801b0b32113c262853f0b1a162c7e584bb0ce61354237852b090e032a029c00b267e04d47de8089005f1b8426f400b80e63aac31b80731d56014c7e7810f005e394c07f803b013a472c0058fd301923cb40b0804f0372047c213848705f63f2c22295510f9e45dc7eb81e109a23d24b8c8fd90106099c7ba808f1f1d014e017809d2396002c7e980c91e5a01cc75581b901323d1c5d684c50a7e3f5ca998fca805f002c7e9802f1f9e1664001402f80e63aac029800b1fa603247968fd70a7e3f2ca998fc7013a20ec17d84e9090e00ba029c0731d56566c02987d310e6002c7e980c91e5a05840dc80991e8e13147e78283095a3f1c7ea844b0b2a154a04ec7cb00a70324796816100e63aac0dc863880170324796816100e63aac0dc8fd703ae3d1c08f800b0f96052a005c0030016313c7ea85230f7e01cc7558fd703ae02747a3400b80e63aac005898d02fa36e403980531d5503260b1807380e63d1c04ccfd703b2074c7968481037236e48618dde80e701cc04c8f2d02fe033c0f2816101f20f8479480c78976162204cc07303be3f5a039c07302fe033c52281e280e701cc04d817f03723bbc6b1811b01323cb404e87bd0faa3f5c0c781df16ed02769f48eee81333bbc04c8b950f9502660dc804c80e706e447d87b50f9a01cc0268f2c811f188c15682cf2a1a394a039c073011e0d5c6dc408f86c201ce067804b07ba0c12026c16126e9012e24085ba805f0fc404c400b801608247a3400b8096023c0058fd7099603c421d400b80e63aac07c804d005e000c7e7848704be313c2cc8fd51fa612bc7e384490a46002c7774073819205b4026802f0096097c0dc8d972ac601cc7e780c7013a537426d8fd6818f041c25384a51faa02a47e38597008211244969412813b03a4025808f1b2e0b5c338843a80e7028425183a1013901360648375009a36e4029c1e11fad013675585e31ca600bc243804b0192097c04581b902da01cc0ca8155097613c47e780f121e23f1c226844b1fb23f4c44a8fd6805f012c0648087011e06e402985e31d5600bc28384cb1fad00be07c816d02fe097c043808f1f9e0334026802f09764dc43da91d10f3e1f7c01e80410c060c04777404d9ca64764026402f818e00bc21a40cd8892113c7e38fd3042e147c9458fbe80a7012c17d8fcf2b36394c12f8fd703ba3cb407993f2809708247a380ed1f9603241ba825f010e023c0dc804b1ca6476406680531d5604ac7e7844327e63cb40ed8db8825706e4047808704be03247e580ed04123d1c0258e5323b203340298eab27063f5a029c0ff007605b409580531f9d04ae221804c80a7014c28384bb26e21ed43cf8171046903360258e5301fe00ec10480c902da3d1c0768fcb04be021c04781b91faa033475581691f9e141c25d807326e21ed49e9812b1fb1033606483e91fae07847e1404b841203b402580cc82d3180c8e994a4819b3f5404380cd103a4c041fa404b819205b40768fcb04be))))) (q (q (q (ReplayFast.packedGroup 6 0x2a2c929887f0f2e21e4285858b0e761d0437283bb152208d41d88a930dea08dc12185110a2a144c7d883752e720c5c1ca81f9075d08de19483e3150508d6548801f0f062a348f38a871516494c43c884310ca2a549bd86d322fe108c2f696b31e49086622a8a950f06007c54191e7150e2a345458209a4a606de93c90688047008c0db41fd80460c1a0fcc023053d00a601180288333008c0cc415d804605720fac023093d07c6011821883b7008c7c941a380465c7a00bc023002d06860118e988337008c75340e38046038a0cac0231555064e01184a08313008c5c4418180461ffa0b8c023065d05a601189228093008c0244163804619f20aac023131504ce01185c2825b008c210412b8046260a079c02312fd03c6011897a81db008c8bc40e980461002073c02312c90396011895e819b008c4ae40c98046256a01bc023006d0246011809081772da410083130b7501ee2e393ee80f302bc0ce40778bce14da03ac6d9244215bc3a688d11196210c8ac90a920d222a45b1863505560eec4fd95cf16b5016ea50856508e20d1202cc5451bd5003e007801e8047008c68384810045015e442859a80ab1bc430940258de65ba2011c05500460164236894a804702ec011890d07a60f4447b80252076039a012c0bb004624341e9833500aa0a7481d83a880470e1c4a180bb004a008c02b895107c223dc0cd80c880af250c05d805712020f7447b9249124d015e375805500b2252cb7988dd224a247ca2b8911124e494c49740558176015402b890d07c20f744a885bb00b6250c375807480b7015405d83e112a2016c476893d0de20f742dd8057121a01d603b807500f201ec0c185b080af0f4c05d40558176009401190b911ee01644a5805500ae03344a180e901ca243447b80bb00b625441f29059127a1bc432c9269124d03a605d805912960eb41e880e791fa01d402a805700f216ec1938313146903963c08b5e819b23dc064c70300ee01d402a805700f201ec2d8838506f20a6a05dc0bb004a008c0d1805500ae2e7cb8e88f6818f197c1a440bb80b2252c05d89430dba10ac08e40bb8e060ff202cc0c700aa015c02c80c911ed016605d8951125e031c02a805700b20794b11893d02fe0eec378888b124d032681d8a04818f24bc06480c7122d032605d895100b224f48c280c911b9031e05d80c6819345ec48892bd124d016602d80590cca4da205dc7450176033406483e12e3903363a296f5017503263a2892f01765be449e891f0dea161c0ec8927122e0aac2b784291286152c53a40bb91ee40ec02a8057173e2d7c502878517d102de32f89e68163194c41085ba815346d43a740a19a420c34193409d86f21b44377882b106222fc3d783ef20d25eac833810508a65a4a04cc5bf0485023e8d385730705020e044947a80e7209c470937680bb03942dd405380e6014c5758ad7065600e41df8003163201746f38b25030215ac505407380ba51ca029c00300ba01cc0298b3880e70174a438b2500ba000c3b0858d090e11c42ab8aa90caa2c6401c83c720721bcc70d833707a22b0202ec00300b901ae43d88e1106901763c1801f0f0e0174592806b28ae2bec59c86e50f4a28e43af88dd0ad644948d1850b163101ae59c87a524920cec575405d8f0e1e0c00f87a5033e05fc5928b390dd601cc02e806a80e715ac035d78915521e9459c86eb125a24a456b83c714725bec36a837911be2374472862b108644943cb840903ea07c438597ab07de11ac2299447032501763aa858315f611c41e792b2804f281452285a8802b1bac00a401f803e2dec02e916b0f4a009c5a78667151e1bfcb25914714ee2d4c5ae8b790ca61b4429997bc80bb009c5a7801f16f62a3c4b480890f0a170c5b995cf11762d745a9879916ad009e00f8b7b0dfe2dbc547802701121e9400f8b7b0cce29dc3bf8b790ae24cbc46590a9003e2dec3338a8f07be451c5a9966f16b9009e5b78b6b003e2dec4b485c316e645ac3c287410b16009c5bc86d724422d842f385dd0a6d009e00f8b7b05560eec54784552b9a15ac5ae843916ad007e547801f004e01745bc8b6f048a2daa02ed5cd16ba11542b58761072e2a3c2c18b6116de11c41c64027803e0ab43b08a8f12ce258c3d286eb004e2d741cb8b5706563b8c0c186ad289a07e40fe8817108620bca2597ab2f5e09b4ba9402796ae2a3c0138b790f4a1b542b8874d11a2210c37587610f12117cbd5974f16a5009e3d2802716ae1b5414e87430dd65e241d685510cea3a042b58b61043a017445f88dd2f565bcc2f68b530cd60c7497a83710d2101765b79125102a0d0c35591a2804f2dcc3d286eb151e009c5a986612de623743c9805d16f25e242c18b6b16c239145b7405d8c96556a013d07d13d20eb476d401f803e2d3c02e8b790f4a194c013887116a5009e02e80272fd22d7202ec7a5004e2d743a18b4f00ba01ac5a982a30cd601cc5b091e70b06492c20f90910736138c3438623061101ce54789e916ea2dbc5b586591c8901765a7805d16a601aeb7d8b5680bb2dcc5a786eb16ae3a04a0f941d0bda4f445ba401f804e2d745a78a8f12d2007c22a83b116ea1bc42c18b61137a06845a9401f969e2de43298a8f0ae201ac5b9805d003d01ae5b58a8f0ae22de436b921b16dd017654791f5008e50ac202821d134e) (q (ReplayFast.packedGroup 6 0x55745739789075a10442b58029162e05fc02d41958cc2076c0ca88e083b75c8c11183b1163d06560ca8aa50caa0d143278b1b2856066656996fb163d065655283c50cc20a3439c8b1708ea39bc15297c9163a15b458d976d068903a62db8b2281a70a5c3c183bd15a6557441390f710aa5e9405d80d306223b6427692c7162d038e339841081bf0e940cc40cb93822c5c8c08b06816701fc58b40af815e2b843c38b3928ae032c05983ae81972d045a583ad164616ac5599069283e23142f697ff100e03a2059cae10f0e2d2c59c86d5015e2d042cf86e50b0630cc57a873d065602cc5919069117e22cc2858b2e81671e1c2d540af8aa2160c057863d0cfe457a057c583138e0ebc0578ab30dc62b843c38b4b083e5854b5692592906084410e85ed0d0a1a1c5a384b90dda02d4ab197ab0612231431588072f8102be2c1841f0165029e1f382b680f72a741bc8aae804f5e24045807b004e02bc6b080cb1459009e01381f700a501ee03d80a681171b94a18858c80f71b943ac845528625e2439f83350e021634121909900f603c405d808b00a5029e372875908aa50c4bc4873f264e163406f807b0176014c0458395255a3a52045d327066a0eac053857b04a22814b028365064613741b080cd27fe022c10d8535083e08f2053c63d1dda19fc25a84190c02558c86b8a0480f7009c6b08a2d003e1474300830d0a4e01ec77680a681bb4534240805303b61d8416a845501c64c9c31583ad05720b5c2c4870101ba45541e981e7186205640ca42b983e60ae42b682ce85af4264b6088e706ba233c2ed96ea85ab038c35e8481264e18ac0ed83ad0ad6160c27282cf8cc207cc15c8471251e2c7c55296fb15a5038e37280e2858f144c19e824283e72b5455396fb1655076e24081f307a612041d686e50e7e076c61882c723ce11fc3c1878716822acc5708b4b0da6089c4028313051a193c1bc88232ffe0ca43808242858f51a424083ad0dca2acc5978b05051a195423885b301c61cec3808b23168e441c45442b9959e2a84b7d8b0081d357dc07442af88f611a214fc56d00b50a6e0fb80ba852b0224b2542838ade1d1a12dd10f1471091e90e81fc848b0b1c9f7413995aa0de459540279c3e28b409c8026846f2b544588ae88433454caae8af0813f4944287850d08e2159439d865f00d622844288855013e4294279921e813f027c14b8295003105462b5845482930f349694147843a512a09ac66704b1048eb83906881d34f442dd40d782c247340a840bb815e2a5c05d88cb2152417403a8a9901ae3b1c54240d7815e2a5c03a8a990176232c82e80d72f8e16ea06bc0af152e01d454c80bb119641748c28122815f01d454c8a83003e02bc2dd80d715120f1485988df108604d40748a94826b01d40578a99150616ec2db8a85026a573453f413580ea2a6400f80d7151202bc2dd83c52166237c43288e121ee2a0c2db8a850cc25bec18991fb152a17c411f8375066a139437d8a8b06de14243798a8d02925b7c2ca917481af02bc2dd8a8300ea2a6406b85b71509035e25d8075153202bc2dd8661003e2a0c47888f5078a1da447090f7026a2a540a3817f03f229fc18991fb231e17c411f809b040608141ba837701ae0cd427286fb0f6a0dbc28987c10f3e29149ff8a8b0b1a4fa42a48f0e83f30a741d695ea828f04d454a8075153202bc2dd8661003e0f143b488dd224a238487b88070976573453f828d0626463c2728509151a49442b493a50c4a0ae209ac075153202bc2dd8661003e0f143b488df10862a0c074d069151502be0748a7f015e2a14541807515320f041d78ee108da2a52074c0af150a007c39f807515320a647a28a8d01d22a241cd8a8724a62a2a074c07515320a6418e80af028e19acb588a8515061cfc85988df102e03a4b9f83091c4e0bf4b3e8eb9043a1e1ca258a9481d302bc03a8a99028e08fc12d8a9312662a2a057c0af14fe0eb483e40af81d22a4403a8a9915061cfc4f493270d4a19ac057819d026a139454a8f25283d03a637181f9152a0f4408e932727e203a420441f995061b54204846b00ea2a6437583d113d24c9c9f88a9302fe03a45468659230a2ebc46f856b14f235d2091c9e9152502ee00f8d4725a22a0a03ac07502462a4c3c281f9152e02ec53f8653003e2a342b7874f11a221945458a951aae5f449bd41239516007c54681f9152e15bc05d8a7f0ca601d43a788d10a161cdc09196550da20862091ca8b03f22a5c05d8a7f0ca6007c546856f0e9e232c8ac88a908f211dc285856302460cac5414123824623c447a8019065a2a0a05dc075017608663c28a94817702ec11b88cb22b2007c333821904b108de0fc8a971a9e4cba10cc46b03f22a5c1ea83352d1a2a340bf856f0ac902ee0fc80bb0b760ecc3a0964b07be0e84962849c81772a14546801f077a07e454b856f11922a0a03ac1f90e820864339801f00ea11ec05d85031ed613ec2f384c91d8a48ea05dc1f9043201d42439443003e2a5c546856f151612ec53f8653113a234c465880721ee456445486350c5a22ec2fa85bb01760eec1744075803e07e454b8a8b151a01d454142358ade1b441cc42198b16510a0fcc6ff003e1e0c8f38a87151a2a2c9298879108607e40998a9520d22a0a0fcc01f0f06086454691e7150e199c3bb877928e6) (ReplayFast.packedGroup 6 0x16840478841107220b43fc88450f8e0924126826704c60b6c1728dcd1af6333468c810d08b62ff46db8d2f085a4ed425d94dd195100460568d65001236fc2d285a11b32099412487f3107600440648db2802336640568d6504ca16942d082490fe61efc0048dbf0ff6227c04c8dcd148a33bc3f580cb1a96038c2e085d9006a00c4016805100a6167c08b8b3b027e004408d8d2f03a2067208bc5d90b8200c4016803d0b4a168c2cf848102761e340ce8d2f27f6061c0c28c0e81c71764018802d00a605040a1811b0902067469740cb8b4a167c1a0822c8193168c2cf89e2815b0d846d6835707d2366204cc5a10b3e1c1413984530bfd023e2d1859f081d002664b80090a4a145c233813701923662004ca4519de325c2d285a11b66002404c835708ce02b46b285211b8606cc04782490fe61efc705811727fd02666d98009148a33bc2d285a11b32026406586af0d6e038c6b2836b04921fcc3df93e91a7234ba071c3610191032e6d98009192e04dc064c3e91b59026664b826504e609ac6b28dcd1a960d7c1b38098801305dc02985a30b3e04c428a93ff1b8606e424080ad1b32002412f806f04de103c6bd883b02d21f845f98dba801304c49ff80ad0902145428886bd0d961ad45228cef007a05dc02985a30b3e0324207883b105a1f1c9f48e0b1a5e00240e7879b01f23332064c5a5089211342208dbb1b9a36dc0798c1d09d235ec2ef8ccd1aca4ae416f87b91a5d02b624081b9148a33bc2d285a30b42167c1a983571b5a359404782490fe61fd43df883b0f6a4fa4705840f1a5e003403481cf2ae63332047c2631af615fc6e84053992e059c0b7816d02c233bc6df8d990862343a01cc2491ac90086029803901c616ec0a3808f0f4a008459c87890dd628e445788df0bda210cbd58ad68043038c2dd8147063a19ac01c81b90e820e8401083d927e246942c9973f0b1e0b8405686911126592c06485bf0eda0c2a010c08f01960084575408f81c616ec04787e31671023e58c80cb164a023c01c4147964a00e40658aa9028e2ce40cc87a51632023eb08808f11ba2beca158793045d066612d97f2828f038c2dd814715d60a8c554805301960f6415583a70f4a05fcbf988cb22b2066458c41a782e25ad20cccb2501c616ec2eb9446828f014c5548b250072032c1c383bf03160ed4455919111ae5fcc3d2803903720e1c0cf8b25031649247ae87851671038e01c83c301c62ce433080cb028e1e9436886eb2daa2aa40d788dd0f26237c4218b19164a5f9c9c2856b004608ba0a3c14715d61d0c0658ad70db20cd437d8199166223640d388dd0f26423c19f874d155219442b58f0103022bea0d3c03901c64bf459c419981962b5c36c80e31672198401c83c30c96579c3798b1881c7051c57595cf028e2baca3d83d51632032c3d286d100720f0c0dc8ad706f2066459293f124422bec0718aa908fe200c5984199807206e42c5414795ae066414b80cb00720f0c4fd8825102e5c04065864b0ca22cc457d81330f4a051c848419980722ce49248b24832b007c10080ba83070f54078908c82d74f4456d40e982fe0372069cb1310662d12067d7ad21ea447a065c053166d01f6368870300fa2344432884322fe17b406597ff0e0209dc211937b165d032e03e88d110861b448bf85ed0166492c58240b393ca2cba03ec83f265d008603a80390f4a1b441df8021164a48842dc8afb11961c4a010c6ef0e6e17b403e8b250a16008456b407d8b3e1684b9b8b3080eb02cc5908ae7002a2c8c3338075163e1e1409996c9163602ec3a588cb0b9e2c5a03ac0b316422b9c00a8b23123a1b4458c8b170ade4cbc46888cb102e210c03a86a30d56143c569837902d501d68ac856f00fa032c03a40b3802a2c8c57380b30b76034c58389c1017607dc58c40b3802a305c5914029844202ea00ac01500520f5c059402995ce02cc01486690e7e0f0400a83b108da0c543c38b1d08e60d1490e8ad30de244fc58d843d0306238432686db0b7647cc45792f9112502ce5908ae701662c6200ac015163d00a61c3873f0ec22b4c07485bb0cd6005458f878708aa11b41d78473082e5ac475988af0912186c44981fb04710056111819515ce00a41a286e50b060f0400a8ad280532c640ca8ae704462c5c381873908e21ecc05d80cf160e076c0148aa50b7619541488221163a168432c906d230906560d382230e06065458382af0b7600a60cc8029154906561118b190dd612ecb9188e111be47cc42186e50b0630cc552819515a616ecbd588f30bda492c58d96d72bda2c7211ec2210b75088e58c8b17164201fc573829b0446069e1a280cf034e2c1a111c56f0dd61b4496b817f20ea01fc57382bb0b765f1c46e81e58f260a0a0d3cb1703ca2c8488a91852f3a2c7433081a683cb2c5c58c856d08e2088c05d80dd02fe2ebc33081e484472c5c58c8487078e28e44dc88e1225e0d140678b1716320a7c0bf822301ba0a6a111d2510d4e2c1c3818ae7166a02ec0ed8aa50caa066414889a303cb16ec32c82211639076e5838319005216ea067cb17163215b423887610976197cb9180c700d613bc895858911ba05fc42a84c11642449406781bd0e7e1b9492880bb0a1207a409b81e480b7160c33484fb08f6280c1ae945280532c1c0a98ad30cd25bcc46e9125210a))) (q (ReplayFast.packedGroup 6 0x402c81484470076013c0308fbd00ce19b4a3e8839105a21146ed80bf0b9a17442fb84bb1f32018c0384067809e40a4805853f02ca111c01d8067108a21ac2aa85fb01fe1e42033c0611f7a111c01d8ddb017e17342e885ef0be612ec7cc931f00c754c407b8eba80c3111c01d810104e21e6c3c8931f1076211433685ef1bb5017e6ea8107020a03e480c8fbd1d76566cab184a305820dcc17694dc80a73f8c13282731f325d24814404386ae3e6201cc445089640441fc900a806b40a41ac85bf1baa0c0c16883230a260ce2008c47b0dce107c9258011005e1b0c29c96bb09f61844ab1830d2e9a174c85b402f8dce107c826909114b60e6a015c22916990046373841f209a4244b5d899f010a0afc85b400d84260b0c6c04009806a325c0048ccd001a02ac01a8009199a37246e881e10d1636b41f58d7a801b00d40048ccd09a23722004c5a30b4a0024687801119de0464021804f001a32a404a878d0f96019ca8a400d801a36cc01a845d192e12ac089802b087900460068db30a4e36fc01c8035001a36cc0048d0f0a5a370c0178ca90022165407f81b501ad00be0068db30a5a370c01c80350012343c2558f651a5e1654017806926cd00e601a800d1b66002401c8d0e808700d40068db30012343c01e806100c6017c67780110a4e36fc2968dc30b2a139c01cc53f1b9203ac6db4035801a36cc01a8dbf007200f402140399b92014c01c81d700ce00d46df8dbb001a36cc00f85970a3e370a033cdd10012343c6e481c31b5a06e4258405380a633bc03780671b8501be01a8dbf001a147c6d940678012343c08c8ccd038236ec08385972a69014e01a8dbf001a149c6d940399b7600246878d2f023e06ec0298ccd013600e2029c0091a1e34bc6dd810700de024c04b8ca90216019c02985972a89014e00680531b65019e00680671b6501be0048d0f0376047c02785a50b461e343e5804c80cf06a4029d5cb1b85010e2938cee807303f40068db30012343c0278039097612f494a8db6807316942d1925e806b36ec22781070b3200d46778dc9007a014c65480390012343c08c800f21d900e60048d0f037207040218ccd109a4e7401c84db1b6d014e0048d0f007a06c4047805303823334033806e80a706c40048d0f023200f402780530b4a168c10387df0f921e2c3d4809500ce3332047c0530fce010c103406f80a621cc2a940358012343c01a81bb038234bc66681731b91019e0068db30012343c29f95331b6d00d601a8dba8073168c2d0853f085d00d62cc80318006007a008c0090062343a006c00d0b46167c0088dcd089a103a008c00d0b46167c2078449002236ea018c1bb038234bc66695431b9100463428dd0801b01040048d0f108220e43fc91d1001a10fc037844b089211342208dbf1b7637346db80111af600e46778031021e044c6668ca9038223acad782db05be12ec6b29555006a159a01cc7c90012343c02785a50b46046404c878b0372070404984cd199900c62d285a102f6287c01c4011801a11346e684491b76112c6df882d0f8e0024687805301e605ec67780112781003641c87c910821fbc41680410012343c021800d01ea019c047400d815a33bc020882d001a36fc0048d0f009e014c64b8071006235ec137826304e209a46cc8d651b9a352c2df8359096500c60048d0f009e014c416804100e2097c0068dbf015a33bc0bd804310721f2442285a30b4205a46dd8031199a04344c48db7085a372425d9505011f01346974031801a36fc0568cef02f620f43d58839108a01040478db70062044465480952b7a148c0da8dc2811f168c2d0808e815b0104416804310721f2404cc0092a2a343a047c4bd0859010e0048d0f009e014c0dd81c1038634bc6668dad06c635ec082807104de098c6cc83511ac9003641687c70012343c64b800d19de046470593eb002232a42408dbb05c2166466681c1003d00362d080091a1e20e442280ad1b6e010441680431a5e1f248e8884111061fbc0278053011e02140bc8d9901323734033807104d609941378d4b1aca35ec10885df0ace22b416d82f11b5a33340e1891b001a0352056c53f1bb5019e2d2859f00ce041407f8d7b19521c5c43082ad0456352a047c839008642f46974051801e081a021c7c90012343c02980c4806320b442080091a1e013c02985a108b2262412f8071021235ec13c827f1aca05146a5402d850a010a008c1b1034a06cc6548d2f2786370a004c053001236fc0568d65002205d41a98dad005a36cc0188cef00a2097c13382631b9a35ec07680f3021a04446dd8ccd195216640d881c505ca10ca028c03119de00f40168db3002202b46b28051001236fc02985a50b4209243fc808f050203246bd80431b76113c083879c8087117408a8042819300441a983eb1b59023e2d285a1015a359412487f30fd600b46d9801102ea00246df859f1a963974156808f089e114c6dd8dcd01e60a246bd85eb056232a2047c5a50b4202b46b282490b3e004401887fb113e1fe4677803d005a36cc0ba805100a61e7407a81890bfa3732018c02d1b6600441ad834f192e0e7a016c01106a636b40ba80ad1aca00246df85a50b4616842cf844b005a33bc092840f10821fe412682e5199a37240ee815a805b00246df844b00220d4c6d68175015a359402985a50b46) (q (ReplayFast.packedGroup 6 0x2b7c2b7866f005e454cbf38ad2805f01640218ae080530164570801b230a2b6c22a91530dd65e7433085bb256a00a200dc8dd224a2b540178adf00362b3c78284710aca05fc82d8027875e0374013401b8036013a017c8dd0f262b5460a911515b200bc567405980b201843c2915280c3016456986ef0f062b7c010854b00be2b4456a856f046a3ea453a85ed2f9e2b6a02fc9c1006300c405d4059ad8e2df2029c70115a65f7456d4051847a2b6a021c5cd0c1205ac01cc3c50b75006e01c84fb28ae160c3728a0306ba5e141229563014a0ebc209801b054e010c01b404f88f61cfca2b85830cd25b04bc2845506ba5bac27080870f4501367cd8fc105be3af2024c487053d010e3a182c6808306ec02640398e7e432201ac6f5018500b619a81f4803f0a8406d401b8c8e1882009c3150251003e2ac855b0121000602f800f002648ec00f801b1e6e0004783917300b2034200fc01f204d004e0008dd50026409c01682e306aa375a016c013003601a2009c01300363cdc000814f1e0d004e007901f00363cdc0008f070232057c02790270a7e404409f87c3002655aca97806f2031004e00d8f3700023c1c08c90ed001e407c00d8f370a7e404481381b922e606ec0e184db1eba40140099266801f409c01680011e0e006c79b917301a20804007402d805a007e0008f0700363cdc01a801f0402034200fc01b1e6e0004783811921da007c0eb8dd6806b07b4018c1f7004100b60168107203100b60168f5d08c600c4000902700363cdc0dd80bb006a3f8c1f4900503c23aec0e38f06806b118c01680310002409c02f8f5d00363cdc783811902be05f40ae855d00161ca481480350226043c7338e291d7602e409f87bd0626474447d403584e2006c79b81bb01760004783811902be00f4027895701223e6414083eb1efa401410581e11d76026c07d82df0f6a16ec9e9878f00da40441f885e080633d740008f071baa00e40d6402d800201648139543003645cc0008f070036034479b4017964215bc1bf401385ea0bfc016800a8003409c000901f02f6149c291900b204a004c2cb9019002e11342209029112a404200bc001203e05ec0248523204a004c2cb90190226118c048825f0a4e402c02090270086006c79b8161009e1e7c03887b5105a005c24381c9081640441f89586802f000480f8523204a004c2cb901908c6409c021804900363cdcacd8f65291a3aec1308f5c80270144018400180a2409c02180490a8e0004805852d204a005c2ca8013003e00d42c3844f14924062028c049204e006c79b8dd5037645cc1aa8f5c806b006c79b801f09ce161c29f92952021004e0248035002640a201ac27104da099c7de8f7d1f320b2c31140138002402c029852d204a1654024801b08c211f404240018a8e409c021804900363cdc0b084050896004c7de8111000200d47f1817900a209f40b19011247614fc1f9936724ba3d7424393b080a340a413682671efa33147cc4043820e03e480c8ebb09a2010a01ac04902223754139826b04ca40a47be8f9905960844179849280270414000826f006a3f8a000c5470092409c00d8f3702c2013c6ea952f0f9e004c2ca923b204a4f0c7ae8001023e06ec22b95512021004e00d8f3702c2013ca9787e50082004c0289011037217948b9403584e209a41318f7d1f3200d493740498092146c297806100160fb47f18dd5068e3d22030c0490a46019c91d901f0a5a402c2258e6701fe409c00d8f3702c2013c08a80610a7e404426584570d1210d40d1850720520fc47f1848704e62faa030ce6700c23d7404b801b1e6e06ec08f8257029a1f2c3eb818f070e01d2030c0490a46019c91d852d2016407c7339027003605cc75d9173011e006c79b84830b160764802919907d656cc7de90110d120182047c01b1e6e132c3f684bb099656bc5eb901080cf409c00d806702e602160108069a2e6003a033c25700410126812848b00d255948129027003637540bd85270a52146480580670b2e406402481b90b2245ca024d0250b2e40642318e670932122c00d8f3700923d7408f8097084e1eac3d3883d0faa07240c8901101b22eca024c4631baa550c75d82c50f5620f40e49011199656cc37c804927963d241a5923680df03ac8054069a03e165401040678916008200dc01b204d017e07f805f1ccd010e6ea810501fe03e47de8e671d76566ca6e84a305d900e600081aa805b098c7cc401b80ce01a4037808f203e48ec2ca902500720264b0d83531eba4014042809302ea05bc75d83eb1f7a00b4079900b2052010404a81cb0f6a006c02140998132077c65740998132019c05d409983ee01ba047c06f00ce023c0ee829a811f563c7ae80691d7606f404c9011011e3c1c01e816701560d4c80283eb1f7a057480c8443294a1ed473283572052006c7cc40abab1e3d7475d81bd00ce211c80281df017502666ea8bf90dc2026437d86e102ee3754191871b195d026622c87290e2a0d5c6d18466812b0b94021409383ba02ea047c1771baa0edc802884706b61412042c1bf0109014e7f1826b00a63df2042c353200901be033802080d3041c07f80f92032399c9d38eba80cf29146eb82e303a639ea01cc44b08a6111401c900b2052404481384a9042e1784344971080c7047c02781bb020e5792030c1650a7e) (ReplayFast.packedGroup 6 0x234c3298583077200240088b3d07aa577483e906900b20a2c2dd88b71619018e0088583077200ac030c6e103060472015c5830772006c00880290ad62acc01588d3100e00043c4942b168257dc79d405993824fc423f8b1a80a700442c180531692160c0148b4d09363e02029c58300522d34010856b00622c844e08b132ef221e442190690035004601480210b0615ac0088b4d00ea014c5a486ef0a9607dc05d89c116265de47d48a7510f22d1421188432eda5acc59f85ed0da645fa029c583002200a45a686e100a6016458987410f0a0fdc03b40598b0600440298029169a12ec2c5916a80a700a42c18011169a1bdc03a8ab10e7615ac4e08b1308ea5de443d942b0f0a2cfc86797c90b7500460298011004215ac030865300ea019c368932f0dde08d42a5805911a2232c054891310ca210c8ac845122ea1c2ca50816106f6018a033c075004221bc588406180a600440108aaf1546017e55280598da208d4a2085ed2496326a029c011005200842c1807500a62acc58a865310dd00e6a20807480230044010802915ea270414d40118ad600a400880390042016405d89c1169601f459140598522062c85a854f072244bc34e88d525b900e602f8ab2802300a42b58011193600e45598a9f1382063405d40398052160c01c8af500a70ed4021c785000100e62b580210052004401c86d725ba232c8ac90a90a9e02ec4e0894f0662006a01ccb4115da270414880bb031642d4b61402980721b8401480230ad6010c5748aa7023a2c5c07886f321b2197cb4f8b088087010c01c80210052014ca158c9b23c22c1c6208b0c80a700e437080588087010c2dd80390052008c2b58a9f0d36014a021c021007200a4011856b00862a7c32991e100a72b940088aed0dae486c03a4043807200a415186e10ad6047465180512d3e2c1a01cc029004600842b580390ca6014c2dd804323c2018457882af1621018637586d12fce4b5c0bf932700e9010e02985bb15d22cac19a83d10dd61b4496e88d11196210c82e96070085014e330806100a62caa030c66100c21a5c86c40618cc2014c90d8b1e80a71b4453d979c80732a9c55797e7154900a62c1802315e600a42c1802315e62cb42b580390b76014c5a486e116425ea45898059823a03c4b4f40538cc2160c59680210ad62c84027c6eb137221a42858025251e152c23c854302c2047c474818f26de1f6201cc58300462bcc01c80298b062cb42b582af04762c4a011c0210b06008c5968ab10ad60f0433788dd210a577c00d4023804615ac014804e80a31bcc28592a111961d3c30f8625251d013e5538b0901622274465905d0d9e02ec1108043a30a2ca2011c56b194602dc553401b80420104566805915c22b5400d8ad108ea197c39c8043009e454c3759723004623741458633052e0a442dd8a9d063a0f040288f052492020405d83890abe0f74459973f28021b4c11f8adb15b250a4460405180b22b8456a801b00a22b42027c04f00822b3402c8ae115aa006c56884751206241c22a83b108da0ebc2b5858315b63d141569189159e168404f40438042013c0208acd00b22b8456a801b15a211d4313802322a611541d8856b15b60f047a285610de21aacae24023804201645708ad500362b44b9188dd224a008c0218ace8047006c568805915c25c8c46e908511be210c43288e11132010456686eb009e2b542c19457075e0f041c5869d00462b640298ad322fe4dec2ea85ed084609dc56d404f80822b3402c8ae1009e2b52020c0610082454c033973d15bd019e00d8ad115aa0164570802101822b4a020cad315aa016457086eb00362b44bdd88dd224a01042dd84752cf2511a030c05915c22b5400d8ad1159e01848a986eb2f762374569912524a60082030cad300362b3c56a8ad108ea0164570865f22564a3c0a88ade80832b5400d8ad100b22b84020805188ea197c9478ad28083010456f8ad50ade0082020c05915c22b5400d8ad108ea0f14859804111ba15ac8929789153a033c05d80dd02fe511c569404180b22b841e2801b15a22b5403590b321ee23748928ec302fe03740fc80bb223e2a72017c7cd0081006e0178acd15aa2b4c02c8ae1003615ac02885bb00c22b7c2c18acf08e24a3c32c853d15b501860178acd00361d14157858480a301645708ad515a6142c00d856b0de64a844658661251e18942388acf0b061d3c56f402f80b22b8456a8021005e013e03f8ade805f00bc5678583003500be00d856b15aa01645708ad30a165bc405d8471251e198432c80508023181c008401b80361cfc56f8743159a2b5402c8ae1005301fc010401b803600a456f802f09f60e6c1229456805f0164570802915be008456a801b159e00bc4058acd1e8a010e9298ad2805f2b54567847100423c1402c8ae100522b7c22a91530dd6006c56c864d005e4c844dc92b311ba44bc0bf908524a24c043558acd0292040c05d83190b7500be02c8ae1077600bc2dd83cb205e2b32017c3a10532469418e916906e6136426b959b21de3892014c02100b22b8456a801b00522b3c987911524160eec8c2876315b619842dd83a10532469418e916906e6136426b959b1c4a5b14877402980422b542b7801b0cd213ec23d96c12f0a13dc20286910bda2f7c6a08ad88037008456a805915c2006c8c28adb0052)))) (q (q (ReplayFast.packedGroup 6 0xac0cf8481008606e416d82ad00ee0be40f58a4500d72894279806a80ef00ac00286dd0e7e01da042c02b0132001436e873f0b1219dc03bc6fb096d014e01583ad033e0a6404c873f00a6162424281d92bdd014e1d6802b033e0f74658403d965e16dc574402b8132027c04b802100560eec01e858d00a602141c080750de61d9c46e9125210a025403b9253046d021604c803d0b120c540024053807a00ac04b809f000a11b4002878701320eb457a805323ce2c12029c0990b1a2c8c597802124a621fc8c8955d012900f604f8005014a51c413a856b012e00f40108a131b160214156809b1e2a3da4038820527d21f0c3d6950b063612b4acd8cb48057025c0108099007a001436e8e6900a602940158a132072043c72480bb0df6079c395872f2426058a029ce69012e008401e8099000a1cfc2c68589015207740528d8b015616ec032820f099e131c26480531b7102ae04c85890b1a07c400240a9813216242c68e69012e008401e80051456125c2dd80650f0e083a052c7870009021600286dd0e7e11543c38084813f025c00d403d800a1e1c01e407780ee2c12037c06f07d20fb47d640778b6e2b8a01ec099007a162425d809700ee0014a3882750a4600842ad8559013e08140d081b9001636e41f68d6f03c23d3c75a87b127d1027e002947104ea14542ac8099007a162403b86dd0e7e039c1a3846701c2078a01ec09700360014a3882750a46362c01086dd0e7e3da478a8167040a00f404d87151cca414428a851f27d2090c82087bf089a30dc1a68fa0813739541648e2e80ef025c00280990dba1cfc05d858d00ee37ba04cc0050f02091c002916b0f025b1c2c5408d807e2caa002c005011a0eb43c19472811b026c002c097011a05fc01f80970042001458f8b2b1dfa2d2c01283bb078240bc578408d812e00840028099011a16341c08075003600545958b0115e204845a5408d8132023404dc09700ea0084002801b002a2cac5808af124a621fc8c8955d182e16ea04cc005012e01c41c080750042006c00a8b2b16022bc4929887f1e8a46445a5955d2ced00160028097890201c2002c005007f005400d4005800a27dc5a540058e7e001458884070b765f1c46e908507f60862002c15300422cac58f850b2f52491c2b588df2f12006c57889d707822cf4002976d168500ee10182050d561a742a185410e16025c1f6803f00760ad447c40978d3a0ccc8bf870b029607fc3e7409587ba16ea049cb15168e10a45914091980210dc61d407782ee01da047c46d15e100de61880370755022ea3482ad07ad021e2d086591345021637d825c802b0054bd28070803f1954159401580e2120404286d506f2021c00a8b1707a640bc55280dd2df6065c2dd8409003e172c12a80e4803f1204010866b002a10240cb817f07a640bc583865f018e3c342b685ed068a492c066813d003d021e038848100420214375854b20d23b8c45e905d10c65bccb919321230a16ec1dd808716122b94587850b043d021e0388481004202143759069117a4174b7985bb04422ca44778209083a2bfa042c071090200845978085160a08245914085815e479a040c6ef0a161ff203fc3af000101ee19587c480ef1bec26e4073878226949c8407180d200c2031c475085227b4a23404d80c60132037cfdb07d63e8a036d43d233e1a3a035ceb11cfa0d0474e406983da0652033c0110b09018e3228ea105ba3aa201bc2a9006d01863c4800080bf0f0454f405b900a2d0202cc3b30001014e1ab83050b3a16ea021c481003500ae74a81e90175009e0138ab3005200447288ab100562a8c0218133155e017c010402b8cce1d0484c96c100561dcc27e84930f0a00841868f710ade3f42021c029154600440138ab31ca22ac44fc86d719360084a208aa4804f009c4fc942b24965db455785ed155a196400d807b1e71009e0088029004e115455880210dae51b45524027955e16bc0088027154619a4bc290992d82239c202841300862a7c4e792e115621cfca2b835d06fa5bac09583c10bda26ac9bc812f0115010e008802715465e1420c8413080a239cb60866908f62abc37585af0e861024128802b06fa124c2dd82a701e213f40438661006e1d8cb75833d11c217b430e85db23e6090c30a86e50c962ac2013c0430042197c557802900225e7446e8793182a2ac40139456808705fc32f802908ea2abcbce88dd224a511c552402b8bce5b02014caa7002200ac23d84fb2d82457c05a8b2700522cbc0218b2b08aa2cb436b92a72cb2232c2dd905d21520abc7638ae880871c0c553802b09f6004423d915f164e193c0218ae903e60abc2dd40438da64b841e08b2d00e6515c8f9805a805700445848029165e010c596845500422cacb91802b11bd010e5848029165e2a9c00d908f119641749238b16805300447288b2d162e00845538745077200043c28b2b0da25fcc377854b11a2210c09c870a802300445538583165a00840148b2b0ad61b4496e88d10057210c00d9069162d00a60088029165e160c1dc80428023014c00885830ad6006c36c83b9005601643a688d11086018400d8021155e41a4552405980a615ac00d92df11a6201c01585830772004401080630b7607dcafb80bb00b20f6c64680de80c7199c0d340598042014c015856b00364b7c468884300c6) (q (ReplayFast.packedGroup 6 0x854aec84ff0a020dc4073800f0d71019600d80530f0a008c2dd83bd2bc62324415865111ba019489f942b15fd019641f802080730084032803900f616ec41f88c880f7085452495d880730eec1de803880cb01ec1dd83cb007316ec10a95d909561272011c02100fa2bd401189c100e1008e03e8af500460194578808500721b5c04140858046192c041c13315d900e6572802300722ba2032cae515d201f457a802300ca01d203ec02300fa2b8c2bc808315d2232c2389159115201d2041c02300fa2b8c2bc924d0db2006a03ecae90046020c57686d700f9020ea158af100461b44574807da8da01d203dc82b11ba4ddc8c3908a805f2c7c24087a516da00bc0418bc300f6302c844808480f7020c5e1808700f601f446e408396da022446590a90792302c82e92fd010631b2044c02f1d2e454a043c6ff01124bb2042c29518d901f63c99125005e0a0c62a407b96da31b48c292fd18ce27a45e14079a24a0792036c57d005300a4022406ba49e423c013405980b20082033c6eb11a2237c951955a80cb15bc285918110f2219411a937b0baa0e3a030c2910ca6029c47f405b844e0a44aef88ff07ce488a02cc01300fa2d2a014c0210ade00a2002c00500cd015e002806080a7001402c404f800a034a024c00503350116002881c80830014b46403f800a2e6a01ec005176500ee0028944806f00143c44033800a0ed2018c005169100be0028c6a805b0014596402b800a2ac2012c0051641008e0028af2803f00145a24019800a2c4a00bc005160500560028948802700145a64011800a2cfa006c0050765002e00283b8800f00146268016800b025c0058007000a2a92005c00b00360054003808b163d002e00580071645002e00d80150042001c00280751232247458b8b1f070e0ec422a8b1d002246141a288e111ba1954043912505260a3c92880490a1a143c0fb8018800f0034005806b000d0036010829b0f0e1e0c01f800b000e2d2c1e283c10b762bc400681ef222217b40e6400b800e002c00987870d0e00fc006cb4b001a02f2009c7830017001c002800b0cd6199433486672b6216ec2c4843b078a024c821400b800e0eecae4800b0d1a0014009807f000e010400a800c80271b7437d872b02ba462a006cb2b1696142c1e285bb27a210249938b4308d605fc43b91848017001c1dd800b001a16ec1e295c900ca2d2c00a8040801b002c344800500fe001c1dd8041081200542358b2b0a16003494594450ad62d0c2b0912f11c6265cae48b4a801b00140208015155e0a8c39f8b3d00da089c7c295c9264e580c2c4858d032e04b2005c5ed000e0eec00283b105561864308800d0082007c2dd83210812004c02285892086024c1e3800b0175007e1e2805b1565004e19081fc801b001403f400b8dba00b2003c021000a1cfc0118013154e007c59786f30ece23943cb80252072162433480070a8e152c595846d23ce5bf4005831107de0dd410786890e65002e334868f062e56ac00683a2800f007c0118025207216243349033000e002c3478e650449001e01280230042004c00f8b2f2066001481c85890cd21bcc3b388e30f2a238487b8aa70e7e080c01585bb00f219848fd8455076215ac29d8b290b3639ac120851f000e40aa015c311003e004c59786f30ece23943cb831f06420fbc00780130271009600987870119007e011802a802700fc00f8013070e008c01585ab16961d9c46e9085005d007e00983870079004e009801b000a00541d7808e802700840118041002a004c12584550b562d2c4dc8767225e238492988071602007c2dd866b08120a8c0b8846b28fe0eaa00fc0050082005422a8aaf04962d2c2d580212bee236c8298b3d00e208fc1ba86e30836105419a836902b2055c86b80372aa63caa009c041002a008c2b580250eaa00c481c856b0a1600840bf856310f62714011801328d210243aa8021169616242c689df098e38d42ad820e802700142dd946915662d2c2c4828d0762004c5a3801f160900c62b580250046453ca3482d50b1900960208015004657e42368b4b004a05fc80080dd0b1900ae3c1970e804701c40158021006226e48979253000a0f4c0118027051a0252013c027154100be002801b002a26da011c02308aa00bc01f8af0805f00ac379876711ba42144fd801a80470014011802f070e01fa017c0230062008401589b9225e142c2b585610c5a11acbbc802500e2494c002873f01d22b8c572804f15e25df47b5866907620a1c1758033064d008e0158021006226e489792530de601c42b580252ef2142c011886922ea015c2a084430042081427a802f10b9008e0bf8761004200142a580dd0f0e02440118af0806301c4002802b00421bcc3b388e100a62cac2a580310b76237c4218865100e06e41e98ae900764e4a018c3dd006100ae0158053007e2d2a03cc0050141014e01e83d300e100f62368005075d00ae1f08070800b00143c38053005605fc04c800528e209d40cf856b0086120403a85bb007a5c5c032850b00f62bd2029c08507ba0214029802b000a1b7439f819f25764c74246819d00f2028c17b92f4810b02ac18e80a500ef40e4035c3eb0015014e002846d05b600ac156873f075a067c0dc80430902014c16682c9010a01dc0ea82f70922049c0354077875a014c04282c9059a) (ReplayFast.packedGroup 5 0xa7488c817f008606e4026823f00be012c027805504b211ac02c80538cc21d8c46f88dd10864494a23802d165624844928139078a014c0208a010f5e419c31880618a9a5a5202ac02f004a2c8c58b83c500221b541bc86610be216b478681050b4d013e2d586570cd21994027802f004a2c8c58b8b07078a004436a8054809f013c5a58b2f00262d1c91a8fbb160a42445a0404f8ec6238446e8899224a1e4c0278041067e1894a238b0916520f14499405f853a44640cb83d32c060c74335829d03264bccacd82d2809b455414e9119032e0cd410d83d30e86017cb9f812d0096013419280ef006e3e8481c82e51d910136b9f82d329ba013202fc335053a086c88c8197053a1d0c096858880bb41f4025405b80b601a4004405b8902002202ac3790dd618c432f8ef5020a3c342d6850b0b4d014e834884300cd003e37f800e80831b4436c9152802315bc008403387aa0cd402040278cb6018a011c56f0aee008200fd09104620604715401d8dfe5f7a008c0791941003e37d8036801b002c0004009802200b4006802300120044007803100361b5419580210e7a020403a40118042003c00f87410022003433381f701760f8400e973f05320c741d095d9093a093c0378371094e43f44e9401f801a015a00ec3e10b760aac011807100ea00741de88c9003500760dc8023077a15bc5958921124a027400d4011804e004400e801e804f00cc013401180660044013c057001f1bec007401180fe1dbc00e8010803f008c2dd83bd00660084002806d1ffd007603f8785006600841ef800500da3ffc1f58d2b1f6e1a2c68b89d28023003c2dd8023077a0044018802b062647f400d40118b76008c1de80110ca60072008c5bb00460ef4008801dabc6006a008c651004d003e01180530f0a0084007801d0b76006c1de88b12322235c01c801300561e640398011003e1b7c2e240398db201aa00ec053001e1e14011880f003a006c19586d90072011c10e805b15662ab402f805480b7423c46988d11196201c40b90a900c2577a01cc6d909a6234c46888cb100e205c854802300722acc4fc8aad00be41fa01cd39100b62d0200ec80f002600ac00f80730035003e02987850046003c009801b001a00748fa8611005a492405d85b70b760c6403d401d80a6008c007800d0f0a004c016801b249202ec2db8038801f003401180530f0a006c195800f004200742de80bb2dde017200ec01b107e2d040fb864b0176007401cd6ef0b75003e0118047043a006c00782ef101e08fc2dd8297077a3774af1882b0c3e20341f682e6801f014c006801b046618448fa8785004600e433480650532))) (q (q (ReplayFast.packedGroup 4 0x4584802300a1001600080c1248e23743c98a630e962be4a158b26800301c400080090016003c00e86ff07b6126c014800520ca3ffc019833500ba41f40eb81d309860db420183eb04a64d941938fb6801f002c00d8ab30ca6002401080570072234c403800f1682011c10e827b00b9003e4698807001257dc02e400180361b640048003053a126c59180010042007c0078b47002a23b2007c0090006126c010829d003e2c54007833507a62cbc41f850b006a4b4200fc0090e860e6c0598b04802b00245918003162a4a548fa8b410c965104597400180020024001849b16460a7419a91190df60f4c597817f1dbe00545a3801f0342009c2f68155243a2c54011820c804f1a548c684ed004e2c5200fc6191e81005647688a728d6115c024400d80b60034001c071066a0a7424083d3008644640bf8015000604d400e86ff08d6074c1b690c3003e00bc0128b17000e1b54886401f803e00b401881b7288d007e020801f165600fc9219446803f41a409188bf0f2601e4835932f164e2be42b5801e802b12041e9829d2206012c164911902fe065c00a85bb234a4cf401b8076802b12042d580430372015402c866100a6189400a804128c90056330876311be210c01d8031002a0f1483486d506f228043d7906700c217c2025c4810b56) (ReplayFast.packedGroup 3 0x41a423a88bf224a51fc01940038012000400180052b9e004a002c007000200b43b08005053a1d0c01e839b0b11001e000802d053a000c3a1916b00260034010803d000e0e6c379801908ea5eec46e9125288e05fc1ff8070801b0004001916b002600160108025053a1d0c00097a9003213ac1cd846b002e4a3c5e68661078e16ecb098194800301c400080050ec200dc0064005800a00040108b17002201e41e288dd0b7646144078b1c800b008400a80050052003c00086f30012014455390d90cc2196415e401580120a7400080210e86001400784eb0736584c23580450b76198488b928f11ba2be43c98a62801f)) (q (ReplayFast.packedGroup 1 0x7dc0ca40018012000401280050006002c02b805d00020014009800300561bec19a83d30bf100160008021005a016c00d80710936270401280310032) (ReplayFast.packedGroup 0 0x4b80210002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43854 : (runProg 6 (evenMask 217) (s43854,get4 s43854 0) p43854).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [1, 2] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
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
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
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
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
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
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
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
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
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
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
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
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h30 h32 h47 h64 h78 h90 h91 h96 h106 h107 h109 h112 h118 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s43854 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3527,(R (R Z7738 u30 30) u47 47),(R u1 Z4 1)⟩,⟨(R u32 (R u16 Z774 16) 32),(R Z4526 u112 112),(R u32 (R u16 Z774 16) 32),(R u32 (R u16 Z774 16) 32)⟩,⟨(R u65 Z1703 65),Z5529,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2691 u56 56),Z6658,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u68 Z166 68),Z3745,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u68 Z1010 68),(R Z4734 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1909 117),(R Z5841 u112 112),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 Z2894 120),Z6901,(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R u4 Z346 4),(R Z3984 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1174,(R Z4846 u78 78),Z1174,Z1174⟩,⟨(R u120 Z2066 120),(R Z6158 u47 47),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7133 u30 30),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z602,(R Z4154 u107 107),Z602,Z602⟩,⟨(R u91 Z1429 91),Z5050,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2373 u42 42),Z6457,(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨Z3291,(R Z7545 u64 64),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3589,(R (R Z7763 u30 30) u47 47),(R u65 Z23 65)⟩,⟨Z875,(R Z4612 u107 107),Z875,Z875⟩,⟨Z1761,(R Z5656 u112 112),Z1761,Z1761⟩,⟨(R u53 Z2722 53),Z6713,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3800,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u117 Z1062 117),(R Z4756 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1952,Z5974,Z1952,Z1952⟩,⟨(R u57 Z2920 57),(R Z6968 u47 47),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4017 u78 78) u109 109),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u120 Z1218 120),(R (R Z4874 u78 78) u107 107),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u106 Z2174 106),(R Z6224 u47 47),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z3094,(R Z7185 u47 47),Z3094,Z3094⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4228 u112 112),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1487,(R Z5173 u112 112),Z1487,Z1487⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6510,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3355,(R (R Z7631 u47 47) u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3639,(R (R Z7816 u47 47) u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨Z924,(R Z4653 u112 112),Z924,Z924⟩,⟨(R u4 Z1822 4),(R Z5730 u109 109),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2747 117),(R Z6776 u47 47),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z264,Z3860,Z264,Z264⟩,⟨Z1105,(R (R Z4777 u78 78) u112 112),Z1105,Z1105⟩,⟨(R Z2001 u47 47),Z6034,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u121 Z2939 121),(R Z7015 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4039 u78 78),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1302,(R Z4893 u78 78),Z1302,Z1302⟩,⟨(R Z2210 u47 47),Z6286,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7319 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u16 Z710 16),(R Z4291 u90 90),(R u16 Z710 16),(R u16 Z710 16)⟩,⟨(R u32 Z1557 32),(R Z5280 u107 107),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2602,(R Z6550 u30 30),Z2602,Z2602⟩,⟨Z3415,(R Z7657 u47 47),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3696,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u4 Z973 4),Z4686,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1860 68),(R (R Z5801 u107 107) u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2821 53),(R Z6844 u30 30),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z316,Z3884,Z316,Z316⟩,⟨Z1137,(R (R Z4798 u78 78) u90 90),Z1137,Z1137⟩,⟨Z2024,(R Z6100 u64 64),Z2024,Z2024⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7087,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R Z4090 u109 109),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨(R u91 Z1384 91),(R Z4995 u112 112),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2316 u47 47),Z6402,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3211,(R Z7369 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z751,Z4410,Z751,Z751⟩,⟨(R u91 Z1598 91),(R (R Z5366 u90 90) u112 112),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2658,Z6594,Z2658,Z2658⟩,⟨Z3470,(R (R Z7694 u30 30) u47 47),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3534,(R (R Z7745 u30 30) u47 47),(R u1 Z9 1)⟩,⟨Z811,Z4542,Z811,Z811⟩,⟨Z1724,(R (R Z5552 u107 107) u112 112),Z1724,Z1724⟩,⟨(R u120 Z2697 120),Z6674,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u68 Z170 68),Z3761,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u68 Z1016 68),(R Z4740 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1925,(R Z5846 u112 112),Z1925,Z1925⟩,⟨(R u120 Z2904 120),(R Z6914 u47 47),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z3988 u78 78) u90 90),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1178,(R (R Z4851 u78 78) u109 109),Z1178,Z1178⟩,⟨Z2083,Z6178,Z2083,Z2083⟩,⟨(R Z3074 u64 64),Z7141,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z609,Z4170,Z609,Z609⟩,⟨Z1464,(R Z5087 u90 90),Z1464,Z1464⟩,⟨(R (R (R Z2448 u107 107) u109 109) u112 112),Z6474,(R (R (R Z2448 u107 107) u109 109) u112 112),(R (R (R Z2448 u107 107) u109 109) u112 112)⟩,⟨(R (R Z3313 u96 96) u112 112),(R Z7568 u30 30),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3595,(R (R Z7768 u30 30) u64 64),(R u65 Z27 65)⟩,⟨Z885,(R (R Z4624 u109 109) u112 112),Z885,Z885⟩,⟨Z1782,(R Z5684 u109 109),Z1782,Z1782⟩,⟨(R u53 Z2726 53),(R Z6730 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3808,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u117 Z1069 117),(R (R Z4761 u78 78) u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1961,(R Z5989 u30 30),Z1961,Z1961⟩,⟨(R u57 Z2927 57),(R Z6979 u47 47),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4021 u78 78) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1235,(R (R Z4878 u78 78) u109 109),Z1235,Z1235⟩,⟨(R u106 Z2178 106),Z6242,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3098,(R Z7228 u30 30),Z3098,Z3098⟩⟩,⟨⟨(R u16 Z656 16),Z4242,(R u16 Z656 16),(R u16 Z656 16)⟩,⟨Z1498,Z5182,Z1498,Z1498⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6526,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3373,Z7641,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3645,(R (R Z7841 u47 47) u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z941 u27 27),(R Z4662 u112 112),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1831 4),(R Z5736 u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R (R u117 Z2752 117) u118 118),(R Z6803 u47 47),(R (R u117 Z2752 117) u118 118),(R (R u117 Z2752 117) u118 118)⟩⟩,⟨⟨Z277,Z3868,Z277,Z277⟩,⟨Z1113,(R Z4782 u78 78),Z1113,Z1113⟩,⟨Z2007,Z6054,Z2007,Z2007⟩,⟨(R u121 Z2943 121),(R (R Z7035 u47 47) u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z493,(R Z4043 u78 78),Z493,Z493⟩,⟨(R Z1314 u30 30),(R Z4901 u78 78),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2247,Z6358,Z2247,Z2247⟩,⟨(R Z3179 u64 64),(R Z7343 u30 30),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z717,(R Z4306 u90 90),Z717,Z717⟩,⟨Z1567,(R Z5292 u112 112),Z1567,Z1567⟩,⟨Z2610,(R (R Z6557 u30 30) u47 47),Z2610,Z2610⟩,⟨Z3422,(R Z7670 u47 47),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3722,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u4 Z982 4),Z4692,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1865,(R Z5809 u107 107),Z1865,Z1865⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6852,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨Z327,(R Z3939 u107 107),Z327,Z327⟩,⟨Z1153,(R (R Z4818 u78 78) u109 109),Z1153,Z1153⟩,⟨Z2028,Z6118,Z2028,Z2028⟩,⟨Z2999,(R Z7108 u30 30),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z560 4),(R Z4096 u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1388 91),Z5011,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2321 u47 47),Z6418,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R Z7396 u47 47) u64 64),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R Z755 u80 80),(R Z4478 u107 107),(R Z755 u80 80),(R Z755 u80 80)⟩,⟨(R u32 (R u16 Z1612 16) 32),(R (R Z5385 u90 90) u107 107),(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,⟨Z2662,Z6610,Z2662,Z2662⟩,⟨Z3488,(R Z7704 u64 64),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3550,(R (R Z7753 u30 30) u64 64),(R u1 Z14 1)⟩,⟨(R u65 Z840 65),(R (R Z4590 u107 107) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1738 u42 42),(R Z5564 u109 109),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u120 Z2703 120),(R Z6690 u47 47),(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u68 Z174 68),Z3776,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u53 Z1032 53),(R Z4745 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1933,Z5856,Z1933,Z1933⟩,⟨(R u120 (R Z2908 u118 118) 120),(R Z6922 u30 30),(R u120 (R Z2908 u118 118) 120),(R u120 (R Z2908 u118 118) 120)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4004 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1182,(R Z4856 u78 78),Z1182,Z1182⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6194 u30 30),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3085,(R Z7167 u47 47),Z3085,Z3085⟩⟩,⟨⟨Z621,Z4188,Z621,Z621⟩,⟨(R Z1472 u30 30),Z5137,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2452 u107 107) u112 112),(R Z6489 u64 64),(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,⟨Z3323,Z7583,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3615,(R Z7788 u47 47),(R u65 Z31 65)⟩,⟨Z897,(R Z4638 u109 109),Z897,Z897⟩,⟨Z1790,(R Z5690 u112 112),Z1790,Z1790⟩,⟨(R u53 Z2731 53),Z6739,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3833,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1088,(R Z4766 u78 78),Z1088,Z1088⟩,⟨(R Z1971 u118 118),Z6002,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z2931 121),(R Z6989 u47 47),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4025 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1253 57),(R (R Z4883 u78 78) u112 112),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u106 Z2182 106),(R Z6254 u30 30),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3102,(R Z7248 u30 30),Z3102,Z3102⟩⟩,⟨⟨(R u16 Z663 16),(R Z4258 u90 90),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R Z5201 u90 90) u112 112),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2573,(R Z6536 u30 30),Z2573,Z2573⟩,⟨Z3382,(R Z7645 u30 30),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3675,(R (R Z7852 u47 47) u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨Z950,(R Z4669 u112 112),Z950,Z950⟩,⟨(R u4 Z1837 4),(R (R (R Z5789 u107 107) u109 109) u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2761 53),Z6820,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z290,Z3876,Z290,Z290⟩,⟨(R Z1124 u118 118),(R (R Z4788 u78 78) u90 90),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2012,Z6070,Z2012,Z2012⟩,⟨(R u57 Z2947 57),(R Z7050 u47 47),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z518 u27 27),(R Z4048 u78 78),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u91 Z1372 91),Z4920,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2261,Z6370,Z2261,Z2261⟩,⟨(R Z3183 u30 30),(R Z7353 u30 30),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z743,Z4378,Z743,Z743⟩,⟨(R u91 Z1590 91),(R Z5297 u112 112),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2623,(R (R Z6565 u30 30) u64 64),Z2623,Z2623⟩,⟨Z3428,Z7678,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3729,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u4 Z989 4),Z4708,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1879 53),(R (R Z5818 u109 109) u112 112),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2845 117),Z6876,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z332,(R Z3973 u78 78),Z332,Z332⟩,⟨Z1161,(R Z4823 u78 78),Z1161,Z1161⟩,⟨Z2035,(R Z6130 u30 30),Z2035,Z2035⟩,⟨(R u57 Z3010 57),(R Z7118 u30 30),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4114,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1392 91),(R Z5034 u109 109),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2352,Z6434,Z2352,Z2352⟩,⟨Z3245,Z7503,Z3245,Z3245⟩⟩,⟨⟨(R u32 (R u16 Z764 16) 32),(R Z4488 u112 112),(R u32 (R u16 Z764 16) 32),(R u32 (R u16 Z764 16) 32)⟩,⟨Z1659,(R (R Z5398 u90 90) u112 112),Z1659,Z1659⟩,⟨Z2669,(R Z6626 u64 64),Z2669,Z2669⟩,⟨Z3498,Z7725,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3568,(R (R Z7758 u30 30) u64 64),(R u1 Z18 1)⟩,⟨(R u65 Z851 65),(R Z4600 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u106 Z1749 106),(R Z5570 u112 112),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u120 Z2709 120),(R Z6702 u47 47),(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u1 Z181 1),Z3789,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u117 Z1053 117),(R Z4750 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1942,Z5954,Z1942,Z1942⟩,⟨(R u57 Z2916 57),Z6948,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4013 u78 78) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1209,(R (R (R Z4869 u78 78) u107 107) u112 112),Z1209,Z1209⟩,⟨(R u106 Z2166 106),Z6210,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3090,Z7176,Z3090,Z3090⟩⟩,⟨⟨Z639,Z4210,Z639,Z639⟩,⟨Z1478,(R Z5160 u107 107),Z1478,Z1478⟩,⟨(R u16 Z2472 16),(R Z6493 u30 30),(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3341,(R (R Z7596 u30 30) u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z35,Z3632,(R (R Z7795 u47 47) u64 64),Z35⟩,⟨(R Z914 u90 90),(R Z4649 u112 112),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R Z1815 u107 107),Z5701,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u117 Z2742 117),Z6767,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z249,Z3841,Z249,Z249⟩,⟨(R Z1100 u30 30),(R Z4772 u78 78),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z1976 u118 118),(R Z6018 u47 47),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z2935 121),(R (R Z6998 u30 30) u47 47),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z440,(R Z4030 u78 78),Z440,Z440⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z4888 u78 78) u112 112),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u106 Z2186 106),Z6274,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7275 u47 47),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z705,(R (R Z4282 u90 90) u109 109),Z705,Z705⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),(R Z5251 u112 112),(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨Z2584,(R Z6542 u30 30),Z2584,Z2584⟩,⟨Z3388,(R (R Z7649 u30 30) u47 47),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3689,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u91 Z958 91),Z4674,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1853 68),(R (R Z5796 u107 107) u112 112),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2817 53),(R Z6836 u47 47),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z304,Z3880,Z304,Z304⟩,⟨(R Z1128 u118 118),(R (R Z4793 u78 78) u90 90),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2018,Z6086,Z2018,Z2018⟩,⟨(R u57 Z2953 57),(R Z7067 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u91 Z531 91),Z4066,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 Z1376 91),(R Z4951 u90 90),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u106 Z2282 106),Z6386,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3205 u118 118),(R Z7358 u30 30),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z747,(R Z4395 u112 112),Z747,Z747⟩,⟨Z1594,Z5312,Z1594,Z1594⟩,⟨Z2646,Z6574,Z2646,Z2646⟩,⟨Z3445,(R Z7687 u64 64),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3737,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u68 Z1002 68),Z4728,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1891 53),(R Z5823 u109 109),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u120 Z2890 120),(R Z6891 u30 30),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),(R Z3977 u78 78),(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨Z1165,(R (R Z4841 u78 78) u109 109),Z1165,Z1165⟩,⟨(R Z2056 u56 56),Z6142,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z3027 121),(R Z7127 u64 64),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4126 u90 90),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1407 32),(R Z5040 u112 112),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2362,Z6450,Z2362,Z2362⟩,⟨Z3259,Z7520,Z3259,Z3259⟩⟩,⟨⟨(R u32 (R u16 Z770 16) 32),Z4506,(R u32 (R u16 Z770 16) 32),(R u32 (R u16 Z770 16) 32)⟩,⟨(R u65 Z1689 65),(R Z5407 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2680,(R Z6642 u47 47),Z2680,Z2680⟩,⟨Z3505,(R Z7734 u30 30),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3528,(R Z7739 u30 30),(R u1 Z5 1)⟩,⟨(R u32 (R u16 Z777 16) 32),(R Z4528 u112 112),(R u32 (R u16 Z777 16) 32),(R u32 (R u16 Z777 16) 32)⟩,⟨Z1706,Z5531,Z1706,Z1706⟩,⟨(R Z2692 u56 56),(R Z6662 u47 47),(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u68 Z167 68),Z3756,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u68 Z1012 68),(R (R Z4735 u78 78) u90 90),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1913 117),(R Z5842 u112 112),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u120 Z2895 120),Z6905,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z3985 u78 78) u90 90),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1175,(R Z4847 u78 78),Z1175,Z1175⟩,⟨(R u120 Z2068 120),Z6162,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z3052,(R (R Z7134 u30 30) u47 47),Z3052,Z3052⟩⟩,⟨⟨Z603,(R Z4158 u109 109),Z603,Z603⟩,⟨(R u91 Z1430 91),(R Z5066 u112 112),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u106 Z2391 106),Z6462,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u120 Z3292 120),(R Z7549 u47 47),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3591,(R Z7764 u30 30),(R u65 Z24 65)⟩,⟨Z877,(R Z4614 u107 107),Z877,Z877⟩,⟨Z1765,(R (R Z5673 u107 107) u112 112),Z1765,Z1765⟩,⟨(R u53 Z2723 53),Z6717,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3801,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u117 Z1064 117),(R Z4757 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1954,Z5978,Z1954,Z1954⟩,⟨(R u57 Z2921 57),(R Z6970 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4018 u78 78) u109 109),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u120 Z1221 120),(R (R Z4875 u78 78) u107 107),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u106 Z2175 106),Z6226,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3095,(R Z7187 u64 64),Z3095,Z3095⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4230,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1495,(R Z5175 u112 112),Z1495,Z1495⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6514,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3357,(R Z7633 u30 30),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3641,(R (R Z7831 u47 47) u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨Z930,(R Z4654 u112 112),Z930,Z930⟩,⟨(R u4 Z1825 4),(R Z5732 u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2748 117),(R Z6778 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z270,Z3861,Z270,Z270⟩,⟨Z1107,(R Z4778 u78 78),Z1107,Z1107⟩,⟨(R Z2003 u47 47),Z6038,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u121 Z2940 121),(R Z7021 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z466 u42 42),(R Z4040 u78 78),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R Z1310 u30 30),(R Z4895 u78 78),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R Z2212 u47 47),(R Z6290 u64 64),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7333 u30 30),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u16 Z711 16),(R Z4294 u90 90),(R u16 Z711 16),(R u16 Z711 16)⟩,⟨(R u32 Z1561 32),(R Z5282 u107 107),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R Z2607 u118 118),(R Z6553 u30 30),(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3417,(R Z7659 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3716,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u4 Z976 4),Z4689,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1862 68),(R Z5805 u107 107),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2822 53),(R (R Z6845 u30 30) u47 47),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z317,Z3885,Z317,Z317⟩,⟨Z1143,(R Z4814 u78 78),Z1143,Z1143⟩,⟨Z2025,Z6102,Z2025,Z2025⟩,⟨(R u121 Z2977 121),Z7091,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4093 u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1385 91),Z4999,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2318 u47 47),Z6406,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7391 u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R Z752 u80 80),Z4414,(R Z752 u80 80),(R Z752 u80 80)⟩,⟨Z1599,(R Z5368 u90 90),Z1599,Z1599⟩,⟨Z2659,(R Z6598 u64 64),Z2659,Z2659⟩,⟨Z3471,(R (R Z7696 u30 30) u64 64),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3536,(R (R Z7747 u30 30) u64 64),(R u1 Z11 1)⟩,⟨(R u1 Z814 1),Z4546,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1734 u42 42),(R Z5556 u107 107),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u120 Z2698 120),(R Z6678 u47 47),(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u68 Z171 68),Z3762,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1023,(R (R Z4742 u78 78) u107 107),Z1023,Z1023⟩,⟨Z1926,(R Z5850 u112 112),Z1926,Z1926⟩,⟨(R u120 Z2905 120),(R Z6916 u64 64),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u68 Z361 68),(R Z3994 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1179,(R (R Z4852 u78 78) u112 112),Z1179,Z1179⟩,⟨(R u57 Z2095 57),Z6182,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3075 u64 64),(R Z7144 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z615,Z4178,Z615,Z615⟩,⟨(R Z1469 u30 30),(R Z5108 u112 112),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R (R Z2449 u107 107) u109 109) u112 112),Z6478,(R (R (R Z2449 u107 107) u109 109) u112 112),(R (R (R Z2449 u107 107) u109 109) u112 112)⟩,⟨Z3317,(R Z7575 u47 47),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3596,(R Z7775 u64 64),(R u65 Z28 65)⟩,⟨Z887,(R Z4626 u109 109),Z887,Z887⟩,⟨Z1787,(R Z5685 u109 109),Z1787,Z1787⟩,⟨(R u53 Z2727 53),Z6732,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3809,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1070,(R Z4762 u78 78),Z1070,Z1070⟩,⟨Z1963,(R Z5990 u30 30),Z1963,Z1963⟩,⟨(R u57 Z2928 57),(R Z6981 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4022 u78 78) u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1242 57),(R (R Z4880 u78 78) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2179 106),Z6246,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3099,Z7229,Z3099,Z3099⟩⟩,⟨⟨Z657,Z4243,Z657,Z657⟩,⟨Z1499,Z5186,Z1499,Z1499⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6530 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3375,(R Z7642 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z88,Z3647,(R Z7843 u47 47),Z88⟩,⟨(R Z942 u27 27),(R Z4664 u112 112),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u4 Z1833 4),(R Z5737 u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2758 53),(R Z6805 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z279 u78 78),Z3873,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1114,(R Z4783 u78 78),Z1114,Z1114⟩,⟨Z2008,Z6058,Z2008,Z2008⟩,⟨(R u121 Z2944 121),(R Z7036 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4044 u78 78),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 Z1368 91),(R Z4902 u78 78),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2248,(R Z6361 u30 30),Z2248,Z2248⟩,⟨(R (R Z3180 u30 30) u64 64),Z7345,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z719,(R Z4310 u90 90),Z719,Z719⟩,⟨Z1568,(R Z5293 u112 112),Z1568,Z1568⟩,⟨(R Z2611 u118 118),(R (R Z6558 u30 30) u47 47),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3424,(R Z7672 u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3725,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u4 Z984 4),Z4698,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1871,(R Z5814 u107 107),Z1871,Z1871⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z6855 u64 64),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨Z328,(R Z3947 u112 112),Z328,Z328⟩,⟨Z1157,(R (R Z4819 u78 78) u112 112),Z1157,Z1157⟩,⟨Z2029,Z6122,Z2029,Z2029⟩,⟨(R u57 Z3000 57),Z7109,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4098,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1389 91),(R (R Z5022 u107 107) u112 112),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2348,Z6422,Z2348,Z2348⟩,⟨(R Z3237 u47 47),(R Z7500 u64 64),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R Z756 u80 80),(R Z4482 u109 109),(R Z756 u80 80),(R Z756 u80 80)⟩,⟨(R u32 (R u16 Z1614 16) 32),(R (R Z5389 u90 90) u107 107),(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,⟨Z2665,Z6614,Z2665,Z2665⟩,⟨Z3489,Z7710,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3563,(R Z7754 u30 30),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),(R (R Z4594 u107 107) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u106 Z1743 106),(R Z5566 u112 112),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u120 Z2704 120),(R Z6692 u47 47),(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨Z175,Z3778,Z175,Z175⟩,⟨(R u53 Z1033 53),(R Z4746 u78 78),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1935,Z5861,Z1935,Z1935⟩,⟨(R u120 (R Z2909 u118 118) 120),Z6923,(R u120 (R Z2909 u118 118) 120),(R u120 (R Z2909 u118 118) 120)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4005 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u32 Z1184 32),(R Z4857 u78 78),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6198,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3086,(R Z7169 u64 64),Z3086,Z3086⟩⟩,⟨⟨Z622,(R Z4190 u90 90),Z622,Z622⟩,⟨Z1473,(R Z5141 u112 112),Z1473,Z1473⟩,⟨Z2465,(R Z6490 u64 64),Z2465,Z2465⟩,⟨Z3331,Z7586,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3617,(R Z7790 u64 64),(R u65 Z32 65)⟩,⟨Z903,(R Z4642 u109 109),Z903,Z903⟩,⟨Z1803,(R Z5691 u112 112),Z1803,Z1803⟩,⟨(R u53 Z2732 53),Z6744,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z225,Z3835,Z225,Z225⟩,⟨Z1095,(R Z4767 u78 78),Z1095,Z1095⟩,⟨(R Z1973 u118 118),Z6006,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z2932 121),Z6990,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4026 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1254 57),(R (R Z4884 u78 78) u112 112),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u106 Z2183 106),Z6262,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z3103,(R Z7253 u30 30),Z3103,Z3103⟩⟩,⟨⟨(R u16 Z665 16),(R Z4266 u90 90),(R u16 Z665 16),(R u16 Z665 16)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),(R Z5207 u90 90),(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨Z2576,(R Z6537 u30 30),Z2576,Z2576⟩,⟨Z3384,(R Z7646 u30 30),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3682,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u91 Z952 91),(R Z4670 u112 112),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u4 Z1838 4),(R (R Z5791 u107 107) u109 109),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2762 53),(R Z6828 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z301,Z3877,Z301,Z301⟩,⟨(R Z1125 u118 118),(R (R (R Z4790 u78 78) u90 90) u107 107),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2013,Z6074,Z2013,Z2013⟩,⟨(R u57 Z2948 57),(R Z7058 u30 30),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z519 u27 27),Z4050,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u91 Z1373 91),(R Z4930 u112 112),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2264 u42 42),Z6374,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3197,(R Z7354 u30 30),Z3197,Z3197⟩⟩,⟨⟨Z744,(R Z4390 u109 109),Z744,Z744⟩,⟨(R u91 Z1591 91),Z5302,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2634,(R (R Z6566 u30 30) u64 64),Z2634,Z2634⟩,⟨Z3430,(R Z7681 u64 64),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3732,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u4 Z990 4),Z4722,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1881 53),(R (R Z5820 u109 109) u112 112),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 Z2846 117),(R Z6878 u47 47),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z333,(R Z3974 u78 78),Z333,Z333⟩,⟨Z1162,(R Z4824 u78 78),Z1162,Z1162⟩,⟨Z2052,Z6134,Z2052,Z2052⟩,⟨(R u57 Z3011 57),Z7119,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4118,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1393 91),(R Z5036 u112 112),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2356,(R Z6438 u47 47),Z2356,Z2356⟩,⟨Z3247,Z7510,Z3247,Z3247⟩⟩,⟨⟨(R u16 Z765 16),Z4490,(R u16 Z765 16),(R u16 Z765 16)⟩,⟨(R u1 Z1663 1),(R (R Z5400 u90 90) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2670,Z6630,Z2670,Z2670⟩,⟨Z3500,(R Z7729 u64 64),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3570,(R Z7759 u30 30),(R u65 Z20 65)⟩,⟨Z859,(R Z4602 u107 107),Z859,Z859⟩,⟨Z1750,(R Z5571 u112 112),Z1750,Z1750⟩,⟨(R u120 Z2710 120),(R (R Z6705 u47 47) u64 64),(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨(R u1 Z186 1),Z3794,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u117 Z1056 117),(R Z4751 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1945,Z5958,Z1945,Z1945⟩,⟨(R u57 Z2917 57),(R Z6949 u30 30),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4014 u78 78) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1211,(R (R Z4870 u78 78) u107 107),Z1211,Z1211⟩,⟨(R u106 Z2169 106),Z6214,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3091,Z7177,Z3091,Z3091⟩⟩,⟨⟨(R Z646 u78 78),(R Z4218 u107 107),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1479,(R Z5164 u107 107),Z1479,Z1479⟩,⟨(R (R Z2475 u47 47) u64 64),(R Z6494 u30 30),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3351,(R Z7602 u47 47),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3633,(R Z7796 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z915 u90 90),(R Z4650 u112 112),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1816 u107 107),Z5706,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u117 Z2743 117),Z6768,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z250,Z3854,Z250,Z250⟩,⟨(R Z1101 u30 30),(R Z4773 u78 78),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1977,Z6022,Z1977,Z1977⟩,⟨(R u121 Z2936 121),(R (R Z7000 u30 30) u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z446,(R Z4031 u78 78),Z446,Z446⟩,⟨(R u121 Z1279 121),(R Z4889 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2187 106),Z6278,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7280 u47 47),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u16 Z706 16),(R (R Z4286 u90 90) u112 112),(R u16 Z706 16),(R u16 Z706 16)⟩,⟨Z1553,Z5257,Z1553,Z1553⟩,⟨Z2585,(R Z6545 u30 30),Z2585,Z2585⟩,⟨Z3390,(R Z7650 u30 30),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3690,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u91 Z961 91),Z4676,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u68 Z1854 68),(R (R Z5797 u107 107) u112 112),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2818 53),Z6837,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z306,Z3881,Z306,Z306⟩,⟨Z1129,(R (R Z4794 u78 78) u90 90),Z1129,Z1129⟩,⟨Z2021,(R Z6090 u47 47),Z2021,Z2021⟩,⟨(R u57 Z2955 57),Z7084,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z541 u107 107),Z4074,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u91 Z1377 91),Z4967,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u106 Z2284 106),(R Z6390 u47 47),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R Z3206 u118 118),(R Z7360 u30 30),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z748,(R Z4396 u112 112),Z748,Z748⟩,⟨Z1595,(R (R Z5333 u90 90) u112 112),Z1595,Z1595⟩,⟨Z2647,Z6582,Z2647,Z2647⟩,⟨Z3446,(R Z7688 u30 30),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3738,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u68 Z1004 68),Z4730,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1900 117),(R Z5837 u109 109),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 Z2891 120),Z6897,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u4 Z340 4),(R Z3978 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1167,(R (R Z4842 u78 78) u112 112),Z1167,Z1167⟩,⟨(R u120 Z2059 120),Z6146,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7128 u30 30),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4134,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1412 32),(R Z5041 u112 112),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2363,(R Z6453 u30 30),Z2363,Z2363⟩,⟨Z3260,(R (R Z7528 u30 30) u47 47),Z3260,Z3260⟩⟩,⟨⟨(R u16 Z771 16),Z4510,(R u16 Z771 16),(R u16 Z771 16)⟩,⟨(R u65 Z1692 65),(R Z5411 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2681,Z6646,Z2681,Z2681⟩,⟨Z3506,(R Z7735 u30 30),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3530,(R (R Z7740 u30 30) u64 64),(R u1 Z7 1)⟩,⟨(R u32 (R u16 Z778 16) 32),Z4530,(R u32 (R u16 Z778 16) 32),(R u32 (R u16 Z778 16) 32)⟩,⟨Z1712,(R Z5535 u112 112),Z1712,Z1712⟩,⟨(R u120 Z2693 120),Z6666,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u68 Z168 68),Z3758,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u68 Z1013 68),(R Z4737 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1919 u109 109),(R Z5844 u112 112),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u120 Z2902 120),Z6906,(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u16 (R u4 Z351 4) 16),(R (R Z3986 u78 78) u90 90),(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨Z1176,(R Z4848 u78 78),Z1176,Z1176⟩,⟨(R u120 Z2072 120),(R Z6166 u64 64),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3072,(R Z7135 u30 30),Z3072,Z3072⟩⟩,⟨⟨Z607,(R Z4162 u112 112),Z607,Z607⟩,⟨(R (R Z1446 u90 90) u96 96),Z5072,(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),Z6466,(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,⟨(R u120 Z3295 120),(R (R Z7565 u47 47) u64 64),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3593,(R (R Z7765 u30 30) u64 64),(R u65 Z25 65)⟩,⟨Z879,(R Z4618 u107 107),Z879,Z879⟩,⟨Z1770,(R Z5677 u107 107),Z1770,Z1770⟩,⟨(R u53 Z2724 53),Z6725,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3803,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u117 Z1065 117),(R (R Z4759 u78 78) u107 107),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1957,Z5982,Z1957,Z1957⟩,⟨(R u57 Z2922 57),(R Z6972 u30 30),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4019 u78 78) u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u120 Z1224 120),(R (R (R Z4876 u78 78) u109 109) u112 112),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u106 Z2176 106),(R Z6230 u64 64),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3096,(R Z7224 u47 47),Z3096,Z3096⟩⟩,⟨⟨(R u16 Z653 16),Z4234,(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1496,(R Z5176 u112 112),Z1496,Z1496⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6518,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3359,Z7639,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3642,(R Z7834 u47 47),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z938 u27 27),(R Z4655 u112 112),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1827 4),(R Z5733 u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2749 117),Z6795,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z275 u78 78),Z3862,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1108,(R Z4779 u78 78),Z1108,Z1108⟩,⟨Z2004,Z6046,Z2004,Z2004⟩,⟨(R u121 Z2941 121),(R Z7024 u47 47),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u106 Z470 106),(R Z4041 u78 78),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R Z1311 u30 30),(R Z4896 u78 78),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2215 u47 47),Z6350,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3158,Z7334,Z3158,Z3158⟩⟩,⟨⟨(R u16 Z713 16),(R Z4302 u90 90),(R u16 Z713 16),(R u16 Z713 16)⟩,⟨(R u32 Z1562 32),(R Z5283 u107 107),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R Z2608 u118 118),(R Z6554 u30 30),(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3418,Z7663,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3719,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u4 Z978 4),Z4690,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1863 68),(R Z5806 u107 107),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z6846 u30 30),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z321,Z3886,Z321,Z321⟩,⟨Z1146,(R Z4815 u78 78),Z1146,Z1146⟩,⟨Z2026,Z6106,Z2026,Z2026⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7094 u64 64),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4094 u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1386 91),Z5000,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R Z2319 u47 47),(R Z6409 u30 30),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R Z3233 u64 64),(R Z7392 u47 47),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z753 u80 80),Z4418,(R Z753 u80 80),(R Z753 u80 80)⟩,⟨(R Z1603 u96 96),(R Z5372 u90 90),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2660,Z6602,Z2660,Z2660⟩,⟨Z3472,Z7701,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3538,(R Z7750 u30 30),(R u1 Z12 1)⟩,⟨(R u1 Z823 1),Z4550,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1735,(R (R Z5559 u109 109) u112 112),Z1735,Z1735⟩,⟨(R u120 Z2699 120),Z6682,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u68 Z172 68),Z3763,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u53 Z1027 53),(R (R Z4743 u78 78) u109 109),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1929,(R Z5851 u112 112),Z1929,Z1929⟩,⟨(R u120 (R Z2906 u118 118) 120),Z6920,(R u120 (R Z2906 u118 118) 120),(R u120 (R Z2906 u118 118) 120)⟩⟩,⟨⟨(R u68 Z366 68),(R Z3996 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1180,(R Z4853 u78 78),Z1180,Z1180⟩,⟨(R u57 Z2100 57),Z6190,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3078 u64 64),(R Z7151 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z619,Z4182,Z619,Z619⟩,⟨(R Z1470 u30 30),Z5114,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u112 112),(R Z6482 u47 47),(R (R (R Z2450 u107 107) u109 109) u112 112),(R (R (R Z2450 u107 107) u109 109) u112 112)⟩,⟨Z3319,Z7576,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3613,(R Z7786 u64 64),(R u65 Z29 65)⟩,⟨Z888,(R Z4628 u109 109),Z888,Z888⟩,⟨Z1788,(R Z5687 u112 112),Z1788,Z1788⟩,⟨(R u53 Z2728 53),Z6734,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3823,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1076,(R Z4763 u78 78),Z1076,Z1076⟩,⟨Z1965,Z5994,Z1965,Z1965⟩,⟨(R u57 Z2929 57),(R Z6982 u30 30),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4023 u78 78) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1244 57),(R (R Z4881 u78 78) u109 109),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u106 Z2180 106),Z6250,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3100,(R Z7237 u64 64),Z3100,Z3100⟩⟩,⟨⟨Z659,Z4250,Z659,Z659⟩,⟨Z1535,Z5191,Z1535,Z1535⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6533 u30 30),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3376,(R Z7643 u30 30),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3651,(R (R Z7847 u47 47) u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z943 u27 27),(R Z4666 u112 112),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u4 Z1834 4),Z5742,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2759 53),Z6818,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z280 u78 78),Z3874,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1116,(R (R Z4785 u78 78) u90 90),Z1116,Z1116⟩,⟨Z2010,(R Z6061 u30 30),Z2010,Z2010⟩,⟨(R u121 Z2945 121),Z7042,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z515,(R Z4046 u78 78),Z515,Z515⟩,⟨(R u91 Z1369 91),(R Z4903 u78 78),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2250,(R Z6362 u30 30),Z2250,Z2250⟩,⟨(R (R Z3181 u30 30) u64 64),Z7347,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z722,(R Z4312 u90 90),Z722,Z722⟩,⟨Z1569,(R Z5295 u112 112),Z1569,Z1569⟩,⟨Z2613,(R Z6561 u30 30),Z2613,Z2613⟩,⟨Z3425,(R Z7675 u47 47),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3726,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u4 Z986 4),Z4702,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1874 53),(R Z5815 u107 107),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2843 117),(R Z6860 u47 47),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z329,Z3950,Z329,Z329⟩,⟨Z1158,(R Z4820 u78 78),Z1158,Z1158⟩,⟨Z2030,Z6126,Z2030,Z2030⟩,⟨(R u57 Z3001 57),Z7114,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u16 (R u4 Z563 4) 16),Z4102,(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨(R u91 Z1390 91),(R Z5026 u107 107),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2350,Z6426,Z2350,Z2350⟩,⟨Z3243,Z7501,Z3243,Z3243⟩⟩,⟨⟨(R u32 (R u16 Z761 16) 32),(R Z4486 u112 112),(R u32 (R u16 Z761 16) 32),(R u32 (R u16 Z761 16) 32)⟩,⟨(R u32 (R u16 Z1623 16) 32),(R (R (R Z5390 u90 90) u109 109) u112 112),(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,⟨Z2666,(R Z6618 u47 47),Z2666,Z2666⟩,⟨Z3493,Z7713,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3564,(R Z7755 u30 30),(R u1 Z16 1)⟩,⟨(R u65 Z845 65),(R (R Z4596 u107 107) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1744,(R Z5567 u112 112),Z1744,Z1744⟩,⟨Z2706,Z6694,Z2706,Z2706⟩⟩,⟨⟨(R u1 Z176 1),Z3780,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u53 Z1036 53),(R Z4748 u78 78),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1937,Z5867,Z1937,Z1937⟩,⟨(R u120 (R Z2911 u118 118) 120),(R Z6929 u47 47),(R u120 (R Z2911 u118 118) 120),(R u120 (R Z2911 u118 118) 120)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4006 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u32 Z1187 32),(R Z4858 u78 78),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u106 Z2163 106),Z6202,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨Z3088,(R (R Z7171 u47 47) u64 64),Z3088,Z3088⟩⟩,⟨⟨Z623,Z4198,Z623,Z623⟩,⟨Z1475,Z5147,Z1475,Z1475⟩,⟨(R u16 Z2467 16),(R Z6491 u64 64),(R u16 Z2467 16),(R u16 Z2467 16)⟩,⟨Z3337,(R Z7587 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3619,(R Z7791 u47 47),(R u65 Z33 65)⟩,⟨(R Z911 u90 90),(R Z4644 u109 109),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R Z1813 u107 107),(R Z5692 u112 112),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u53 Z2735 53),(R Z6745 u47 47),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z228,Z3837,Z228,Z228⟩,⟨(R Z1097 u30 30),(R (R Z4768 u78 78) u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z1974 u118 118),Z6010,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z2933 121),(R Z6991 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4027 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z4886 u78 78) u112 112),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u106 Z2184 106),Z6266,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z3104,(R (R Z7254 u30 30) u47 47),Z3104,Z3104⟩⟩,⟨⟨(R u16 Z667 16),(R Z4270 u90 90),(R u16 Z667 16),(R u16 Z667 16)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5228 u112 112),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2581,(R Z6538 u30 30),Z2581,Z2581⟩,⟨Z3385,(R Z7647 u30 30),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3684,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u91 Z954 91),(R Z4671 u112 112),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u68 Z1848 68),(R (R Z5793 u107 107) u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2763 53),Z6831,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z302,Z3878,Z302,Z302⟩,⟨(R Z1126 u118 118),(R (R (R Z4791 u78 78) u90 90) u109 109),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2014,Z6078,Z2014,Z2014⟩,⟨(R u57 Z2950 57),Z7064,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u91 Z522 91),Z4054,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u91 Z1374 91),Z4936,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R Z2266 u42 42),Z6378,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3200,(R Z7355 u30 30),Z3200,Z3200⟩⟩,⟨⟨Z745,(R Z4393 u112 112),Z745,Z745⟩,⟨(R u91 Z1592 91),Z5306,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2635,(R (R Z6568 u30 30) u64 64),Z2635,Z2635⟩,⟨Z3441,(R Z7684 u64 64),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3733,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z992,Z4726,Z992,Z992⟩,⟨(R u53 Z1885 53),(R (R Z5821 u109 109) u112 112),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2847 117),(R Z6880 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z334,(R Z3975 u78 78),Z334,Z334⟩,⟨Z1163,(R Z4825 u78 78),Z1163,Z1163⟩,⟨(R Z2053 u56 56),Z6138,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3013 57),Z7120,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4120,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1394,(R Z5037 u112 112),Z1394,Z1394⟩,⟨Z2357,Z6442,Z2357,Z2357⟩,⟨Z3256,(R Z7511 u64 64),Z3256,Z3256⟩⟩,⟨⟨(R u32 (R u16 Z766 16) 32),Z4494,(R u32 (R u16 Z766 16) 32),(R u32 (R u16 Z766 16) 32)⟩,⟨(R u1 Z1672 1),(R (R Z5401 u90 90) u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2674,Z6634,Z2674,Z2674⟩,⟨Z3501,(R (R Z7731 u47 47) u64 64),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3585,(R (R Z7760 u30 30) u47 47),(R u65 Z21 65)⟩,⟨Z864,(R Z4604 u107 107),Z864,Z864⟩,⟨(R u106 Z1752 106),Z5572,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2716,(R (R Z6706 u47 47) u64 64),Z2716,Z2716⟩⟩,⟨⟨(R u1 Z188 1),Z3795,(R u1 Z188 1),(R u1 Z188 1)⟩,⟨(R u117 Z1058 117),(R (R Z4752 u78 78) u90 90),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1948,Z5962,Z1948,Z1948⟩,⟨(R u57 Z2918 57),(R Z6956 u47 47),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4015 u78 78) u107 107),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u120 Z1212 120),(R (R Z4871 u78 78) u107 107),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u106 Z2171 106),Z6218,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3092,(R Z7178 u30 30),Z3092,Z3092⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4222 u109 109),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1481,(R (R Z5165 u109 109) u112 112),Z1481,Z1481⟩,⟨Z2507,Z6502,Z2507,Z2507⟩,⟨Z3352,(R Z7604 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3635,(R Z7805 u47 47),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z916 u90 90),(R Z4651 u112 112),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨(R Z1817 u107 107),(R (R Z5718 u107 107) u112 112),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u117 Z2744 117),(R Z6769 u30 30),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z254,Z3858,Z254,Z254⟩,⟨(R Z1102 u30 30),(R (R Z4775 u78 78) u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1984,(R Z6026 u64 64),Z1984,Z1984⟩,⟨(R u121 Z2937 121),(R Z7006 u47 47),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z461,(R Z4032 u78 78),Z461,Z461⟩,⟨(R u121 Z1280 121),(R Z4891 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2188 106),(R Z6282 u47 47),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7291 u47 47) u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u16 Z707 16),(R (R Z4288 u90 90) u112 112),(R u16 Z707 16),(R u16 Z707 16)⟩,⟨(R u32 Z1555 32),(R Z5261 u112 112),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2600,(R Z6546 u30 30),Z2600,Z2600⟩,⟨Z3412,(R (R Z7651 u30 30) u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3691,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z966,Z4682,Z966,Z966⟩,⟨(R u68 Z1857 68),(R (R Z5799 u107 107) u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2819 53),(R Z6838 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z310,Z3882,Z310,Z310⟩,⟨Z1134,(R (R Z4796 u78 78) u90 90),Z1134,Z1134⟩,⟨Z2022,Z6094,Z2022,Z2022⟩,⟨(R u121 Z2973 121),(R Z7085 u30 30),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z546,Z4078,Z546,Z546⟩,⟨(R u91 Z1379 91),(R Z4972 u112 112),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2293 u107 107) u112 112),Z6394,(R (R Z2293 u107 107) u112 112),(R (R Z2293 u107 107) u112 112)⟩,⟨Z3207,(R (R Z7361 u30 30) u64 64),Z3207,Z3207⟩⟩,⟨⟨Z749,Z4398,Z749,Z749⟩,⟨(R u91 Z1596 91),(R (R Z5356 u90 90) u112 112),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2648,Z6586,Z2648,Z2648⟩,⟨Z3458,(R Z7691 u30 30),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3739,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u68 Z1006 68),Z4732,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1903 117),(R Z5838 u112 112),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 Z2892 120),(R Z6898 u47 47),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u4 Z341 4),(R Z3980 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1169,(R Z4843 u78 78),Z1169,Z1169⟩,⟨Z2060,Z6150,Z2060,Z2060⟩,⟨(R u121 Z3036 121),(R Z7131 u30 30),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4142,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1413 32),Z5042,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2364,(R Z6454 u30 30),Z2364,Z2364⟩,⟨Z3261,(R (R Z7530 u30 30) u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u32 (R u16 Z772 16) 32),(R Z4518 u107 107),(R u32 (R u16 Z772 16) 32),(R u32 (R u16 Z772 16) 32)⟩,⟨(R u65 Z1698 65),(R Z5416 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2689 u56 56),(R Z6650 u64 64),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3512,(R Z7736 u30 30),Z3512,Z3512⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3531,(R Z7743 u30 30),(R u1 Z8 1)⟩,⟨(R u16 Z780 16),Z4534,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1718,Z5541,Z1718,Z1718⟩,⟨Z2694,(R Z6670 u64 64),Z2694,Z2694⟩⟩,⟨⟨(R u68 Z169 68),Z3759,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u68 Z1015 68),(R Z4739 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1924,(R Z5845 u112 112),Z1924,Z1924⟩,⟨(R u120 Z2903 120),Z6908,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u16 (R u4 Z352 4) 16),(R (R Z3987 u78 78) u90 90),(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨Z1177,(R (R Z4850 u78 78) u107 107),Z1177,Z1177⟩,⟨(R Z2078 u112 112),Z6170,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R Z3073 u64 64),(R (R Z7136 u30 30) u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z608,Z4166,Z608,Z608⟩,⟨Z1447,(R (R Z5081 u90 90) u112 112),Z1447,Z1447⟩,⟨Z2447,Z6470,Z2447,Z2447⟩,⟨(R u120 Z3301 120),Z7567,(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3594,(R (R (R Z7767 u30 30) u47 47) u64 64),(R u65 Z26 65)⟩,⟨Z882,(R (R Z4622 u109 109) u112 112),Z882,Z882⟩,⟨Z1773,(R (R Z5680 u109 109) u112 112),Z1773,Z1773⟩,⟨(R u53 Z2725 53),Z6727,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3806,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u117 Z1067 117),(R (R Z4760 u78 78) u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1959,Z5986,Z1959,Z1959⟩,⟨(R u57 Z2926 57),Z6976,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4020 u78 78) u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1229 u96 96),(R (R Z4877 u78 78) u109 109),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u106 Z2177 106),Z6238,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3097,Z7227,Z3097,Z3097⟩⟩,⟨⟨(R u16 Z654 16),Z4236,(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1497,(R Z5177 u112 112),Z1497,Z1497⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6522 u47 47),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3372,(R Z7640 u47 47),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3644,(R Z7837 u47 47),(R u68 (R u65 Z64 65) 68)⟩,⟨Z940,(R Z4656 u112 112),Z940,Z940⟩,⟨(R u4 Z1828 4),(R Z5735 u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2751 117),Z6797,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z276 u78 78),Z3866,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1110,(R Z4781 u78 78),Z1110,Z1110⟩,⟨Z2005,Z6050,Z2005,Z2005⟩,⟨(R u121 Z2942 121),(R Z7030 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4042 u78 78),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R Z1313 u30 30),(R Z4897 u78 78),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2242,Z6354,Z2242,Z2242⟩,⟨Z3175,(R Z7342 u64 64),Z3175,Z3175⟩⟩,⟨⟨Z716,(R Z4303 u90 90),Z716,Z716⟩,⟨(R u32 Z1563 32),(R (R Z5285 u109 109) u112 112),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R Z2609 u118 118),(R Z6556 u30 30),(R Z2609 u118 118),(R Z2609 u118 118)⟩,⟨Z3420,(R Z7666 u64 64),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3721,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u4 Z980 4),Z4691,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1864 68),(R Z5808 u107 107),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R (R Z6847 u30 30) u64 64),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z322,(R Z3911 u90 90),Z322,Z322⟩,⟨Z1151,(R (R Z4817 u78 78) u107 107),Z1151,Z1151⟩,⟨Z2027,Z6114,Z2027,Z2027⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7107,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R Z4095 u112 112),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨(R u91 Z1387 91),Z5001,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2320,(R Z6410 u30 30),Z2320,Z2320⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7394 u64 64),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R Z754 u80 80),Z4420,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u32 Z1611 32),(R (R (R Z5383 u90 90) u107 107) u112 112),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2661,Z6606,Z2661,Z2661⟩,⟨Z3475,(R Z7702 u47 47),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3540,(R (R Z7751 u30 30) u47 47),(R u1 Z13 1)⟩,⟨(R u1 Z825 1),Z4552,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1736 u42 42),(R Z5560 u109 109),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2701,(R Z6686 u64 64),Z2701,Z2701⟩⟩,⟨⟨(R u68 Z173 68),Z3775,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u53 Z1030 53),(R (R Z4744 u78 78) u112 112),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1931,(R Z5852 u112 112),Z1931,Z1931⟩,⟨(R u120 (R Z2907 u118 118) 120),Z6921,(R u120 (R Z2907 u118 118) 120),(R u120 (R Z2907 u118 118) 120)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4002 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1181,(R Z4854 u78 78),Z1181,Z1181⟩,⟨(R u57 Z2102 57),(R Z6193 u30 30),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3084,(R Z7164 u47 47),Z3084,Z3084⟩⟩,⟨⟨Z620,Z4186,Z620,Z620⟩,⟨(R Z1471 u30 30),(R Z5131 u112 112),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2451 u109 109) u112 112),Z6486,(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,⟨Z3321,(R Z7577 u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3614,Z7787,(R u65 Z30 65)⟩,⟨Z891,(R Z4630 u109 109),Z891,Z891⟩,⟨Z1789,(R Z5688 u112 112),Z1789,Z1789⟩,⟨(R u53 Z2729 53),(R Z6738 u30 30),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3830,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1077,(R Z4765 u78 78),Z1077,Z1077⟩,⟨Z1968,Z5998,Z1968,Z1968⟩,⟨(R u121 Z2930 121),Z6984,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4024 u78 78) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1245 57),(R (R Z4882 u78 78) u109 109),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u106 Z2181 106),(R Z6253 u30 30),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3101,(R Z7247 u64 64),Z3101,Z3101⟩⟩,⟨⟨Z661,Z4252,Z661,Z661⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),Z5192,(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨Z2560,(R Z6534 u30 30),Z2560,Z2560⟩,⟨Z3378,(R Z7644 u30 30),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3671,(R (R Z7850 u47 47) u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u91 Z948 91),(R Z4668 u112 112),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u4 Z1836 4),Z5751,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2760 53),(R Z6819 u30 30),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z281,Z3875,Z281,Z281⟩,⟨Z1119,(R (R Z4787 u78 78) u90 90),Z1119,Z1119⟩,⟨Z2011,(R Z6062 u30 30),Z2011,Z2011⟩,⟨Z2946,Z7044,Z2946,Z2946⟩⟩,⟨⟨(R Z517 u27 27),(R Z4047 u78 78),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1370 91),(R Z4914 u112 112),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2259,Z6366,Z2259,Z2259⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7352 u64 64),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z742,Z4374,Z742,Z742⟩,⟨Z1573,(R Z5296 u112 112),Z1573,Z1573⟩,⟨Z2622,(R Z6562 u30 30),Z2622,Z2622⟩,⟨Z3427,(R Z7677 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3727,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u4 Z987 4),Z4706,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1877 53),(R (R Z5817 u109 109) u112 112),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2844 117),(R Z6871 u47 47),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z330,Z3954,Z330,Z330⟩,⟨Z1160,(R Z4821 u78 78),Z1160,Z1160⟩,⟨Z2032,(R Z6129 u30 30),Z2032,Z2032⟩,⟨(R u57 Z3002 57),(R Z7117 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u16 (R u4 Z564 4) 16),Z4110,(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨(R u91 Z1391 91),(R (R Z5029 u109 109) u112 112),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2351,Z6430,Z2351,Z2351⟩,⟨Z3244,(R Z7502 u30 30),Z3244,Z3244⟩⟩,⟨⟨(R u16 Z762 16),(R Z4487 u112 112),(R u16 Z762 16),(R u16 Z762 16)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R Z5397 u90 90) u112 112),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2668,Z6622,Z2668,Z2668⟩,⟨Z3495,(R Z7715 u47 47),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3566,(R (R Z7756 u30 30) u47 47),(R u1 Z17 1)⟩,⟨(R u65 Z849 65),(R Z4598 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u106 Z1746 106),(R Z5569 u112 112),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2707,(R Z6698 u64 64),Z2707,Z2707⟩⟩,⟨⟨(R u1 Z180 1),Z3787,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u53 Z1038 53),(R Z4749 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1939,(R Z5914 u30 30),Z1939,Z1939⟩,⟨(R u57 Z2914 57),(R Z6931 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z387,(R Z4008 u78 78),Z387,Z387⟩,⟨(R Z1205 u56 56),(R (R (R Z4868 u78 78) u107 107) u109 109),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u106 Z2164 106),Z6206,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3089,(R Z7172 u64 64),Z3089,Z3089⟩⟩,⟨⟨Z637,Z4206,Z637,Z637⟩,⟨Z1476,(R (R Z5158 u107 107) u112 112),Z1476,Z1476⟩,⟨(R u16 Z2469 16),(R Z6492 u64 64),(R u16 Z2469 16),(R u16 Z2469 16)⟩,⟨Z3339,(R Z7593 u30 30),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3620,(R Z7793 u64 64),(R u65 Z34 65)⟩,⟨Z913,(R Z4646 u109 109),Z913,Z913⟩,⟨Z1814,Z5697,Z1814,Z1814⟩,⟨(R u53 Z2736 53),(R Z6747 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z248,Z3840,Z248,Z248⟩,⟨(R Z1098 u30 30),(R Z4770 u78 78),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z1975 u118 118),Z6014,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2934 121),(R Z6997 u30 30),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z436,(R Z4028 u78 78),Z436,Z436⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z4887 u78 78) u112 112),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u106 Z2185 106),Z6270,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7256 u30 30) u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4278 u90 90) u107 107),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R (R Z1551 u78 78) u90 90),(R Z5250 u109 109),(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨Z2582,(R Z6541 u30 30),Z2582,Z2582⟩,⟨Z3386,(R Z7648 u30 30),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3686,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z956,(R Z4672 u112 112),Z956,Z956⟩,⟨(R u68 Z1851 68),(R (R Z5794 u107 107) u109 109),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2806,Z6833,Z2806,Z2806⟩⟩,⟨⟨Z303,Z3879,Z303,Z303⟩,⟨(R Z1127 u118 118),(R (R (R Z4792 u78 78) u90 90) u112 112),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2016,Z6082,Z2016,Z2016⟩,⟨(R u57 Z2951 57),(R Z7065 u47 47),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u91 Z525 91),(R Z4058 u90 90),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u91 Z1375 91),(R (R Z4945 u90 90) u112 112),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2268 u42 42),Z6382,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3203,(R Z7356 u30 30),Z3203,Z3203⟩⟩,⟨⟨Z746,(R Z4394 u112 112),Z746,Z746⟩,⟨Z1593,Z5311,Z1593,Z1593⟩,⟨Z2639,Z6570,Z2639,Z2639⟩,⟨Z3443,(R (R Z7686 u47 47) u64 64),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3735,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u68 Z999 68),Z4727,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1888 53),(R (R Z5822 u109 109) u112 112),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2848 117),(R (R Z6882 u47 47) u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z3976 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1164,(R (R Z4840 u78 78) u107 107),Z1164,Z1164⟩,⟨(R Z2055 u56 56),Z6140,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z3026 121),Z7126,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4122,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1405 32),(R Z5039 u112 112),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2358,(R Z6446 u64 64),Z2358,Z2358⟩,⟨Z3258,Z7517,Z3258,Z3258⟩⟩,⟨⟨(R u32 (R u16 Z768 16) 32),Z4502,(R u32 (R u16 Z768 16) 32),(R u32 (R u16 Z768 16) 32)⟩,⟨(R u1 Z1677 1),(R (R Z5402 u90 90) u112 112),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2675,Z6638,Z2675,Z2675⟩,⟨Z3503,(R Z7733 u30 30),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3586,(R (R Z7762 u30 30) u64 64),(R u65 Z22 65)⟩,⟨Z873,(R Z4610 u107 107),Z873,Z873⟩,⟨(R u106 Z1755 106),Z5576,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u53 Z2721 53),(R Z6710 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u1 Z192 1),Z3799,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u117 Z1059 117),(R Z4754 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1949,Z5966,Z1949,Z1949⟩,⟨(R u57 Z2919 57),(R Z6958 u64 64),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4016 u78 78) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u120 Z1215 120),(R (R Z4873 u78 78) u107 107),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u106 Z2173 106),(R Z6222 u47 47),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z3093,Z7179,Z3093,Z3093⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4226 u112 112),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1485,(R Z5172 u112 112),Z1485,Z1485⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6506,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3353,(R Z7620 u47 47),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3637,(R Z7812 u47 47),(R u4 (R u1 Z38 1) 4)⟩,⟨Z917,(R Z4652 u112 112),Z917,Z917⟩,⟨Z1818,(R (R Z5725 u109 109) u112 112),Z1818,Z1818⟩,⟨(R u117 Z2745 117),Z6775,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z258,Z3859,Z258,Z258⟩,⟨Z1104,(R (R Z4776 u78 78) u109 109),Z1104,Z1104⟩,⟨(R Z1998 u47 47),Z6030,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u121 Z2938 121),(R Z7008 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4038 u78 78),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1296,(R Z4892 u78 78),Z1296,Z1296⟩,⟨Z2198,(R Z6284 u47 47),Z2198,Z2198⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7310 u30 30),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u16 Z708 16),(R Z4290 u90 90),(R u16 Z708 16),(R u16 Z708 16)⟩,⟨(R u32 Z1556 32),(R (R Z5278 u107 107) u112 112),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2601,(R Z6549 u30 30),Z2601,Z2601⟩,⟨Z3413,Z7656,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3692,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z970,Z4683,Z970,Z970⟩,⟨(R u68 Z1859 68),(R (R Z5800 u107 107) u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2820 53),(R Z6839 u30 30),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z315,Z3883,Z315,Z315⟩,⟨Z1135,(R (R Z4797 u78 78) u90 90),Z1135,Z1135⟩,⟨Z2023,(R Z6098 u64 64),Z2023,Z2023⟩,⟨(R u121 Z2974 121),Z7086,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4086 u107 107),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1381 91),(R Z4994 u109 109),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2302,(R Z6398 u64 64),Z2302,Z2302⟩,⟨(R Z3209 u118 118),(R Z7367 u47 47),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨Z750,Z4402,Z750,Z750⟩,⟨(R u91 Z1597 91),(R Z5362 u90 90),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2649,(R Z6590 u47 47),Z2649,Z2649⟩,⟨Z3469,(R Z7693 u30 30),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3741,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u68 Z1008 68),(R Z4733 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1907 117),(R Z5840 u112 112),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u120 Z2893 120),(R Z6900 u64 64),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R Z3982 u78 78),(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨Z1172,(R Z4844 u78 78),Z1172,Z1172⟩,⟨(R u120 Z2062 120),Z6154,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7132 u30 30),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z599,Z4146,Z599,Z599⟩,⟨(R Z1418 u27 27),Z5046,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2368,(R Z6456 u30 30),Z2368,Z2368⟩,⟨Z3263,(R Z7538 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u16 Z773 16),(R Z4522 u109 109),(R u16 Z773 16),(R u16 Z773 16)⟩,⟨(R u65 Z1700 65),(R Z5525 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2690,Z6654,Z2690,Z2690⟩,⟨Z3514,(R Z7737 u30 30),Z3514,Z3514⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43854 ok43854)
