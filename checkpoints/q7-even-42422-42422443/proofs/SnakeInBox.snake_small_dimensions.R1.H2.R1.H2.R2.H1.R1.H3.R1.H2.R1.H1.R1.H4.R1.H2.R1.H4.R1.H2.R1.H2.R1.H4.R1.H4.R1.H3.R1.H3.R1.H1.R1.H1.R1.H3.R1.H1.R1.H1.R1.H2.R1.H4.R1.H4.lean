import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s26578 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8053293061) (lf 155653) (lf 155653)) (node (lf 3288670245) (lf 1144052854421438588) (lf 3288670245) (lf 3288670245)) (node (lf 14027399367) (lf 855760901323079692) (lf 14027399367) (lf 14027399367)) (node (lf 974965) (lf 1153025969352065062) (lf 974965) (lf 974965))) (node (node (lf 1006739467) (lf 963882479503720524) (lf 1006739467) (lf 1006739467)) (node (lf 131404458762415) (lf 98964100300852) (lf 131404458762415) (lf 131404458762415)) (node (lf 62127843434569) (lf 6051252713483388846100) (lf 62127843434569) (lf 62127843434569)) (node (lf 14020088513050675347516) (lf 882809986878046270) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1812127763) (lf 10604183580) (lf 1812127763) (lf 1812127763)) (node (lf 11437512784544570687510) (lf 9371909873022863589454) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 66526426882121) (lf 6493992586751244533782) (lf 66526426882121) (lf 66526426882121)) (lf 3178789)) (node (node (lf 102264984453258) (lf 138546787581980) (lf 102264984453258) (lf 102264984453258)) (node (lf 69823216705583) (lf 140754334236734) (lf 69823216705583) (lf 69823216705583)) (node (lf 16040648871) (lf 990882088712699936) (lf 16040648871) (lf 16040648871)) (lf 3342687))) (node (node (node (lf 1204359) (lf 113260301967438) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 9371783754641110941742) (lf 1400875) (lf 1400875)) (node (lf 13893197963) (lf 5903633721598635327502) (lf 13893197963) (lf 13893197963)) (node (lf 2023635) (lf 855780692532379696) (lf 2023635) (lf 2023635))) (node (node (lf 81000833945388945089052676) (lf 113258624122958) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7583703081) (lf 927843783860142138) (lf 7583703081) (lf 7583703081)) (node (lf 1761491) (lf 6789194534027151147028) (lf 1761491) (lf 1761491)) (node (lf 141304358887615) (lf 1153040265822011472) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10182836931263069331460) (lf 963869282075574300) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 12416614552) (lf 1135024762163773526) (lf 12416614552) (lf 12416614552)) (node (lf 12765696389844703002698) (lf 990896381692985366) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3424565)) (node (node (lf 105014166282395) (lf 1026919681690992692) (lf 105014166282395) (lf 105014166282395)) (node (lf 4094107681) (lf 7231790286609372577804) (lf 4094107681) (lf 4094107681)) (node (lf 893003) (lf 8560118000500578123808) (lf 893003) (lf 893003)) (lf 3359091))) (node (node (node (lf 1613957) (lf 963865986695086126) (lf 1613957) (lf 1613957)) (node (lf 12684976293) (lf 95665565417518) (lf 12684976293) (lf 12684976293)) (node (lf 130305886822541) (lf 990888684574605326) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007269) (lf 7010609525898806263864) (lf 2007269) (lf 2007269))) (node (node (lf 113811198697611) (lf 8926396506) (lf 113811198697611) (lf 113811198697611)) (node (lf 837768498751226002) (lf 1144016568389943354) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 16443482309) (lf 1153022669609173012) (lf 16443482309) (lf 16443482309)) (lf 3211529)) (node (node (lf 3825410071) (lf 927853678659469340) (lf 3825410071) (lf 3825410071)) (node (lf 103916399583387) (lf 139646433427546) (lf 103916399583387) (lf 103916399583387)) (node (lf 17248788697) (lf 8560009910810986151962) (lf 17248788697) (lf 17248788697)) (lf 3473729)) (node (node (lf 10805829785) (lf 112160789971020) (lf 10805829785) (lf 10805829785)) (node (lf 11953832472922519257092) (lf 6936669403027247153164) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1663147) (lf 990906277968871456) (lf 1663147) (lf 1663147)) (lf 3441021))) (node (node (node (lf 1187975) (lf 102260621656069) (lf 1187975) (lf 1187975)) (node (lf 1062952877964951692) (lf 9371783757939645825076) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 100949364644900102929465358) (lf 6051207677487115059220) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13872496543863466164280) (lf 120958627856440) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5436088337) (lf 138547391594608) (lf 5436088337) (lf 5436088337)) (node (lf 103916265447573) (lf 9371909871923351961676) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232641470487) (lf 140747421237268) (lf 52232641470487) (lf 52232641470487)) (lf 3293461)) (node (node (lf 14563942553) (lf 117655261069340) (lf 14563942553) (lf 14563942553)) (node (lf 8389107741) (lf 936838889090973732) (lf 8389107741) (lf 8389107741)) (node (lf 811043) (lf 8560136011600552755226) (lf 811043) (lf 811043)) (lf 3342673)) (node (node (lf 12148056227) (lf 117658348355670) (lf 12148056227) (lf 12148056227)) (node (lf 118211393151171) (lf 990882087370522636) (lf 118211393151171) (lf 118211393151171)) (node (lf 8523751535) (lf 8560118002699601379364) (lf 8523751535) (lf 8523751535)) (lf 10604306460)))) (node (node (node (node (lf 155655) (lf 139646432673797) (lf 155655) (lf 155655)) (node (lf 7046832169) (lf 8412526041208705155118) (lf 7046832169) (lf 7046832169)) (node (lf 14564335817) (lf 990910674673270796) (lf 14564335817) (lf 14564335817)) (node (lf 974947) (lf 7010591507102250238000) (lf 974947) (lf 974947))) (node (node (lf 9597722763) (lf 1026932874152804428) (lf 9597722763) (lf 9597722763)) (node (lf 105015105872015) (lf 1144013269855240244) (lf 105015105872015) (lf 105015105872015)) (node (lf 12396716465226540187664) (lf 6936696429023057936404) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 9445872513900345131228) (lf 990910678028714046) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12013707411) (lf 837765192095219740) (lf 12013707411) (lf 12013707411)) (node (lf 1515577) (lf 1135020364117262414) (lf 1515577) (lf 1515577)) (node (lf 1549304248486510616) (lf 990883187553255446) (lf 1549304248486510616) (lf 1549304248486510616)) (lf 3162407)) (node (node (lf 33537319477275) (lf 837765198806204462) (lf 33537319477275) (lf 33537319477275)) (node (lf 140200551866527) (lf 17181925470) (lf 140200551866527) (lf 140200551866527)) (node (lf 130857454583974) (lf 6789194540624220913696) (lf 130857454583974) (lf 130857454583974)) (lf 3457381))) (node (node (node (lf 1335443) (lf 10604306522) (lf 1335443) (lf 1335443)) (node (lf 3959775267) (lf 7896134300734210031662) (lf 3959775267) (lf 3959775267)) (node (lf 44535388872717) (lf 6936669404126758780942) (lf 44535388872717) (lf 44535388872717)) (node (lf 1728691) (lf 8560172052492199690288) (lf 1728691) (lf 1728691))) (node (node (lf 13758505101) (lf 117656670388310) (lf 13758505101) (lf 13758505101)) (node (lf 11879702673) (lf 9298086856935755857978) (lf 11879702673) (lf 11879702673)) (node (lf 14430134419) (lf 7674638249566820237332) (lf 14430134419) (lf 14430134419)) (node (lf 1148555360443678910) (lf 140752254074968) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1237015) (lf 98964099989532) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 1135024762163953750) (lf 1531963) (lf 1531963)) (node (lf 104576584825607806998102042) (lf 1153035863883120662) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3424567)) (node (node (lf 87421577519247) (lf 1144013272002838580) (lf 87421577519247) (lf 87421577519247)) (node (lf 1441185969646010400) (lf 666609716973174796) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 909355) (lf 846764697184600096) (lf 909355) (lf 909355)) (lf 3252619))) (node (node (node (lf 581639) (lf 95666572230702) (lf 581639) (lf 581639)) (node (lf 11879620749) (lf 95665565597742) (lf 11879620749) (lf 11879620749)) (node (lf 8707800064226900869260) (lf 1153022669206519822) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523817079) (lf 1153024871048380472) (lf 8523817079) (lf 8523817079))) (node (node (lf 7600842263877932630150) (lf 138546787336197) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33538930286613) (lf 102262635364410) (lf 33538930286613) (lf 33538930286613)) (node (lf 1098999269854691524) (lf 8560136008302017871892) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 3195149)) (node (node (lf 5972893717) (lf 112158239719452) (lf 5972893717) (lf 5972893717)) (node (lf 9224227824150619963546) (lf 9372081021903331885156) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 17248788641) (lf 7010510430214329516058) (lf 17248788641) (lf 17248788641)) (lf 3342661)) (node (node (lf 2885984291) (lf 1135019266887614540) (lf 2885984291) (lf 2885984291)) (node (lf 15369543875) (lf 1153006176397639692) (lf 15369543875) (lf 15369543875)) (node (lf 8389533805) (lf 120957017243680) (lf 8389533805) (lf 8389533805)) (lf 3359103))) (node (node (node (lf 1187973) (lf 1026922978548154426) (lf 1187973) (lf 1187973)) (node (lf 34637904994343) (lf 927840485325258804) (lf 34637904994343) (lf 34637904994343)) (node (lf 131405666967751) (lf 7010438369321756573716) (lf 131405666967751) (lf 131405666967751)) (node (lf 1024123) (lf 1153049060304551992) (lf 1024123) (lf 1024123))) (node (node (lf 11879456911) (lf 139646433427463) (lf 11879456911) (lf 11879456911)) (node (lf 6936804533563976614036) (lf 9298185946023162839116) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441748167) (lf 6125012669280108625942) (lf 119311441748167) (lf 119311441748167)) (lf 3277079)) (node (node (lf 50029725442067) (lf 125351037190172) (lf 50029725442067) (lf 50029725442067)) (node (lf 16980091067) (lf 936845486160740400) (lf 16980091067) (lf 16980091067)) (node (lf 107598678076773038304280612) (lf 990899680496353306) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3178841)) (node (node (lf 15369412773) (lf 10604118106) (lf 15369412773) (lf 15369412773)) (node (lf 7896134315035445444742) (lf 7674638245168773726220) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8523735087) (lf 7674701308757696561188) (lf 8523735087) (lf 8523735087)) (lf 98965106622492)))) (node (node (node (node (lf 548875) (lf 98966650789940) (lf 548875) (lf 548875)) (node (lf 12416524455) (lf 7527109347266800336942) (lf 12416524455) (lf 12416524455)) (node (lf 5302231115) (lf 140752253452300) (lf 5302231115) (lf 5302231115)) (node (lf 811059) (lf 828759094768107568) (lf 811059) (lf 811059))) (node (node (lf 10403045515) (lf 1144026464464650316) (lf 10403045515) (lf 10403045515)) (node (lf 8781442908838841073806) (lf 7600977394952135344186) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027432137) (lf 720657310548230164) (lf 14027432137) (lf 14027432137)) (node (lf 2089087) (lf 140750239809598) (lf 2089087) (lf 2089087))) (node (node (lf 14161207443) (lf 1026916379263352860) (lf 14161207443) (lf 14161207443)) (node (lf 991289) (lf 1135020364117442638) (lf 991289) (lf 991289)) (node (lf 1777879) (lf 990888685111476246) (lf 1777879) (lf 1777879)) (lf 3309867)) (node (node (lf 18143888187405) (lf 95668115734574) (lf 18143888187405) (lf 18143888187405)) (node (lf 139650796044446) (lf 990869992742436876) (lf 139650796044446) (lf 139650796044446)) (node (lf 62129454227529) (lf 792721501656055840) (lf 62129454227529) (lf 62129454227529)) (lf 3391851))) (node (node (node (lf 1089541) (lf 138549069389948) (lf 1089541) (lf 1089541)) (node (lf 1532075) (lf 9298086850338686091310) (lf 1532075) (lf 1532075)) (node (lf 12249124496039062568972) (lf 6936696425724523053070) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8121131109) (lf 990906279042613296) (lf 8121131109) (lf 8121131109))) (node (node (lf 9961593089371192508422) (lf 117655797940229) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 3959857203) (lf 963872582355566650) (lf 3959857203) (lf 3959857203)) (node (lf 14832787605) (lf 1153018271562596372) (lf 14832787605) (lf 14832787605)) (lf 3195139)) (node (node (lf 711652314142883974) (lf 927843783054671900) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 94905178124558541550600218) (lf 9372081014206750490710) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16980353229) (lf 140747555454998) (lf 16980353229) (lf 16980353229)) (lf 3440955)) (node (node (lf 720663361889681550) (lf 102265185321018) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 5570601027) (lf 6493929530858903093260) (lf 5570601027) (lf 5570601027)) (node (lf 109412288176133264657432618) (lf 990896382364074016) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3449251))) (node (node (node (lf 1630343) (lf 963869285229969460) (lf 1630343) (lf 1630343)) (node (lf 12684927117) (lf 9372080992216517935150) (lf 12684927117) (lf 12684927117)) (node (lf 1695823) (lf 1153025967741452302) (lf 1695823) (lf 1695823)) (node (lf 1040503) (lf 7674728341350577111096) (lf 1040503) (lf 1040503))) (node (node (lf 1140973581) (lf 139646903238746) (lf 1140973581) (lf 1140973581)) (node (lf 93091568025198314593337364) (lf 1144016568390189114) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098999269451923604) (lf 1153025968144105492) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 3244303)) (node (node (lf 10268893333) (lf 113255738097692) (lf 10268893333) (lf 10268893333)) (node (lf 4094124085) (lf 1144052852273938552) (lf 4094124085) (lf 4094124085)) (node (lf 17248690337) (lf 1153018271965249562) (lf 17248690337) (lf 17248690337)) (lf 3375437)) (node (node (lf 11476983971) (lf 1026933975342153806) (lf 11476983971) (lf 11476983971)) (node (lf 8412634141899923931268) (lf 6789122472035066576908) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8389501005) (lf 1153049058693939232) (lf 8389501005) (lf 8389501005)) (lf 3473791))) (node (node (node (lf 1253521) (lf 102262634921989) (lf 1253521) (lf 1253521)) (node (lf 34637770711055) (lf 9371873829932193398836) (lf 34637770711055) (lf 34637770711055)) (node (lf 131405532684431) (lf 6493947549655459119124) (lf 131405532684431) (lf 131405532684431)) (node (lf 2072827) (lf 1153030368875036732) (lf 2072827) (lf 2072827))) (node (node (lf 14026940557) (lf 98966650126364) (lf 14026940557) (lf 14026940557)) (node (lf 9002857884217955877012) (lf 1135019264605880396) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 118211661586583) (lf 990876590483390486) (lf 118211661586583) (lf 118211661586583)) (lf 3244315)) (node (node (lf 50031738707987) (lf 139646433181724) (lf 50031738707987) (lf 50031738707987)) (node (lf 516155) (lf 120958628094008) (lf 516155) (lf 516155)) (node (lf 1099008067021611204) (lf 990910675612794906) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3293529)) (node (node (lf 96218610196643) (lf 125354929750116) (lf 96218610196643) (lf 96218610196643)) (node (lf 5973286983) (lf 7674674273965792755724) (lf 5973286983) (lf 5973286983)) (node (lf 1958063) (lf 140748494979108) (lf 1958063) (lf 1958063)) (lf 117653515763717)))) (node (node (node (node (lf 1204357) (lf 112160789856261) (lf 1204357) (lf 1204357)) (node (lf 15637749925) (lf 8412553062806469427246) (lf 15637749925) (lf 15637749925)) (node (lf 13893214411) (lf 6936642382528994508814) (lf 13893214411) (lf 13893214411)) (node (lf 2056437) (lf 990895283926171696) (lf 2056437) (lf 2056437))) (node (node (lf 13624369291) (lf 113255738097671) (lf 13624369291) (lf 13624369291)) (node (lf 1450033) (lf 918836586618650682) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 7674584206371291693076) (lf 6107619411) (lf 6107619411)) (node (lf 14093884496544365527102) (lf 1153049061109858372) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 29139004497941) (lf 1144009971319816220) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524279119913) (lf 9372081009808703979598) (lf 66524279119913) (lf 66524279119913)) (node (lf 1777865) (lf 990893083158052886) (lf 1777865) (lf 1777865)) (lf 3244337)) (node (node (lf 10478020867438799962124) (lf 918833290633904180) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 4228325425) (lf 6124985642184786214924) (lf 4228325425) (lf 4228325425)) (node (lf 15638241449) (lf 7674674284960909033504) (lf 15638241449) (lf 15638241449)) (lf 3408241))) (node (node (node (lf 565253) (lf 810743599364210734) (lf 565253) (lf 565253)) (node (lf 12550758563) (lf 963865985822670894) (lf 12550758563) (lf 12550758563)) (node (lf 114912724033677) (lf 1153011674090078222) (lf 114912724033677) (lf 114912724033677)) (node (lf 7852564533) (lf 1153040263674527792) (lf 7852564533) (lf 7852564533))) (node (node (lf 113809185431691) (lf 1144031962022789206) (lf 113809185431691) (lf 113809185431691)) (node (lf 12148170915) (lf 1026922976333479994) (lf 12148170915) (lf 12148170915)) (node (lf 14832836757) (lf 7969822183543728963604) (lf 14832836757) (lf 14832836757)) (lf 3514795)) (node (node (lf 963857191810515078) (lf 102262098051100) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 105016045559979) (lf 8053981274) (lf 105016045559979) (lf 105016045559979)) (node (lf 69825364418639) (lf 6936696432321592819738) (lf 69825364418639) (lf 69825364418639)) (lf 3350935)) (node (node (lf 855771350710796430) (lf 1135009371282964538) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 14161600707) (lf 5903651734897633214476) (lf 14161600707) (lf 14161600707)) (node (lf 2056431) (lf 990899680899006496) (lf 2056431) (lf 2056431)) (lf 3219847))) (node (node (node (lf 335897) (lf 98964972961844) (lf 335897) (lf 335897)) (node (lf 1062952877965000868) (lf 837768492777685044) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 52232238784527) (lf 1153040261392826382) (lf 52232238784527) (lf 52232238784527)) (node (lf 2023639) (lf 8560226100085774745656) (lf 2023639) (lf 2023639))) (node (node (lf 2214731789) (lf 125352379449351) (lf 2214731789) (lf 2214731789)) (node (lf 103915996995749) (lf 8412679180088710447180) (lf 103915996995749) (lf 103915996995749)) (node (lf 48934106587159) (lf 1153040261795479572) (lf 48934106587159) (lf 48934106587159)) (lf 3178773)) (node (node (lf 10805780629) (lf 1135020364117164060) (lf 10805780629) (lf 10805780629)) (node (lf 68723570860085) (lf 138003474497562) (lf 68723570860085) (lf 68723570860085)) (node (lf 140752254009504) (lf 990893083426488346) (lf 140752254009504) (lf 140752254009504)) (lf 3457359)) (node (node (lf 55528894275619) (lf 1144027565653999694) (lf 55528894275619) (lf 55528894275619)) (node (lf 98530627489893313900199942) (lf 990879888347234316) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16980484301) (lf 990888686051000356) (lf 16980484301) (lf 16980484301)) (lf 102263507337223))) (node (node (node (lf 1646745) (lf 1144016568860000314) (lf 1646745) (lf 1646745)) (node (lf 97318524510351) (lf 9298122882434240004148) (lf 97318524510351) (lf 97318524510351)) (node (lf 1071971074416623758) (lf 7969687075554907602964) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1711436586065756268) (lf 1044956072446328892) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 7674638256168252850316) (lf 117658348077084) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3825524759) (lf 8412679181188222074958) (lf 3825524759) (lf 3825524759)) (node (lf 1108004270019068054) (lf 7010483406417541988374) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3211553)) (node (node (lf 102815008776331) (lf 1144039658134208540) (lf 102815008776331) (lf 102815008776331)) (node (lf 1040447) (lf 138003474776124) (lf 1040447) (lf 1040447)) (node (lf 1099008066820014244) (lf 140752253567002) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3473755)) (node (node (lf 2751782949) (lf 138549069316208) (lf 2751782949) (lf 2751782949)) (node (lf 5973352521) (lf 846753702068322316) (lf 5973352521) (lf 5973352521)) (node (lf 62129454063665) (lf 990893084231794726) (lf 62129454063665) (lf 62129454063665)) (lf 9060433948))))) (node (node (node (node (node (lf 286725) (lf 8053293063) (lf 286725) (lf 286725)) (node (lf 3825541157) (lf 6862999539014284247086) (lf 3825541157) (lf 3825541157)) (node (lf 14564270279) (lf 1153025967607234572) (lf 14564270279) (lf 14564270279)) (node (lf 958563) (lf 990899681301659686) (lf 958563) (lf 958563))) (node (node (lf 1812045835) (lf 112156226453509) (lf 1812045835) (lf 1812045835)) (node (lf 131403519221903) (lf 1135006070466101300) (lf 131403519221903) (lf 131403519221903)) (node (lf 62127843418185) (lf 6125039689778361270292) (lf 62127843418185) (lf 62127843418185)) (node (lf 141304224719037) (lf 1153029269497610302) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 5570224147) (lf 138549069316124) (lf 5570224147) (lf 5570224147)) (node (lf 11437512781245633052694) (lf 1026933971449757774) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 66526426882073) (lf 6789140491931134230550) (lf 66526426882073) (lf 66526426882073)) (lf 3195173)) (node (node (lf 837756402512576650) (lf 139646433427484) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8523341871) (lf 140751447810128) (lf 8523341871) (lf 8523341871)) (node (lf 16577519783) (lf 8560027928508030550048) (lf 16577519783) (lf 16577519783)) (lf 3514795))) (node (node (node (lf 1204363) (lf 117658348462166) (lf 1204363) (lf 1204363)) (node (lf 3154468899) (lf 7896125293534955274286) (lf 3154468899) (lf 3154468899)) (node (lf 927853687049044106) (lf 990874390923231246) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2023603) (lf 1153025970023153712) (lf 2023603) (lf 2023603))) (node (node (lf 9887797105876965343236) (lf 113257751363591) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7583703057) (lf 8412643141396086767674) (lf 7583703057) (lf 7583703057)) (node (lf 1728707) (lf 6936768486617095995412) (lf 1728707) (lf 1728707)) (node (lf 1153061709118619886) (lf 140752254009424) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 12147925139) (lf 98962086723612) (lf 12147925139) (lf 12147925139)) (node (lf 101716906541208) (lf 1144031961552732246) (lf 101716906541208) (lf 101716906541208)) (node (lf 12765696389844703002650) (lf 1153025968278323222) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3522869)) (node (node (lf 88521357582479) (lf 98966650617908) (lf 88521357582479) (lf 88521357582479)) (node (lf 4094042145) (lf 7674512144379207122956) (lf 4094042145) (lf 4094042145)) (node (lf 892971) (lf 1153022670414479392) (lf 892971) (lf 892971)) (lf 3391859))) (node (node (node (lf 122887) (lf 95666437832750) (lf 122887) (lf 122887)) (node (lf 11476967565) (lf 1135002771931217966) (lf 11476967565) (lf 11476967565)) (node (lf 130306960629901) (lf 1153018271159943182) (lf 130306960629901) (lf 130306960629901)) (node (lf 16443547829) (lf 7674692312553558081592) (lf 16443547829) (lf 16443547829))) (node (node (lf 113811198828687) (lf 8053800965) (lf 113811198828687) (lf 113811198828687)) (node (lf 1482805) (lf 1026922977675739194) (lf 1482805) (lf 1482805)) (node (lf 14832672917) (lf 7674692292762348781588) (lf 14832672917) (lf 14832672917)) (lf 3227913)) (node (node (lf 5972893719) (lf 963882476215304220) (lf 5972893719) (lf 5972893719)) (node (lf 105015911276699) (lf 1144052852273938522) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832836769) (lf 1153009475872096282) (lf 14832836769) (lf 14832836769)) (lf 3522881)) (node (node (lf 10805829777) (lf 1026932875830526028) (lf 10805829777) (lf 10805829777)) (node (lf 11953940559313576148996) (lf 7674539165976971395084) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1126030764565676202) (lf 936836689732173856) (lf 1126030764565676202) (lf 1126030764565676202)) (lf 3473789))) (node (node (node (lf 1253511) (lf 102263507599418) (lf 1253511) (lf 1253511)) (node (lf 1433647) (lf 7896125296833490157620) (lf 1433647) (lf 1433647)) (node (lf 100949364644899552838074382) (lf 6124994653782087483412) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13872496543863466033208) (lf 1044956072177893432) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 5436219409) (lf 139646903238768) (lf 5436219409) (lf 5436219409)) (node (lf 101716973625493) (lf 112157702963276) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232641372183) (lf 1153049057888632852) (lf 52232641372183) (lf 52232641372183)) (lf 3162391)) (node (node (lf 14564139161) (lf 117655797940252) (lf 14564139161) (lf 14564139161)) (node (lf 68723570810909) (lf 936838890701586468) (lf 68723570810909) (lf 68723570810909)) (node (lf 1876069) (lf 1153024869035114522) (lf 1876069) (lf 1876069)) (lf 3162451)) (node (node (lf 15369281699) (lf 1135024764445753430) (lf 15369281699) (lf 15369281699)) (node (lf 13893165251) (lf 7010510422517748121612) (lf 13893165251) (lf 13893165251)) (node (lf 7584211023) (lf 1153022670682914852) (lf 7584211023) (lf 7584211023)) (lf 95666437472284)))) (node (node (node (node (lf 548871) (lf 139646432673799) (lf 548871) (lf 548871)) (node (lf 7046897705) (lf 810743598491795502) (lf 7046897705) (lf 7046897705)) (node (lf 15638077641) (lf 1153040261258608652) (lf 15638077641) (lf 15638077641)) (node (lf 974931) (lf 7231952435987167510576) (lf 974931) (lf 974931))) (node (node (lf 10403029131) (lf 112159112429644) (lf 10403029131) (lf 10403029131)) (node (lf 131404458745999) (lf 1135006070466347060) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027448525) (lf 7674566191972782178324) (lf 14027448525) (lf 14027448525)) (node (lf 9445872513900345131196) (lf 1153040264614051902) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14161191059) (lf 927837185984806940) (lf 14161191059) (lf 14161191059)) (node (lf 466997) (lf 1144027563506221134) (lf 466997) (lf 466997)) (node (lf 12691900403601495359512) (lf 6789194535126662774806) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3227943)) (node (node (lf 15944730714125) (lf 918829992099020846) (lf 15944730714125) (lf 15944730714125)) (node (lf 140200551768223) (lf 5903597691702104670220) (lf 140200551768223) (lf 140200551768223)) (node (lf 135255903748262) (lf 6936768493214165762080) (lf 135255903748262) (lf 135255903748262)) (lf 3506533))) (node (node (node (lf 1597587) (lf 10604290160) (lf 1597587) (lf 1597587)) (node (lf 10994520702000933650442) (lf 927837186790375470) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12249124497688531386436) (lf 990876589946519566) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1126035163149123762) (lf 1153029268558086192) (lf 1126035163149123762) (lf 1126035163149123762))) (node (node (lf 918813498284261508) (lf 1026938371710943318) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 97318457376912) (lf 9371873833230728282170) (lf 97318457376912) (lf 97318457376912)) (node (lf 14564352197) (lf 990888684977258516) (lf 14564352197) (lf 14564352197)) (node (lf 17249067261) (lf 140751984640088) (lf 17249067261) (lf 17249067261))) (node (node (lf 10256777027746147745798) (lf 1135006070465789980) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 33539064422427) (lf 1144031961552912470) (lf 33539064422427) (lf 33539064422427)) (node (lf 1810637) (lf 990910675344359446) (lf 1810637) (lf 1810637)) (lf 3473719)) (node (node (lf 105014032031895) (lf 918836589168787514) (lf 105014032031895) (lf 105014032031895)) (node (lf 1441185969645944864) (lf 1153002877862707212) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 811083) (lf 8560136014899087638560) (lf 811083) (lf 811083)) (lf 3375481))) (node (node (node (lf 1171591) (lf 95666438078510) (lf 1171591) (lf 1171591)) (node (lf 12685025421) (lf 1135002771931398190) (lf 12685025421) (lf 12685025421)) (node (lf 8707854109071898132620) (lf 1153024868229808142) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8121147479) (lf 990896383974686776) (lf 8121147479) (lf 8121147479))) (node (node (lf 7600842271574581174406) (lf 138547391594586) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 31339638464533) (lf 1135009369001164858) (lf 31339638464533) (lf 31339638464533)) (node (lf 990910679371776148) (lf 1153024868632461332) (lf 990910679371776148) (lf 990910679371776148)) (lf 3244301)) (node (node (lf 3825475609) (lf 1135019264605519900) (lf 3825475609) (lf 3825475609)) (node (lf 9224218816401005428890) (lf 138546787582064) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 17248755921) (lf 990883187821690906) (lf 17248755921) (lf 17248755921)) (lf 3227975)) (node (node (lf 11208532131) (lf 1144026466142371916) (lf 11208532131) (lf 11208532131)) (node (lf 13758963909) (lf 6051252709085342334988) (lf 13758963909) (lf 13758963909)) (node (lf 7584194637) (lf 1044956070567280672) (lf 7584194637) (lf 7584194637)) (lf 3383707))) (node (node (node (lf 1253509) (lf 102262098051077) (lf 1253509) (lf 1253509)) (node (lf 26941189316623) (lf 927840486801653812) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858267791) (lf 990874391325884436) (lf 114912858267791) (lf 114912858267791)) (node (lf 1040507) (lf 990896384243122236) (lf 1040507) (lf 1040507))) (node (node (lf 14026940559) (lf 1144052852743716988) (lf 14026940559) (lf 14026940559)) (node (lf 9002857885867424759972) (lf 112158240014412) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804250415303) (lf 6493947550754970746902) (lf 135804250415303) (lf 135804250415303)) (lf 3293463)) (node (node (lf 32437539397643) (lf 7516930076) (lf 32437539397643) (lf 32437539397643)) (node (lf 16980091061) (lf 138003474677808) (lf 16980091061) (lf 16980091061)) (node (lf 130307766132933) (lf 990900780007997466) (lf 130307766132933) (lf 130307766132933)) (lf 3211609)) (node (node (lf 8412526037914533249156) (lf 10604183642) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1646665) (lf 990888684440387596) (lf 1646665) (lf 1646665)) (node (lf 7449731119) (lf 1153025969217847332) (lf 7449731119) (lf 7449731119)) (lf 102263641554972)))) (node (node (node (node (lf 548883) (lf 98966650806324) (lf 548883) (lf 548883)) (node (lf 15637749927) (lf 7600896323561772761134) (lf 15637749927) (lf 15637749927)) (node (lf 5167996995) (lf 140746884366348) (lf 5167996995) (lf 5167996995)) (node (lf 679987) (lf 8560118009296671146032) (lf 679987) (lf 679987))) (node (node (lf 11476787339) (lf 963883578881130574) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959783715651726) (lf 7896125300132025040954) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027432081) (lf 8560009907512451268628) (lf 14027432081) (lf 14027432081)) (node (lf 14093884496544902529118) (lf 1153049060707205182) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12013756563) (lf 95665028186140) (lf 12013756563) (lf 12013756563)) (node (lf 8120639529) (lf 1144027563506401358) (lf 8120639529) (lf 8120639529)) (node (lf 14564384969) (lf 1153018271696814102) (lf 14564384969) (lf 14564384969)) (lf 3359023)) (node (node (lf 33537319477269) (lf 95668115800110) (lf 33537319477269) (lf 33537319477269)) (node (lf 139650795946142) (lf 5682263784414951669772) (lf 139650795946142) (lf 139650795946142)) (node (lf 66528037642313) (lf 8560081971703559094304) (lf 66528037642313) (lf 66528037642313)) (lf 3457387))) (node (node (node (lf 106501) (lf 138549069406332) (lf 106501) (lf 106501)) (node (lf 1400971) (lf 9371873826633658515502) (lf 1400971) (lf 1400971)) (node (lf 114912724082829) (lf 7674566188674247294990) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121131061) (lf 936845485825196080) (lf 8121131061) (lf 8121131061))) (node (node (lf 81605370723237347941498886) (lf 117656670634070) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 483379) (lf 963872582892437562) (lf 483379) (lf 483379)) (node (lf 14161584277) (lf 6936804515414115024916) (lf 14161584277) (lf 14161584277)) (lf 3260675)) (node (node (lf 7895918115861830975622) (lf 963872580610506780) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 94905178115550791936065562) (lf 125351842578522) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 52232909938767) (lf 6125039693076896153626) (lf 52232909938767) (lf 52232909938767)) (lf 3473723)) (node (node (lf 855771900802187414) (lf 1026922980225876026) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 13356277955) (lf 7010438364923710062604) (lf 13356277955) (lf 13356277955)) (node (lf 1958125) (lf 855771896439357472) (lf 1958125) (lf 1958125)) (lf 3473785))) (node (node (node (lf 204807) (lf 1026919680013271092) (lf 204807) (lf 204807)) (node (lf 15906349221) (lf 7527109350565335220276) (lf 15906349221) (lf 15906349221)) (node (lf 44535523139599) (lf 1153029266276384782) (lf 44535523139599) (lf 44535523139599)) (node (lf 974935) (lf 1153029269094957112) (lf 974935) (lf 974935))) (node (node (lf 2214731791) (lf 139646433181703) (lf 2214731791) (lf 2214731791)) (node (lf 93091568025196665124454420) (lf 9372080998813587701818) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1098999269854576788) (lf 990900779605344276) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 3260687)) (node (node (lf 10805780631) (lf 1026933971449659420) (lf 10805780631) (lf 10805780631)) (node (lf 4094124061) (lf 138003474382860) (lf 4094124061) (lf 4094124061)) (node (lf 140752254075088) (lf 6936804518712649908250) (lf 140752254075088) (lf 140752254075088)) (lf 3391821)) (node (node (lf 12013854883) (lf 113260301779022) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 6936696424625011425292) (lf 1630279) (lf 1630279)) (node (lf 16980484325) (lf 7674593222366639472676) (lf 16980484325) (lf 16980484325)) (lf 3506559))) (node (node (node (lf 1384593) (lf 102263507845178) (lf 1384593) (lf 1384593)) (node (lf 91277957943850287122169894) (lf 963869282344288308) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1071971074416656582) (lf 6789095454835348815892) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2089211) (lf 1153035866433257532) (lf 2089211) (lf 2089211))) (node (node (lf 11879587985) (lf 102265185058844) (lf 11879587985) (lf 11879587985)) (node (lf 9002857885867424645268) (lf 1144026463994839116) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804116066455) (lf 6125039690877872898070) (lf 135804116066455) (lf 135804116066455)) (lf 3277083)) (node (node (lf 50031738707979) (lf 125351842578460) (lf 50031738707979) (lf 50031738707979)) (node (lf 4228341807) (lf 138003474743352) (lf 4228341807) (lf 4228341807)) (node (lf 1099008067021611172) (lf 1153040262198132762) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3359067)) (node (node (lf 11745419427) (lf 1135032461027147876) (lf 11745419427) (lf 11745419427)) (node (lf 5436416069) (lf 990893082486964236) (lf 5436416069) (lf 5436416069)) (node (lf 17114718415) (lf 1153049058962374692) (lf 17114718415) (lf 17114718415)) (lf 117656670355484)))) (node (node (node (node (lf 1335429) (lf 112160790323276) (lf 1335429) (lf 1335429)) (node (lf 12416589993) (lf 837765195719196718) (lf 12416589993) (lf 12416589993)) (node (lf 13758980291) (lf 7674512145478718750734) (lf 13758980291) (lf 13758980291)) (node (lf 2007251) (lf 8560136023695180660784) (lf 2007251) (lf 2007251))) (node (node (lf 7453250302387237781643) (lf 1026933973664432206) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3288719401) (lf 9298077849736501100602) (lf 3288719401) (lf 3288719401)) (node (lf 6107586627) (lf 990882087907393556) (lf 6107586627) (lf 6107586627)) (node (lf 115457101795695841518534718) (lf 1153035867104346182) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 83417800140907063963435012) (lf 837768490630152220) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8120639513) (lf 1026938369496268886) (lf 8120639513) (lf 8120639513)) (node (lf 1777817) (lf 1153022669743390742) (lf 1777817) (lf 1777817)) (lf 3309873)) (node (node (lf 10478020865789331144716) (lf 927840489888661556) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4228325409) (lf 6493920523659648335884) (lf 4228325409) (lf 4228325409)) (node (lf 128108407095464) (lf 7969822190140798730272) (lf 128108407095464) (lf 128108407095464)) (lf 3441009))) (node (node (node (lf 1155205) (lf 837765197128482862) (lf 1155205) (lf 1155205)) (node (lf 12550758539) (lf 9298122879135705120814) (lf 12550758539) (lf 12550758539)) (node (lf 121510062301325) (lf 990883187016384526) (lf 121510062301325) (lf 121510062301325)) (node (lf 16980549861) (lf 1044956071641022512) (lf 16980549861) (lf 16980549861))) (node (node (lf 96217938927759) (lf 1144031961552699399) (lf 96217938927759) (lf 96217938927759)) (node (lf 12148170899) (lf 102262098313274) (lf 12148170899) (lf 12148170899)) (node (lf 16443449541) (lf 990893083023835156) (lf 16443449541) (lf 16443449541)) (lf 3547567)) (node (node (lf 1253401) (lf 102262634922012) (lf 1253401) (lf 1253401)) (node (lf 105016045559963) (lf 138546787516506) (lf 105016045559963) (lf 105016045559963)) (node (lf 1576312102422495310) (lf 7674566195271317061658) (lf 1576312102422495310) (lf 1576312102422495310)) (lf 3375425)) (node (node (lf 1318945) (lf 1144016570537721914) (lf 1318945) (lf 1318945)) (node (lf 945866985711370435) (lf 6125012663782550487052) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 1958091) (lf 8560172043696106668064) (lf 1958091) (lf 1958091)) (lf 3375485))) (node (node (node (lf 598041) (lf 98964099989511) (lf 598041) (lf 598041)) (node (lf 1062946280492531852) (lf 837768494254080052) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 52232104501263) (lf 140747018584078) (lf 52232104501263) (lf 52232104501263)) (node (lf 66528306077785) (lf 1153035866164822072) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3288473613) (lf 1135032459349426276) (lf 3288473613) (lf 3288473613)) (node (lf 103915996995733) (lf 963882477960216652) (lf 103915996995733) (lf 103915996995733)) (node (lf 52232775721031) (lf 120956211937300) (lf 52232775721031) (lf 52232775721031)) (lf 3195157)) (node (node (lf 12416393365) (lf 1144027563506122780) (lf 12416393365) (lf 12416393365)) (node (lf 68723570860061) (lf 846764697520144416) (lf 68723570860061) (lf 68723570860061)) (node (lf 140751985574048) (lf 1153022670011826202) (lf 140751985574048) (lf 140751985574048)) (lf 3178833)) (node (node (lf 10773132748219717271556) (lf 117658348109910) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 12027664488512367419398) (lf 720652912501719052) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 2072813) (lf 1153018272636338212) (lf 2072813) (lf 2072813)) (lf 10603429893))) (node (node (node (lf 1646761) (lf 1144016568994218042) (lf 1646761) (lf 1646761)) (node (lf 105015240155303) (lf 9371909858729212428340) (lf 105015240155303) (lf 105015240155303)) (node (lf 1071970524325265550) (lf 990876590349172756) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 14020088513050675347516) (lf 140752253845564) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1204243) (lf 10603937820) (lf 1204243) (lf 1204243)) (node (lf 4228276247) (lf 963883577471844430) (lf 4228276247) (lf 4228276247)) (node (lf 9076770979996205891734) (lf 7674566193072293806102) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3244321)) (node (node (lf 86871821664394) (lf 8053981212) (lf 86871821664394) (lf 86871821664394)) (node (lf 8523341871) (lf 140750105632828) (lf 8523341871) (lf 8523341871)) (node (lf 16040927431) (lf 140747823890458) (lf 16040927431) (lf 16040927431)) (lf 3490139)) (node (node (lf 3288670247) (lf 139648580960368) (lf 3288670247) (lf 3288670247)) (node (lf 7047094345) (lf 1153024868095590412) (lf 7047094345) (lf 7047094345)) (node (lf 13577312605488510992464) (lf 1153022670817132582) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 125353386082332))))) (node (node (node (node (node (lf 548869) (lf 9060679708) (lf 548869) (lf 548869)) (node (lf 7046766629) (lf 7896017207143898185774) (lf 7046766629) (lf 7046766629)) (node (lf 15638012103) (lf 990900779068473356) (lf 15638012103) (lf 15638012103)) (node (lf 958547) (lf 990906278371524646) (lf 958547) (lf 958547))) (node (node (lf 1812062219) (lf 112159112249420) (lf 1812062219) (lf 1812062219)) (node (lf 105015105904807) (lf 1144013269855060020) (lf 105015105904807) (lf 105015105904807)) (node (lf 62127843418129) (lf 6493974571253223391252) (lf 62127843418129) (lf 62127843418129)) (node (lf 141304224653501) (lf 990906279982137406) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10134659219) (lf 139648580960284) (lf 10134659219) (lf 10134659219)) (node (lf 11437512784544570589206) (lf 113257214591054) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 1549304248486510664) (lf 6936714444521079078934) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 3227941)) (node (node (lf 18143888236565) (lf 1144052852273938460) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911243935) (lf 140754334384208) (lf 105015911243935) (lf 105015911243935)) (node (lf 135255904026822) (lf 7010510433512864399392) (lf 135255904026822) (lf 135255904026822)) (lf 3391845))) (node (node (node (lf 1335435) (lf 117658348478550) (lf 1335435) (lf 1335435)) (node (lf 3959808043) (lf 918829987535618094) (lf 3959808043) (lf 3959808043)) (node (lf 1679437) (lf 1153003977508569102) (lf 1679437) (lf 1679437)) (node (lf 2056403) (lf 7674728336952530599984) (lf 2056403) (lf 2056403))) (node (node (lf 9731940491) (lf 1135020364721520718) (lf 9731940491) (lf 9731940491)) (node (lf 11216124826914795094032) (lf 927843785336537146) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1728659) (lf 7231916391796985692180) (lf 1728659) (lf 1728659)) (node (lf 1153061709118619838) (lf 140751447769168) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 12147957909) (lf 1026919677798285340) (lf 12147957909) (lf 12147957909)) (node (lf 12416516248) (lf 9371972927815693402198) (lf 12416516248) (lf 12416516248)) (node (lf 12765696389844702937114) (lf 1153029266813255702) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3359031)) (node (node (lf 105014166282391) (lf 98966650683444) (lf 105014166282391) (lf 105014166282391)) (node (lf 3825606689) (lf 7969660049559096819724) (lf 3825606689) (lf 3825606689)) (node (lf 909411) (lf 7674692299359418548256) (lf 909411) (lf 909411)) (lf 3424627))) (node (node (node (lf 188423) (lf 1026916381478387758) (lf 188423) (lf 188423)) (node (lf 12684976269) (lf 1144009971320176686) (lf 12684976269) (lf 12684976269)) (node (lf 8707854109071898132676) (lf 7674674275065304383502) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2007221) (lf 990895284463042616) (lf 2007221) (lf 2007221))) (node (node (lf 6420178585566483398790) (lf 8926462042) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 31339638579237) (lf 9298185936127558189114) (lf 31339638579237) (lf 31339638579237)) (node (lf 16443482261) (lf 990895282047123476) (lf 16443482261) (lf 16443482261)) (lf 3260681)) (node (node (lf 2214797333) (lf 112156226453532) (lf 2214797333) (lf 2214797333)) (node (lf 9224227824150620029098) (lf 125352379547748) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 17248788689) (lf 990882088310046746) (lf 17248788689) (lf 17248788689)) (lf 3547567)) (node (node (lf 88521290481808) (lf 112160790151244) (lf 88521290481808) (lf 88521290481808)) (node (lf 13758931139) (lf 7969687071156861091852) (lf 13758931139) (lf 13758931139)) (node (lf 1941613) (lf 8560226086891635212320) (lf 1941613) (lf 1941613)) (lf 3506557))) (node (node (node (lf 1384583) (lf 102260621656071) (lf 1384583) (lf 1384583)) (node (lf 34637904994347) (lf 918833286070501428) (lf 34637904994347) (lf 34637904994347)) (node (lf 114912858300615) (lf 6493929535256949604372) (lf 114912858300615) (lf 114912858300615)) (node (lf 13872496543862660726840) (lf 140752253812792) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 9731956877) (lf 138547391594616) (lf 9731956877) (lf 9731956877)) (node (lf 134702591025301) (lf 112158239834188) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215151174) (lf 5903651740395191353366) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3211543)) (node (node (lf 1269787) (lf 1135024762163740700) (lf 1269787) (lf 1269787)) (node (lf 12685107381) (lf 936839988602601510) (lf 12685107381) (lf 12685107381)) (node (lf 57731139018789) (lf 990896381961420826) (lf 57731139018789) (lf 57731139018789)) (lf 3359063)) (node (node (lf 12148088997) (lf 1144031963700510806) (lf 12148088997) (lf 12148088997)) (node (lf 14430036163) (lf 990883186882166796) (lf 14430036163) (lf 14430036163)) (node (lf 7584210991) (lf 7674692301558441803812) (lf 7584210991) (lf 7584210991)) (lf 95666571690012)))) (node (node (node (node (lf 155659) (lf 139647037456412) (lf 155659) (lf 155659)) (node (lf 11342766245) (lf 9297969756748374245422) (lf 11342766245) (lf 11342766245)) (node (lf 15638143177) (lf 120955675066380) (lf 15638143177) (lf 15638143177)) (node (lf 974899) (lf 7674674293757002055728) (lf 974899) (lf 974899))) (node (node (lf 11476770955) (lf 112159112495180) (lf 11476770955) (lf 11476770955)) (node (lf 7010555477762724118670) (lf 1144013269855305780) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027448521) (lf 7969714097152671875092) (lf 14027448521) (lf 14027448521)) (node (lf 9445872513900345000124) (lf 120959030509630) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10403111059) (lf 963865983540641820) (lf 10403111059) (lf 10403111059)) (node (lf 8120639541) (lf 9371972923417646891086) (lf 8120639541) (lf 8120639541)) (node (lf 12691900403601495359512) (lf 7231916392896497319958) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3260711)) (node (node (lf 33537051025429) (lf 927837191353778222) (lf 33537051025429) (lf 33537051025429)) (node (lf 105015844126878) (lf 7010402336126691033100) (lf 105015844126878) (lf 105015844126878)) (node (lf 1908841) (lf 7674638256163890004000) (lf 1908841) (lf 1908841)) (lf 3260777))) (node (node (node (lf 1597603) (lf 10604306544) (lf 1597603) (lf 1597603)) (node (lf 1433771) (lf 927837188266770478) (lf 1433771) (lf 1433771)) (node (lf 100344827885064449117683724) (lf 1153006176531857422) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 2007157) (lf 7674737344151785357360) (lf 2007157) (lf 2007157))) (node (node (lf 1171471) (lf 117656670568534) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 963872580879171642) (lf 1466419) (lf 1466419)) (node (lf 14564352149) (lf 792714904586289172) (lf 14564352149) (lf 14564352149)) (node (lf 17249059068) (lf 140753059414120) (lf 17249059068) (lf 17249059068))) (node (node (lf 118208171548823) (lf 1144013269854748700) (lf 118208171548823) (lf 118208171548823)) (node (lf 94905178124558541550665770) (lf 1135024762164019286) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 2072797) (lf 1153040261929697302) (lf 2072797) (lf 2072797)) (lf 3359035)) (node (node (lf 105014032031887) (lf 927843788423544890) (lf 105014032031887) (lf 105014032031887)) (node (lf 1441184869865881632) (lf 5903633720499123699724) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 811051) (lf 1153024869437767712) (lf 811051) (lf 811051)) (lf 3408249))) (node (node (node (lf 1237127) (lf 1135002772535476270) (lf 1237127) (lf 1237127)) (node (lf 15906349233) (lf 1135002771931463726) (lf 15906349233) (lf 15906349233)) (node (lf 8707854107422429315212) (lf 7231979438893234110478) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 991351) (lf 855785090578890808) (lf 991351) (lf 991351))) (node (node (lf 7600842271574514024582) (lf 138546787336199) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 33538661720085) (lf 1144016568390123578) (lf 33538661720085) (lf 33538661720085)) (node (lf 1098999269854691476) (lf 7674701299961603538964) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 3162383)) (node (node (lf 5972959257) (lf 1144026463994478620) (lf 5972959257) (lf 5972959257)) (node (lf 9224227823600260169882) (lf 139646433427568) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14564335777) (lf 6936768489915630878746) (lf 14564335777) (lf 14564335777)) (lf 3260743)) (node (node (lf 11476967587) (lf 963883580558852174) (lf 11476967587) (lf 11476967587)) (node (lf 15369576645) (lf 6125039685380314759180) (lf 15369576645) (lf 15369576645)) (node (lf 8389501029) (lf 140752253616160) (lf 8389501029) (lf 8389501029)) (lf 3408255))) (node (node (node (lf 1384581) (lf 102263507779642) (lf 1384581) (lf 1384581)) (node (lf 34637904994319) (lf 927840487338524724) (lf 34637904994319) (lf 34637904994319)) (node (lf 131405666967695) (lf 5903651739295679725588) (lf 131405666967695) (lf 131405666967695)) (node (lf 1007707) (lf 1153025970828460092) (lf 1007707) (lf 1007707))) (node (node (lf 10805715085) (lf 1144052852877934716) (lf 10805715085) (lf 10805715085)) (node (lf 9002857885867424759956) (lf 1135019264605814860) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441649815) (lf 6789095455934860443670) (lf 119311441649815) (lf 119311441649815)) (lf 3326231)) (node (node (lf 50029725442059) (lf 8053800988) (lf 50029725442059) (lf 50029725442059)) (node (lf 138551150198964) (lf 140754334122032) (lf 138551150198964) (lf 138551150198964)) (node (lf 134705812644005) (lf 990906277566218266) (lf 134705812644005) (lf 134705812644005)) (lf 3227993)) (node (node (lf 1368103) (lf 138549069316186) (lf 1368103) (lf 1368103)) (node (lf 4899528773) (lf 1153018271025725452) (lf 4899528773) (lf 4899528773)) (node (lf 2089199) (lf 1044956070835716132) (lf 2089199) (lf 2089199)) (lf 112159112134684)))) (node (node (node (node (lf 77978150488493595035746308) (lf 102265185673274) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879653541) (lf 7896044228741662457902) (lf 11879653541) (lf 11879653541)) (node (lf 6107537483) (lf 1153049057351761932) (lf 6107537483) (lf 6107537483)) (node (lf 111830139851395718072385586) (lf 1153022671488221232) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 13624270987) (lf 113255738097669) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959783715618958) (lf 918836584605384762) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 941365585509941392) (lf 1153009475469443092) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 14093884496544902529086) (lf 1153040265016705092) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14161240211) (lf 95665565057052) (lf 14161240211) (lf 14161240211)) (node (lf 8120639513) (lf 1135020364117508174) (lf 8120639513) (lf 8120639513)) (node (lf 14564384969) (lf 6936804516513626652694) (lf 14564384969) (lf 14564384969)) (lf 3457327)) (node (node (lf 33537319477261) (lf 1135002774213197870) (lf 33537319477261) (lf 33537319477261)) (node (lf 4228358201) (lf 5903624713299868942348) (lf 4228358201) (lf 4228358201)) (node (lf 66528037642281) (lf 1153018272367902752) (lf 66528037642281) (lf 66528037642281)) (lf 3285391))) (node (node (node (lf 172037) (lf 139648581017726) (lf 172037) (lf 172037)) (node (lf 12550791339) (lf 963865983809404974) (lf 12550791339) (lf 12550791339)) (node (lf 112713566560397) (lf 1153009475066789902) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389566565) (lf 8560226095687728234544) (lf 8389566565) (lf 8389566565))) (node (node (lf 9961593105863934074886) (lf 117655797940231) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 417827) (lf 9298122885732774887482) (lf 417827) (lf 417827)) (node (lf 14832836805) (lf 7305739396888977145876) (lf 14832836805) (lf 14832836805)) (lf 3293443)) (node (node (lf 963853893275631750) (lf 102260621656092) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 94905178124557991190806554) (lf 1135032458745249882) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 69825364451415) (lf 6493974574551758274586) (lf 69825364451415) (lf 69825364451415)) (lf 3506491)) (node (node (lf 855771900802187406) (lf 102265185501242) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 13624713411) (lf 990874390789013516) (lf 13624713411) (lf 13624713411)) (node (lf 1941707) (lf 1153025968949411872) (lf 1941707) (lf 1941707)) (lf 3539321))) (node (node (node (lf 335879) (lf 1026919677798285319) (lf 335879) (lf 335879)) (node (lf 15906349197) (lf 7600896326860307644468) (lf 15906349197) (lf 15906349197)) (node (lf 52232238784583) (lf 1153030365788028942) (lf 52232238784583) (lf 52232238784583)) (node (lf 2089207) (lf 1153030368606601272) (lf 2089207) (lf 2089207))) (node (node (lf 3288473615) (lf 125353251962980) (lf 3288473615) (lf 3288473615)) (node (lf 103916265447603) (lf 927853681478058060) (lf 103916265447603) (lf 103916265447603)) (node (lf 1761367) (lf 990906277163565076) (lf 1761367) (lf 1761367)) (lf 3293455)) (node (node (lf 12416393367) (lf 113257214492700) (lf 12416393367) (lf 12416393367)) (node (lf 8389107771) (lf 140754333843470) (lf 8389107771) (lf 8389107771)) (node (lf 120960776274080) (lf 7010591495007622332442) (lf 120960776274080) (lf 120960776274080)) (lf 3457357)) (node (node (lf 801734203301724323) (lf 113260301844558) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 47834058006599) (lf 7674566187574735667212) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906676941) (lf 990883188492779556) (lf 15906676941) (lf 15906676941)) (lf 3539327))) (node (node (node (lf 1646737) (lf 102262634921991) (lf 1646737) (lf 1646737)) (node (lf 91277957943850287122169870) (lf 963869283820683316) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 936862535504150670) (lf 6936669407425293664276) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2056379) (lf 1153040264479834172) (lf 2056379) (lf 2056379))) (node (node (lf 14027071633) (lf 112160789856284) (lf 14027071633) (lf 14027071633)) (node (lf 4228325415) (lf 9372081008709192351820) (lf 4228325415) (lf 4228325415)) (node (lf 1108004270019068102) (lf 6493974572352735019030) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3490077)) (node (node (lf 10404224881745549475850) (lf 125352379449372) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 8523341883) (lf 140749837197368) (lf 8523341883) (lf 8523341883)) (node (lf 1062977070777794724) (lf 120956614590490) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3391835)) (node (node (lf 783718705347707014) (lf 1144039660281905252) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5973286981) (lf 1153022669072302092) (lf 5973286981) (lf 5973286981)) (node (lf 17114718383) (lf 990888686185218086) (lf 17114718383) (lf 17114718383)) (lf 117653515763719)))) (node (node (node (node (lf 1597573) (lf 112160790339660) (lf 1597573) (lf 1597573)) (node (lf 15637815465) (lf 837765196256067630) (lf 15637815465) (lf 15637815465)) (node (lf 13758980235) (lf 990873291411587086) (lf 13758980235) (lf 13758980235)) (node (lf 2007219) (lf 1153024870511509552) (lf 2007219) (lf 2007219))) (node (node (lf 1155085) (lf 113258624057422) (lf 1155085) (lf 1155085)) (node (lf 3288719377) (lf 9371864826031473524794) (lf 3288719377) (lf 3288719377)) (node (lf 6107586579) (lf 8560027921910960783380) (lf 6107586579) (lf 6107586579)) (node (lf 141304358953199) (lf 140752253927494) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10182728842672787832836) (lf 918833285130780700) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 101716906541208) (lf 117655261102166) (lf 101716906541208) (lf 101716906541208)) (node (lf 52232909905947) (lf 990895282181341206) (lf 52232909905947) (lf 52232909905947)) (lf 3375413)) (node (node (lf 88521357615255) (lf 963869286907691060) (lf 88521357615255) (lf 88521357615255)) (node (lf 4228259873) (lf 6789068428839538032652) (lf 4228259873) (lf 4228259873)) (node (lf 909421) (lf 990893083829141536) (lf 909421) (lf 909421)) (lf 3457393))) (node (node (node (lf 1220741) (lf 918829990421299246) (lf 1220741) (lf 1220741)) (node (lf 12685025451) (lf 9371909855430677545006) (lf 12685025451) (lf 12685025451)) (node (lf 130306155323533) (lf 1153012773601722382) (lf 130306155323533) (lf 130306155323533)) (node (lf 2072821) (lf 140752253747248) (lf 2072821) (lf 2072821))) (node (node (lf 113810124972175) (lf 125353251864666) (lf 113810124972175) (lf 113810124972175)) (node (lf 12550824099) (lf 102262635184186) (lf 12550824099) (lf 12550824099)) (node (lf 14564237461) (lf 828743701605318676) (lf 14564237461) (lf 14564237461)) (lf 3383707)) (node (node (lf 1677910037) (lf 1135009369000722460) (lf 1677910037) (lf 1677910037)) (node (lf 103916399648939) (lf 139646433362010) (lf 103916399648939) (lf 103916399648939)) (node (lf 1576329145188270158) (lf 7969714100451206758426) (lf 1576329145188270158) (lf 1576329145188270158)) (lf 3408193)) (node (node (lf 2214830097) (lf 927853684028194892) (lf 2214830097) (lf 2214830097)) (node (lf 1613893) (lf 6493947545257412608012) (lf 1613893) (lf 1613893)) (node (lf 1958059) (lf 990900780410650656) (lf 1958059) (lf 1958059)) (lf 3391869))) (node (node (node (lf 598057) (lf 1135006071070359604) (lf 598057) (lf 598057)) (node (lf 1062952877965000844) (lf 837768494790950964) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 100949364644900102929465414) (lf 1153049057485979662) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 66527500640313) (lf 990910677626060856) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5435957261) (lf 1144039658604183652) (lf 5435957261) (lf 5435957261)) (node (lf 99517816152213) (lf 963882478497087564) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232775720983) (lf 1044956069761974292) (lf 52232775720983) (lf 52232775720983)) (lf 3227925)) (node (node (lf 14563877013) (lf 117653784674332) (lf 14563877013) (lf 14563877013)) (node (lf 4094074909) (lf 138003474546720) (lf 4094074909) (lf 4094074909)) (node (lf 827491) (lf 7674692296060883664922) (lf 827491) (lf 827491)) (lf 3244369)) (node (node (lf 10773348921001831055364) (lf 1026938373388664918) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13893181639) (lf 8560009903114404757516) (lf 13893181639) (lf 13893181639)) (node (lf 1941709) (lf 7674674287159932289060) (lf 1941709) (lf 1941709)) (lf 10604290076))) (node (node (node (lf 7379454317793767374980) (lf 927853682350473292) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318524477583) (lf 1026919677798596660) (lf 97318524477583) (lf 97318524477583)) (node (lf 1712209) (lf 8559982885914686996500) (lf 1712209) (lf 1712209)) (node (lf 1711436586065756220) (lf 140750105591868) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 1543675923) (lf 125354929586204) (lf 1543675923) (lf 1543675923)) (node (lf 4228177943) (lf 963883578008715342) (lf 4228177943) (lf 4228177943)) (node (lf 1108004270018969750) (lf 990879889018322966) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3277089)) (node (node (lf 102265185853586) (lf 138546787516444) (lf 102265185853586) (lf 102265185853586)) (node (lf 4228341807) (lf 140754334220348) (lf 4228341807) (lf 4228341807)) (node (lf 16577798343) (lf 6789140497428692369440) (lf 16577798343) (lf 16577798343)) (lf 3539291)) (node (node (lf 3825541159) (lf 138549069316216) (lf 3825541159) (lf 3825541159)) (node (lf 7047159881) (lf 7674701295563557027852) (lf 7047159881) (lf 7047159881)) (node (lf 13577312605488510992432) (lf 1153024869840420902) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 8926396444))))) (node (node (node (node (node (lf 90119) (lf 138547525812252) (lf 90119) (lf 90119)) (node (lf 3825606697) (lf 810743596478529582) (lf 3825606697) (lf 3825606697)) (node (lf 15638012101) (lf 990906276626694156) (lf 15638012101) (lf 15638012101)) (node (lf 958515) (lf 140752253665318) (lf 958515) (lf 958515))) (node (node (lf 2885902347) (lf 112156226453511) (lf 2885902347) (lf 2885902347)) (node (lf 105015105904783) (lf 98964100481076) (lf 105015105904783) (lf 105015105904783)) (node (lf 12396576851988690042896) (lf 6789122476433113088020) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 141304224522429) (lf 1153035866567475262) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10403094675) (lf 810743593928343580) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544167936022) (lf 113257751461966) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 1549287205854838808) (lf 6494001593950499291158) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3309861)) (node (node (lf 18143888236557) (lf 810743601041932334) (lf 18143888236557) (lf 18143888236557)) (node (lf 140200551866543) (lf 17181925596) (lf 140200551866543) (lf 140200551866543)) (node (lf 135255904026790) (lf 990883188224344096) (lf 135255904026790) (lf 135255904026790)) (lf 3424613))) (node (node (node (lf 1597579) (lf 10604290138) (lf 1597579) (lf 1597579)) (node (lf 3154468875) (lf 9298077843139431333934) (lf 3154468875) (lf 3154468875)) (node (lf 44535388921925) (lf 5903651735997144842254) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056371) (lf 990899681972748336) (lf 2056371) (lf 2056371))) (node (node (lf 13758472331) (lf 1144027563976278094) (lf 13758472331) (lf 13758472331)) (node (lf 11879702697) (lf 927843785873408058) (lf 11879702697) (lf 11879702697)) (node (lf 14430134467) (lf 7305703368091958116372) (lf 14430134467) (lf 14430134467)) (node (lf 1153061709118554302) (lf 1153049061915164752) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 810731505810817156) (lf 98963563118620) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101716906541208) (lf 117655798153302) (lf 101716906541208) (lf 101716906541208)) (node (lf 12765696388194831515674) (lf 990906277297782806) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3408183)) (node (node (lf 105014166282383) (lf 1135006072748081204) (lf 105014166282383) (lf 105014166282383)) (node (lf 1441185969646010416) (lf 990873291277369356) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 909387) (lf 990895282852429856) (lf 909387) (lf 909387)) (lf 3539315))) (node (node (node (lf 319495) (lf 95666438012974) (lf 319495) (lf 319495)) (node (lf 12685025445) (lf 9298185929530488422446) (lf 12685025445) (lf 12685025445)) (node (lf 8117504253868195217548) (lf 990893082621181966) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023543) (lf 8560136028093227171896) (lf 2023543) (lf 2023543))) (node (node (lf 7600770206283894702214) (lf 8053800967) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 33538930286629) (lf 9371972912422530613306) (lf 33538930286629) (lf 33538930286629)) (node (lf 16443285653) (lf 846758100114833428) (lf 16443285653) (lf 16443285653)) (lf 3326217)) (node (node (lf 3825410069) (lf 112157702848540) (lf 3825410069) (lf 3825410069)) (node (lf 9224227824150620029082) (lf 1144039658134306916) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832771233) (lf 1153011674895384602) (lf 14832771233) (lf 14832771233)) (lf 3227973)) (node (node (lf 2617548835) (lf 112160790216780) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311491) (lf 990876589812301836) (lf 125907840311491) (lf 125907840311491)) (node (lf 7584194661) (lf 1153040262600785952) (lf 7584194661) (lf 7584194661)) (lf 3539325))) (node (node (node (lf 1646727) (lf 102263641817146) (lf 1646727) (lf 1646727)) (node (lf 26941189349391) (lf 7896134304032744914996) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912858300559) (lf 6789077440436839301140) (lf 114912858300559) (lf 114912858300559)) (node (lf 13872496542763149099064) (lf 140749837156408) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10805715087) (lf 139646903238776) (lf 10805715087) (lf 10805715087)) (node (lf 103915996881045) (lf 1144026463994593356) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511432038939215151126) (lf 6051225692985136201750) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3227927)) (node (node (lf 32437539397651) (lf 1144031961552699420) (lf 32437539397651) (lf 32437539397651)) (node (lf 139100906021045) (lf 828759095103651888) (lf 139100906021045) (lf 139100906021045)) (node (lf 107598678076773038304280644) (lf 1153025968546758682) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3424599)) (node (node (lf 15369314469) (lf 125354929586266) (lf 15369314469) (lf 15369314469)) (node (lf 14430101703) (lf 6789194529629104635916) (lf 14430101703) (lf 14430101703)) (node (lf 8523735119) (lf 1153024869706203172) (lf 8523735119) (lf 8523735119)) (lf 98964972404764)))) (node (node (node (node (lf 286731) (lf 95668115922990) (lf 286731) (lf 286731)) (node (lf 11879653543) (lf 9371756733043346669614) (lf 11879653543) (lf 11879653543)) (node (lf 1663051) (lf 1044956069225103372) (lf 1663051) (lf 1663051)) (node (lf 811091) (lf 990893084902883376) (lf 811091) (lf 811091))) (node (node (lf 13624254603) (lf 1135019265209892940) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959783715651750) (lf 9372080995515052818484) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027448465) (lf 990879888884105236) (lf 14027448465) (lf 14027448465)) (node (lf 9335178535360133824700) (lf 140752253861950) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12013723795) (lf 95663551791132) (lf 12013723795) (lf 12013723795)) (node (lf 466969) (lf 113257751642190) (lf 466969) (lf 466969)) (node (lf 1549304248486395928) (lf 7674638250666331865110) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 3309863)) (node (node (lf 33537051025421) (lf 1026916383156109358) (lf 33537051025421) (lf 33537051025421)) (node (lf 139650796044462) (lf 7674485122781442850828) (lf 139650796044462) (lf 139650796044462)) (node (lf 66528037642341) (lf 990888685782564896) (lf 66528037642341) (lf 66528037642341)) (lf 3359083))) (node (node (node (lf 7158066364012550996100) (lf 10604290168) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400995) (lf 927837188803641390) (lf 1400995) (lf 1400995)) (node (lf 12249124497688531386380) (lf 6493974567954688507918) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8389599349) (lf 1153030368069730352) (lf 8389599349) (lf 8389599349))) (node (node (lf 9961448974183116652550) (lf 117656804786262) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 434227) (lf 8412679170193105797178) (lf 434227) (lf 434227)) (node (lf 14832787653) (lf 8560081965106489327636) (lf 14832787653) (lf 14832787653)) (node (lf 3162371) (lf 140753058463838) (lf 3162371) (lf 3162371))) (node (node (lf 118208171532435) (lf 918836583665713180) (lf 118208171532435) (lf 118208171532435)) (node (lf 94905178124558541550665754) (lf 1144031961552978006) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980353229) (lf 140752253534230) (lf 16980353229) (lf 16980353229)) (lf 3391803)) (node (node (lf 105014031999119) (lf 963872585442574394) (lf 105014031999119) (lf 105014031999119)) (node (lf 4765294659) (lf 6124994649384040972300) (lf 4765294659) (lf 4765294659)) (node (lf 614443) (lf 7674701306558673305632) (lf 614443) (lf 614443)) (lf 3424633))) (node (node (node (lf 1368199) (lf 1144009971790233646) (lf 1368199) (lf 1368199)) (node (lf 15906250893) (lf 1144009971320422446) (lf 15906250893) (lf 15906250893)) (node (lf 8707854109071898083468) (lf 990896381156114446) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523800663) (lf 1153025970560024632) (lf 8523800663) (lf 8523800663))) (node (node (lf 1187857) (lf 139646433181701) (lf 1187857) (lf 1187857)) (node (lf 93091568025198314593337380) (lf 1135009369001230394) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098997070428668052) (lf 990896381558767636) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 3211535)) (node (node (lf 5973155865) (lf 963883575726948380) (lf 5973155865) (lf 5973155865)) (node (lf 1548349) (lf 1144052852273938544) (lf 1548349) (lf 1548349)) (node (lf 17248755873) (lf 990888685379911706) (lf 17248755873) (lf 17248755873)) (lf 3342663)) (node (node (lf 12013838499) (lf 113260301598798) (lf 12013838499) (lf 12013838499)) (node (lf 15369609413) (lf 6493974566855176880140) (lf 15369609413) (lf 15369609413)) (node (lf 7315693645) (lf 140748226543648) (lf 7315693645) (lf 7315693645)) (lf 3441023))) (node (node (node (lf 1646725) (lf 102262098051079) (lf 1646725) (lf 1646725)) (node (lf 34637770743823) (lf 9298086853637220974644) (lf 34637770743823) (lf 34637770743823)) (node (lf 113813078204559) (lf 6125012668180596998164) (lf 113813078204559) (lf 113813078204559)) (node (lf 1007675) (lf 1153029269363392572) (lf 1007675) (lf 1007675))) (node (node (lf 11879456909) (lf 95668115193884) (lf 11879456909) (lf 11879456909)) (node (lf 9002839869819446395028) (lf 1144026463994773580) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804250415255) (lf 7010456384819777716246) (lf 135804250415255) (lf 135804250415255)) (lf 3195163)) (node (node (lf 50031738724379) (lf 138546787336220) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564735) (lf 120958627897400) (lf 1564735) (lf 1564735)) (node (lf 128108474179749) (lf 1153035864151556122) (lf 128108474179749) (lf 128108474179749)) (lf 3277145)) (node (node (lf 10846892702916925472774) (lf 139648580960346) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5436416071) (lf 6936804511016068513804) (lf 5436416071) (lf 5436416071)) (node (lf 1958095) (lf 140752253648932) (lf 1958095) (lf 1958095)) (lf 113258757996572)))) (node (node (node (node (lf 1138821) (lf 102265185689658) (lf 1138821) (lf 1138821)) (node (lf 12416524453) (lf 837765194242801710) (lf 12416524453) (lf 12416524453)) (node (lf 6107553867) (lf 5903624714399380570126) (lf 6107553867) (lf 6107553867)) (node (lf 2023669) (lf 7674692308155511570480) (lf 2023669) (lf 2023669))) (node (node (lf 11476885643) (lf 113258623877198) (lf 11476885643) (lf 11476885643)) (node (lf 8781505959233624260750) (lf 918836586081779770) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728595) (lf 6789140490831622602772) (lf 1728595) (lf 1728595)) (node (lf 14093884496544902398014) (lf 140750642462788) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1220629) (lf 1135002771930857500) (lf 1220629) (lf 1220629)) (node (lf 8120639541) (lf 1144027563506466894) (lf 8120639541) (lf 8120639541)) (node (lf 14564384921) (lf 7674674279463350894614) (lf 14564384921) (lf 14564384921)) (lf 3178801)) (node (node (lf 33537050976269) (lf 837768497341087796) (lf 33537050976269) (lf 33537050976269)) (node (lf 4228358193) (lf 6051198665889813790732) (lf 4228358193) (lf 4228358193)) (node (lf 13282196222757233557544) (lf 6936804522011184791584) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3375473))) (node (node (node (lf 303109) (lf 139648581034110) (lf 303109) (lf 303109)) (node (lf 11745452171) (lf 963865985285799982) (lf 11745452171) (lf 11745452171)) (node (lf 121509793849485) (lf 7674584203072756809742) (lf 121509793849485) (lf 121509793849485)) (node (lf 8389566517) (lf 1153035865627951152) (lf 8389566517) (lf 8389566517))) (node (node (lf 9961593105863866925062) (lf 1144031961552699397) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 12550840499) (lf 9371909862027747311674) (lf 12550840499) (lf 12550840499)) (node (lf 16443482329) (lf 7674674278363839266836) (lf 16443482329) (lf 16443482329)) (lf 3416479)) (node (node (lf 963857191877664902) (lf 1026922976333217820) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 105016045559987) (lf 1144039658134208602) (lf 105016045559987) (lf 105016045559987)) (node (lf 69825364451407) (lf 6789122479731647971354) (lf 69825364451407) (lf 69825364451407)) (lf 3522875)) (node (node (lf 855771900802154638) (lf 102265185566778) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 13624729795) (lf 1153003977374351372) (lf 13624729795) (lf 13624729795)) (node (lf 1941675) (lf 7674728328156437577760) (lf 1941675) (lf 1941675)) (lf 3187075))) (node (node (node (lf 598023) (lf 98964972896308) (lf 598023) (lf 598023)) (node (lf 846773498378748044) (lf 7896044232040197341236) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 44535523106831) (lf 1153035863346249742) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114783959) (lf 990906279579484216) (lf 17114783959) (lf 17114783959))) (node (node (lf 5435957263) (lf 125353252028516) (lf 5435957263) (lf 5435957263)) (node (lf 101716973740181) (lf 9298086866831360507980) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232775721043) (lf 990910675210141716) (lf 52232775721043) (lf 52232775721043)) (lf 3326223)) (node (node (lf 14563877015) (lf 113257751363612) (lf 14563877015) (lf 14563877015)) (node (lf 33539064504349) (lf 138003474448404) (lf 33539064504349) (lf 33539064504349)) (node (lf 140752254075040) (lf 7674674281662374150170) (lf 140752254075040) (lf 140752254075040)) (lf 3490125)) (node (node (lf 1351717) (lf 1135020366399242318) (lf 1351717) (lf 1351717)) (node (lf 47834057990211) (lf 7969714092754625363980) (lf 47834057990211) (lf 47834057990211)) (node (lf 1941733) (lf 7674638258362913259556) (lf 1941733) (lf 1941733)) (lf 98964972404743))) (node (node (node (lf 1384601) (lf 1135009369605242938) (lf 1384601) (lf 1384601)) (node (lf 91277957943850287122137102) (lf 963869284357554228) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1071971074416656526) (lf 7674539170375017906196) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 2072701) (lf 120958896291900) (lf 2072701) (lf 2072701))) (node (node (lf 14027202705) (lf 113260301500444) (lf 14027202705) (lf 14027202705)) (node (lf 4228325399) (lf 963883575995449422) (lf 4228325399) (lf 4228325399)) (node (lf 972895731106496662) (lf 6789122477532624715798) (lf 972895731106496662) (lf 972895731106496662)) (lf 3178785)) (node (node (lf 102815008776339) (lf 1135032458745249820) (lf 102815008776339) (lf 102815008776339)) (node (lf 516143) (lf 120958896332860) (lf 516143) (lf 516143)) (node (lf 1099005867796758692) (lf 1044956070164627482) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3440987)) (node (node (lf 1384489) (lf 10604183664) (lf 1384489) (lf 1384489)) (node (lf 7047028805) (lf 990895281510252556) (lf 7047028805) (lf 7047028805)) (node (lf 16040714415) (lf 1153018272770555942) (lf 16040714415) (lf 16040714415)) (lf 117656804573212)))) (node (node (node (node (lf 1138823) (lf 113260301951054) (lf 1138823) (lf 1138823)) (node (lf 15637881001) (lf 9297996778346138517550) (lf 15637881001) (lf 15637881001)) (node (lf 13893198019) (lf 1153002877996924942) (lf 13893198019) (lf 13893198019)) (node (lf 2056439) (lf 990896383437815856) (lf 2056439) (lf 2056439))) (node (node (lf 9887580933094851559428) (lf 113258758275150) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7583703087) (lf 7896134307331279798330) (lf 7583703087) (lf 7583703087)) (node (lf 12470404365078690807826) (lf 990883187419037716) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 141304358953151) (lf 140750776680518) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 10182836929063844724740) (lf 927840484519739420) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12416614568) (lf 117655797973078) (lf 12416614568) (lf 12416614568)) (node (lf 52232909840411) (lf 1153024868766679062) (lf 52232909840411) (lf 52232909840411)) (lf 3391797)) (node (node (lf 88521357615247) (lf 98966650437684) (lf 88521357615247) (lf 88521357615247)) (node (lf 4094107697) (lf 6936642381429482881036) (lf 4094107697) (lf 4094107697)) (node (lf 893027) (lf 828750298675085344) (lf 893027) (lf 893027)) (lf 3482023))) (node (node (node (lf 1351813) (lf 927837189676056622) (lf 1351813) (lf 1351813)) (node (lf 11879669901) (lf 95665028546606) (lf 11879669901) (lf 11879669901)) (node (lf 121509793800333) (lf 7674638246268285353998) (lf 121509793800333) (lf 121509793800333)) (node (lf 16980549813) (lf 140749300285488) (lf 16980549813) (lf 16980549813))) (node (node (lf 113810124955787) (lf 7516930053) (lf 113810124955787) (lf 113810124955787)) (node (lf 12550824083) (lf 1135009369000984634) (lf 12550824083) (lf 12550824083)) (node (lf 16443449493) (lf 8560117993903508357140) (lf 16443449493) (lf 16443449493)) (lf 3178761)) (node (node (lf 2214797335) (lf 1144016568389681180) (lf 2214797335) (lf 2214797335)) (node (lf 103916399648923) (lf 138546787582042) (lf 103916399648923) (lf 103916399648923)) (node (lf 14832836817) (lf 990879889286758426) (lf 14832836817) (lf 14832836817)) (lf 3440961)) (node (node (lf 1297054836503805968) (lf 963882481047224396) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 55530505183301) (lf 6789095450437302304780) (lf 55530505183301) (lf 55530505183301)) (node (lf 2056395) (lf 1153030366995988512) (lf 2056395) (lf 2056395)) (lf 3416479))) (node (node (node (lf 79791760605869320014184452) (lf 1144013270325116980) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1062952877562298508) (lf 9297996781644673400884) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 100949364581849158054887438) (lf 5903633724897170210836) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 13872496543863466164312) (lf 1153040264211398712) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 3288604689) (lf 1144039658738401380) (lf 3288604689) (lf 3288604689)) (node (lf 103916265447589) (lf 9298122895628379537484) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106488855) (lf 140752253517844) (lf 48934106488855) (lf 48934106488855)) (lf 3277077)) (node (node (lf 12416458905) (lf 1026938369496236060) (lf 12416458905) (lf 12416458905)) (node (lf 8389107765) (lf 140748226584608) (lf 8389107765) (lf 8389107765)) (node (lf 811075) (lf 990895282449776666) (lf 811075) (lf 811075)) (lf 3260753)) (node (node (lf 88255274414891845003001860) (lf 117658348290134) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14430052551) (lf 1153009474932572172) (lf 14430052551) (lf 14430052551)) (node (lf 1957999) (lf 990893084097576996) (lf 1957999) (lf 1957999)) (lf 10603429895))) (node (node (node (lf 1138699) (lf 963882479369502796) (lf 1138699) (lf 1138699)) (node (lf 105015240155279) (lf 98963563429940) (lf 105015240155279) (lf 105015240155279)) (node (lf 62127843434573) (lf 1153006176934510612) (lf 62127843434573) (lf 62127843434573)) (node (lf 1711436586065690684) (lf 1153049060572987452) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 1812111379) (lf 10604118044) (lf 1812111379) (lf 1812111379)) (node (lf 11437512784544570687526) (lf 9298122896727891165262) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 1777753) (lf 8560009908611962896406) (lf 1777753) (lf 1777753)) (lf 3326241)) (node (node (lf 102265185853578) (lf 139646433361948) (lf 102265185853578) (lf 102265185853578)) (node (lf 8523341883) (lf 138003474792510) (lf 8523341883) (lf 8523341883)) (node (lf 15637995687) (lf 6936714450018637217824) (lf 15637995687) (lf 15637995687)) (lf 3318163)) (node (node (lf 7046766631) (lf 139648580960376) (lf 7046766631) (lf 7046766631)) (node (lf 13490512069) (lf 990896381021896716) (lf 13490512069) (lf 13490512069)) (node (lf 13577312605488510795824) (lf 990896382766727206) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 9060614172))))))
set_option maxRecDepth 524288 in
private def p26578 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x317c0c58ce4895308ec11c862b094f129c254802e9fd736b472483a51c393fa6015802308453f9e07584671fcb02540634fe38cda19bc55f4fe18cda19ac5a14fdf80a213da7eecc5104d638027edccc1030a356a7ecc4a1099d3f5e5ff8ccf032236c27eac421017e026a7e9c18503222f1a613ccdb0322303260bcc271716062c60b4fd1803e00840bd46818cd21a023e4c225070217a433487c89f9f18d42e6867b8cd219ea394c7310f621ca41804ec19a6a32140c58bce9d6b3ad41d44d33844a3e0a33ec6690cf9320e1128ec0979b34cc5e6818b19053f3611e85c29e1f32545ef818b1a8534e624c85350a451f2633d8f0f0f911d663cf875897a714d43494bc18e5a2f4c0c58d388e5b06140c88bc08d031a043964fcb8f8e1aec1d344e989d218aa7e4c2b1059d3f1e157830b05fd3f1638a87328e271f2c38947899db61cea366c79f0f1102c602187b70d9a02c27e1c04301611b0e3d486c300bd1bfe3b081bf0e721bfa7cfc4891f3e017a7d3c05f1f4e076a7e0c4ed036d3efe3b486e38f6e1b8a3d1c7bf0f4618527d7c1bf1f5e1b9a7dec76b0db71ee436d4f0581fa04aa775c6731dd51b2678286c89f770c043e78fb98f621ca27dbc6390f4b1ec43d286148e3f1efc38f476d8f521db27dac6f71f671edc3664fb18eda3ebe3d486fa9f2f3ebc7cb8b209f5f14d429c8b089f5b1ee43644fab81ea01f27d4c0450dca04aa7d3c7030d813e9639787268d8b017c362876e9f470b841b64f9f9f3e1b0a7d0c76d1f3f1ea43ae4f9d80960a5a382c7a90e09237e46e88df00f93e6e075807c9f333ad41d3477b82c601f20bfc64f0a6a1264291877b0f061cd43e983310b521a6a0bec17f004605f27cbc53715fd3e5619887370a51134e10081da8997132c30d84d29f270ee41d984c88e6f1cdc3a2877c9d8b19bc1bf8ec49e2f19c478b47678f621d9a7c8ce970aca37c23c8c5e10a6a193c3c84f8f81ee01f276fc66f02de3b7a7c6c7450e6d3c6e337837f1e353e262da85b31f113e2e1bc8f3c9f1311cc2a584f68f931f2439686958cd61a54306832c9f0f3b6c3dd4f8585320a3a7c1c66f06e23c6a7c0c6750d1618741a24f7f85320eaa7bec21b064d3dee20c84449ef31b1402f44e78932139a7b3c5111ecd3dde33a83870d4d3dd635e86929ee71784349479386c239f22d8c7930b613c7632b86a28f7b19a432786968d6f1adc3de477588fe17fa35ec66d0f921f3435e86b70f761dd478e85a10cfd3dc633a868f0c3a08c41a54f358cda10542e88f349edf08d42e14f6d8cea08d41c385f50d52188c1a64f6b818611da7b4c3cf08893d9e25084f89ecb187431484cc9ec719d411a83870bea0d1431186a88ee71f2c3b946998cd61a627b0c5e70d313d7e3de87bf0e793d7633487c90f9a1af435b87bb0eea149429185a10c0a19e27adc3791d213d6625184a5005d13f633a83890d5113de27e862109ed3d5e2f4866b0ca20e0c34a441f8842107c0174f5588323be27a9c213041a15ca3c8c7910d251e3e35e878f0b611ae635c877a9ea317447a7c5370cd63d3433c87bb0d7a1dcc3e487429e9b14dc20b85e70cd6180430286931db214827a5c7bf0ee93d2620e841b005d3b6676c87749e8f00ac0bd4f4586d2176c12c4f4384f60aaa7a0c64f0a721a4a3aac79f0ea93cfe23e84769e7b178479dc66b0ca21a5279cc7bd0f7e1e6279bceb30f2d3be62ee8ef89e6b1f3435b87750f921af43dd86790c0a1482799c5e11e6319ac34a4f2f8b6a3cb632085729e5718ec2e985729e5319ac1bc86949e4f36d4668819118053c960618235070a0a4a791c23505253c862eb8ef89e3f3c3c3e44321864216c278ec66d0a42181433e4f1b85660cb278cc22505660cd2349c66b0d253c5e296863d0d113c56290842f1e271dcc3e587509e231dcc787c7cb0f751c563cf87149e1b013c2f881f49e1700ec78181268d8b1e5436242f3807e08340e581ea85d30ba430e82f29e13013c107827b03e93c1e36d8f058f721be2781c10b021218aa780c2b7068911a6200846909293686311862909e936266d08d890416364a6d0c2070412368277fc03d02b601f22c0c5810b853bf632282ec9b7701441db841907d136de6db8dbb07e637126dbc3fb07ee36da77dc3ff0802111277cc6750462170a777c22d1ddd3bde027821100f93bd608381269de70e342fa83909de3057c0e24eef8be20a42776c051080a01f2775c67507213ba633986550c553b9e16f831c9dcb02ac771c5dd04b11c0e3dc87028923124403e46818d7a1eec3404ee18cd21cb439a86bd0d721eec3bd85230a4a18142d086809dbf0ccc30985269dbb19c42e9863b0d15167e2cf86810f761af439687a1065a16b430a459f8b3e168c30a832d0f4a1ec43984edb8f961cb276cc6b70f993b5e1f0802e9dab19d41b485db0d153b4e15b82f09da306cc13f81b09d9f1b9c3d486d08e8719ac2f384170d26182c29046bb8d761d0a766c67f0b460cb2765c1e91d930f3c2bc4ec78cd63b1632886969d7f0cbc3038ebe9d871f34397c7bf0e5d3b06158832c9d7f0cc42d1867a9d7b19ac3b987750d7a1adc3dd87cd0cf216743494ebb8cea08c41a247918b621f34190c7bf0f210c7e1908077063d3ae631785d10cf53ade31983170cc53ad639d8eb38f961f22758c63d0d1d) (q (ReplayFast.packedGroup 6 0xe3c0618390a1ff1d8433050fd8a6a40ba87dc353125943e63228f59099d43de2ce8f30a1eb1b043d550f385661ea2878c60d065943be06a80d31b1943b60ad82e1064d43ae0428fc2985f038406b8c2ea1d3056c17850e780f201ec19250db80e6436a872c07300e20c9a871c1550649438629e87390dd9437e25384f8a1bb188c31484f8a1b701c419250d9844a09d286bc7610f9d434e0e381da9dab08c48698ed4a1ab08c41a450d38c3a0d2a868cf1f0cfd433e14c8290a19b3c7c33e50cb82a604da864c6db0dc9431e2f785c2a18b022c0bd471d8e4a1c72861c09102f543062f4869aa17f1c8416850bda1562b8a85dc2cb17a142e61028f78a16f18bc33e50b585620d4419750b380e20aaa858c235069942be20a8430a15b192434b427783da09da855c5d10cfd42a60868132a14f0c2c852c2af0601428e2de834ca10b192484250a18c8a18aa84fc1d70ad142762f7865907ce161284dc40d0b35426615787a4a12f16bc19a509586b21e32849c63f0d1542462d1867aa11f08b4149508d845a170a845c5f5070e1aa2844c6b70cf5421e1888662a10b19e478f86969dc30d6c0b78ee0a0b71a94353862320b540ce2f79032a1070d6c840c16f02fd41fe3178678a01f18dc8074ff78ba23fda83ec151026141ee0f48572a0f319642c35077856e0d1a83ac2bd03e93d767ae8696a0e716342c34ecb8c823b2a838c36320df18dc33e506d8ec2198a835c6c10f7541a630785b0a0cf1b0c36850658c5e3c2a831c5c104b94186159832e9dc33b84197505f82ae04da82ec7230c29416e2de8344a0b319041e850578942133282ac15f0649414e18f83171cc141461e284c8a09f0d8433f504d856e0bb2825c33b02f9412612985c2a08f054c098504583d2410e2eb8578a0831d84398503f856e18aa817c649205d40f63e686b70cf140ee2e686350cf140e61188f00a06f08e411d8f58a06b078412c503387ce11ca818c6550bda1a8a817c62f1d7b3af429085a10b4e40b633c8f1f0d2540ae75985210b4e1a4a814c58d07a61612813cf1f0cf540961d983e8a04719ec810cf87065d407e80887aca03b1ddc290501b8bda19542c585852033084c2cd50178942132280ac21303e9404e16b8126a0233d2c290500f86c619ea3a4c3c10e92017a806c6310acd402e11a8296a0130c241754fef8ba63fba803c0910189401635b87aca007055409850018a5a13327ffc15b024d3ff611a83449ff702440664ff99e06049a3dbc7b71d5d3fde788867a9feb1ac43674ff38dc61aca7f8c6410ae13fbe31d85709fdb14ac1e784a10a2219042644f69891610642ea852b1ed13e562ea8f689e3b02440634f19891610642394f158bea3c72785c5d10cf13c162ea8641079e15c2773c62f1dcb174469c8edf9e2219e2766c0eb01953afe2ec85310d1134e624c8c83882a14823e5c4170a411efe08681308f7317cc35144758b7611d23dbce670cba3aaa357c6af0d651ec63378f948f2319ac3c847af8cda3c523d4c6690b3d1e9e3348ecc812b012c04a47a1882a3b7a0bfc66f02fd1e7e0ac8f0a8f3b00ec77247958cd23afa3a1c5370e851cb60c9872c8f1b19bc6414787808a3c123c2c66b1a71134e01b84d28f070df478c4781842e3b9a198c66f0661159e2ae8566823700d408d41dd806e07720efc03703bd076e01b81da878300e41e043c380720f0a051c0330145027e019809e814300cc050412b808a04aa08fc035023d02be02180ae8167010c05940b7808602da05ac043016907be02381ee824300d4090411d806a04721ecc04907b10f6e02483da8d2f19ac34b47538f7e1d4a3bfc7bf0f091b063e586c08ecb1f2c3b247258f961c9200ac79500291c363ca870c8ebf1e543c646d38f2a1b4a3a6c7950ebd1d2e3ca874c8e8f1ea43a3470b8f521c2a373c7a90dcd1b763d486dc8e8b1ea43a547238e8a1c8a3abc7830ead1bd63c186f48b631e7c2d847638f3e1e723b0c7b10f5d1c863d887208e9f1ec43c347398e721e023a4c7390e911c6e39c87608e231ce43a7422b8efe08aa387c77f0e351c263bf870e8e0f1dfc38346b18f721ac2377c7b90ddd127e3db849e8d5f1edc35746c78f6e1c2230ac7a70c291b063d08614893f1d8c24f422b8e2208aa02fc6c700bd1afe360805e8d671afc02f40158d66005235ac6b500291ac635880149ec319ac7b0432d8cde0cb219ac66f06690cbe337832e866719bc19946798cd219e233fc6690cfd3ae63348eb88d3719ac34d45258cda1492294c66d0a51148633685208a4719b429145278cda149a2b4c55d0ad13f960258fe49eef17d47bb4f1d8ce63c72786c20d1e193ac63388eb09e8b08c47a24f258bee3c927a0c5e71e813c0633a8f009deb00f477a41f5809e07d21f4c05107d11a9633986a48d4f19cc35346a38ce61a8a354c6730d510d3633a834c8d1b19c434640ab807602aa093c03d024d032602580c8819b012c0664133809a04ca09ac04d026904e60268138826f013409b40cb8096032a062c04b0189031e02580c68263013409841eb807e07aa1e8c04107a10d1633a8344868f19d41a343498cea0d221a5c67506951a3e338868e8d1719c434546898ce21a227f3c04b1fcd3f8e3348fe29fc319a47f046af8d5e005204ac0c5012602542e14ce5949a0a7c5a54bad975a) (ReplayFast.packedGroup 6 0x1f2363c30b15011b163e685978e5e0cba2c1c6c70d65159610f831c8a1f18ec347450b8bc2192479840578c8641ea004c0450012309202ac6c50a0d00265aa8047187a012462a85830aca044400488a318b1002642a85630012011c61e914918922d540248c550b061594088857f18ba015c02a865d0b2e1d7c3b7850b0a1e04d242ac009008e30f48a48c4916aa012462a85830aca04442bf8c5d05e630e442a8c590cba216c8e082cb024e307a42ac047187a2d540248c550b06159408888a28acb012462a8047187a15fc62e858300122d5430e864122920bcc6248c390aca316419f84bf18a6215460f45718bae15c22b2c6410aca1974629885b098e0b2c60f48a382ae444a029c105024d00260248c550012011c61e84ed18b2316c2bf83e72062317402982111892197445188e90a6e231a029c04918aa011c61e857f18ba0024818805316aa191427884ed18b247141928c351892472432e8c5106f223a2029cb5500923154322800909e2054c8e28c348013011c61e804918aa002446c815502ae312462c857f0cba3172004c2c30012014c46c81250a1e307c3b586db023d23663228047187a012462a8b552395143e029805702ae143c62c450b80923154029805709aa13b42858c588acb19742b288d890ab0b2c2b28854a39704d42c18110a393054c0d281370262043c27851c7826a13c627884f30c5547160238c3d238a074c8e390e31891471e1d2839b18863c2462851c5841e084462183a51891470e0828151026947060a88155183e0b2c6244ebf8c7a3afa504c6370c6a28228dfc1eb05e608642c351bd857a08e41a251bb82b2049a80ac58b202a16128dcc579043215c28dbc5dd04bd46d60ae8ef4a2cf18c48b351b381ce401a8d8c04d009606e2836c3791d8e0c4483687cea2bb45743d548ef91de244a8d7c659214146b6267843f099946ae1b39092a14312848504ff79fee34e28d4d0270d253af63278ebca33f3c4429351738cf23c443e5490b8be613f2477c90b123217b432a88eea2871adc89648ef89fa23ba819c2052285242e4878911122e17248be86790cea178448889170f763acc5e9890d235218843f287e3233e18a4254849712161f0c3b987630b9242742c685fb08fa40cc207852702ca0d343289172a0eb084c83a51a9921617843dd8eb317a624348d3c511234b0f9c8d1c65909e92f4e3278bd2a05b175c12e490b9222245c2e4890b23461784488891722fa1944816519fa33e186c30b91a31216243c29a890d0a220f9c27a51a38a6e243a8cfc911122e17242f0917d0ca21a4c3e686b7233e19ea8d0c58f0cbd467e1af8645120d46762988eb0a3373e343ea8f309d93190476451999222245a8cbc5f308e5465615d8f0305e1244631e8910a3273cc48c8c5a90659463e330918d8ec21e6a7e4c3171f91244648889092317176c1b4918aa3030c4433049118bb641743558919122a192448985e106ea3cc43e7876122fa24442c68661062e46028c5c52d0d1d244682e86ab1232245432489130bc20dd479887cf0ec21c848be852d0d1e0d3c1b58907062e0ac4167866103ae163c2b98910a313070428b855aa0bb176c78b478ba1ae3cc23abd105055e41722b3c56708561d5c3c55183855e1b028bed17d2305461e20383d0a2fb45f448b85d3230d1a562f083750d29461e31689150c664606483852d230146163e8875908b9460e4888631122946061b5868e8f131e241d3517f8b1a0a642fe517d8c5e24528bdc58d1e0945e63558f16a2ef087c19251758c9a19828aac5e10c92163c8aa8f309ef7122c7bd4ecb8bba3b2a8b9c36f1e6140263e887cf0d9a1d842b4866103ae40228b8c62305d545be8af87d0a2db1724827516b83d2175c12c477f8efe1e6287fd0ff0f9d45a62c7856922cb459433051678b1e159a8b2c77f0f59427e366909ea2c73acc798516186b619fa8afc7630bf945767598692a2b70dfc50843598c6e0d6433d4f379e6e1a4a8acc3cf09a1455e1aa867ea0f7175c83d51559e6e17ea863c2cb03b536ee1f48dbb218d454e09a81118222043c315471181120394055910b018a004e20c85f722710036009800d08ae3f0c1ec844f8e221b5a147c5f1051d111e22785b5088d454622184370b851bfe07086ff090d453e15e8239069545362eb8572a293055410883228d7f0364019804501fa1afc36d9148a29700a40128180a293064408e514781fe061408e44798e221bb223ac47508f145162f686a8a287011c01b81c703de1b1c38086b30b2207728a0d1210e0142ce03b90b2a27f185c31084cca27b17d41c586a6a27716cc2dd844aa2731774846513782be1e0289ac73b075144ce2fc8eaea263058c19240b1810a02c2897c07b055544b62e4912b8c6e0d7c33d51298b6a170412c51278bb618fc347443d886610f42e15125887a1252891c21f21350cfe25584bb0c55044e089808b067e0602890c6c703dd447e089862aa23b03f408e511b839e07aa88cc2dd024d15b62b681eaa22f08340fa51158ade166a889c4ed0269444604580aa8dc31c1c370510f81023f0c050910d9f5a1b3a059c0810165442e04480e5018d1a5633791090b621ccc3e88694a21318243088ed79e623b0c19644a7894e437c27a812f1dad441e20f90c6a20b0abc18582cea2070fe40708f9ea203))) (q (q (ReplayFast.packedGroup 6 0x48a41a552a38bca17f27a3c0271e8d4a861c28ffa80bf017c38d8486a53f01d403c81c48ae716340eb8572a53b363c65581851a9d4a6e6ac8d9d030a32ea94cccbb1ab2062c5f9529786220c2c5465295a1663df2949c0f303892dc65b88b6f0d814a46026804b036d4a3e1bb8a4ea51b2d0458b8533165d3e760278f9ca31b46348c0528b864a0bba944c0c303693dae2fb8f6aa50f08d41c2834ca0232f4c24c853520221f32942c63124f2410483044c78a5e131a84fc58f0c62171c8b7850b05321f4484f8258a50710142cd51718c2e45c281ac22f20693fee11a8f00819b0a7c8b740939ff60334049834a8267041409952818c6a49fc8c69278a4ff163c8d4527d8ca23acc76d8f3124f716a47c152798b1e460293bc7d50d761f3c7dc830f075204fc18050f78c9218bc39e873b0d6e3acc87b867aa35317948d451818c9a4602174c03f00da00f4035832505d1124e87482ea83ab07840ea44918926124293ad16f0c920e7c9385273a4c6453a938c58f21ff43fc285526f843e166a8b7c5e10b8e142c2c7916ea4db0c2c1b88e40a4d70d541128fcf1f0e3e0a934c3550cf61eec76d83750ca23e0c2d49026a4cf10141f452658c72163c8ba5263804a00a40bd518fa31e17f2930c025045e47327c0c5db04623e0292bc38322ea425686b850aa04f409c798435986b23e1c84a5175861a45d2926c353249940f62e4903ca487172492b51d1828a4742024c3ed0091472e03291caa0db192483651c986f24722881c14d220512a633a84a88f5f10543d7519b8ca2466a918c3f924850f061fe83c0a35317249184faf82023eba884c6492351003606b800c8d7f04fc35f507d820a41f22d2c5a52211496e2f6925a9f5701347d551d7828e475a8f7c0d723dd48ae06d80a2a3e3035c8f851fd87fe47f28ecc14323b10b960ad82e48d9304fc36450c78406431a892c0f1224915be10c856ea23f0d9c915456d843215b220ec41d223d43e609190f89ddb03947765115843244528f9c40723e5497e32b908aa1a707e486951678b8e459a76ac3691da902ce06880b2a1df035c8774c2f81c630ba3c3c13d0f0d1e0e3378782921323bc484524b81ca492a004c0430011314e0728c52a28b19548a250458c8641128cec5d9233940961ff90249e1b072c786525d8bee030c14b519b86fe466c78d525b8caa405292ac351053e495292cc35f053e3f2c896503da07a3cea91fc2bb247d495e8138f3a9f9318cc7e44fbd82923ef292ac3730f124782929cf8d0f8e19f2849c36b2125494629b8524a49f1684292524d86ea05bc8cd83308ef716742d18ed68b132b2c1be8a4a8a13086c3bd45058be2162202dc50500b614222bbc6410aed131e2ec868e896712cc263862aa497022488585f7018907760e381dca493116405a52478b6a11da922c21b21660c922b7c56f03d5490e22c84868783082c0a786c2801700e43a386c300160f02920c0f10876444204cc5b30b7a096204bc099012e170a21cc0f1087148fe15c802ea47b08742cd523b81ee125288bc1cb222d48e62e8841508553eae0a98faaa07f19d481f523785720aec20f5235882210aa919cf390bfd48c614f85fca45f403c157906aa45b27944ec853313dd0a560ac81c4851b0a542de828c84eb179413a450f8ba6143a915cf010c7e48a62db868ea44f17742224f1d81ce3c728d4c62f2351447e05382330135447609e911c822b045488f4ec98baa3b22909c3af2425489603b80730389488e21e80aaa44300e41f98f78a3df02148f7521f884a121a21cc439015548767bc86fd037d444e07891128acb102c2eb859a82c7058c2b2426189aa215212bc2570b6e098287cc0230042006401490f8a437067c38852198ae207aa90bc0ed0155485632b91e2a4270fbc1ec4faf827e3ebc0955211843e01f2887c0d108521164887520f833a42a2906c081241703447e15209821a04d2903c08901ca02aa8f4c1a923d13bb6885838518a520de10c8eec8ebb121c3ae875b0e8e3ecc1e080111f8520d641b883500f948162f986a68f3b022c3ce42c18032008403e41cf839e0b02901c017003e01f2900c3ef08aa121a8ffc3b507a1012602483af0e9147f61d991fb87d247e62f78586a28f05148a351f7822a06028fac08d011e170a8f9c56f07a147c622c8fc2a3df115c7e151c5806a47128f6c1a30e21401e0d69006a3d714b431e868ca3d3055c85451e7807603b403e51e588ce11b42e151e38be61aa28f0c35106e61e328efc38b03e94776317867aa3b719441bc830b1f323cc2893c36b224d0a0e23784710b8509e613c82830b85476626f812aa3af03fc165811aa22b101c88a4fb1837e3ec428350b9806e050c02283fd21713ef608e8fbd0a0d475601280c4a3a7087c10b8572a3a306fc783811c85cb0b9419351cf810a02ba396c72d172606245cf51cd84b2097c07780aaa397012c0308297055547261b889baa38b3de436f811ca383039404480c4a2ab00fc01d825e8107020c04f514987161aa2889c43b015543a618f90e906493e9e0e38fa6a0f7007c03080aa98bb086c1924c538112032261cc6e9025523a62e3915491b3054c0d281c490b704ac7df85068d93061c364405382a2014a364c0d90106027c36481be90ab04fc09547e78e5e0cb23f2c7e70fd201f23afc7e30fca) (ReplayFast.packedGroup 6 0x3ee453285690006290c188927d0bee030c11682ff0e7607b486783a687ab0d3c1bf82b30c9a464c7dc8a650006469c1ea8463869e1f343978f1b04520dfc3ea86bb056619348c98fb90ad20c4493b82ff074e0ea406f8a7c87ab0d3c0018a6506fe0acc32691931f72469c3e6872f1e3608a42d785a920c205943ea86bb0fa21d640b5816f02ce0c4493b830105fe0e9c1d481fb037a06ec09489ed036202b43b48b09119223347cb8b2108c60f5c1ea86aea34f0dfc32682b31d8a3e5c18884a10a224d8a8a0c311060129f653e81bea2433e343ea87350d72126429a869b0b4f169c2944a6ba6724472532c64d0c5e4e42001c36b000618cc318862d069e0dfc159864d23263ee43bd8569063e29ac188927d06020bfc39d8751074e0ea409f80df224216a42d782291e621f343978a6520c1448678d919b1f1a17843ea91a71d8929ae18f80030c6618c4316834f06fe0acc32691931f721dec2b48a6b0fa21f343ea87550e5e1aec8308f1b0b5e08a41889277074e0ea418082ff01be29963648a7d037e14b45324a7d83f6448437b4a65837605940b78a7d2566176c12885791d920ef42188a6483bf071c8a081dea34f29fc29a8a750ee312848d34769894214449c3470982de418224fc0c30521000e1bf82b306220d3c93e873b074e0ea406f864d23263ee417f8761210e0c040a185a509b201148c081ff07fa15a428380550ee2000c38481ee800b141c02a8769000a127a9cac16f255d4bae0b792eaa727142c79885e7162129ae2858f310bce29aa9c5c5e927154e46159935f86fe4d7a5f7cbef1b2e061c6a9538f8cb217c42c3538d8cb20f7c27a538b8bce28c29c4c221053245aa9b1c65926c540b6118902ca70f196427c50a5861a4292846c5f721194e16340832ca707009492d52438bc2490a968c5ed0caa4b429c0c5c90cf141ae2ae906b20754dfe020803b08994df685f87c0a05310442fd902908b94dee088813882ab055409a503d8bc240f29bcc2250f1d46ae1b38f010b6e46aa92ec22d24b94dde3248f72a6eb17a43c2c78526e73b645e953718bc22f4a9b7c09703013b5e04592168ad30e042f482251dad0b162b482c50cc116ae2d585288f1f17ac208878ea617105c985536d818606da9b5c5bd04b90f1e1e383baa6d31f1483853678b8e16c29b2c6570c550b6616c862a826705440995363860204a427c43e787ce19642f79014a6bb0dec9ae53619c9e1a1c72545a58cd616929afc77b24d14d36337872f26994d762f48f30a6b717842e49026a2c7458c3dd535986c219f28c9c731232516962d286150f4a3e348c9c7cf232516962d685a4a6af06dc0d98091019143362f4837b06c243347985355810203440514f6f8ce617d47b7512f80ea44ba9a9c3890d494d4618b9258a69f08c41a6534da6621e8a7f9cff302554d2e1c591e2a08341048c852ef812e4bba5dcc19717714d261b4850ea68f0da475d5041a082421a7fec3871ff9460e32691828b0b17b42c2508d8bb64232951c29f25454d1632b9148a68718ec2e98578a67f0a7c99f5341862e495299fc5e50bfd4cf6020803f0af14cee32b84f4a29317d48a450878c9a421a99cc0150dbd43ce1aa837121e54cce2c693328b3f0d5433483710566194c2cf53379db64cc299ac48b0aa94cce02b8978a66316b4308832ca65f0a6412d532d86ee2422995d3011c1d4ca61fd86c2a64f062c5ec53258cee1ab27b5c48b1ed54c8e15b9286a6430e14944531f882216c2985c5eb0b611c36875814b26151bf638686fca63b013c028858aa637170412d50f38c9a43ca98cc415085d190e321903ea6034c0470f531782ca4b0298aca5500ae2a8a989c0571365160e1808305056a011c2c181eea6233ed40df530f87320e946d8530d8caa422a783cf07037d09de2f68655228a161c1b78276a6170fec833530982de4c1e1a991908d6b1c2435a530588fe48d2981c18507514c061cd8d8ea5ff0dcc1128330a3230dc483047e7874e464439e85a30fcd46461d387410e7a1d8c39791910bf94bf67a5872f25f7149c97cc5af06614bde2f192ec9f930d447e452f581160602979c1a103894bc61cf83a51b554bbe08a8180a5db11fc2fd52eb8a4e16ae2d587a4a1f70d4487d52e982de27ba973c58d23014a0e2c392830b1549b61a8926c9f0b07b47c283a6a5cb1c543b182730bfa41ce0f690728f13089414f878906594b8e2c6805683ab0ae40ea52e18bda19542c352df8be64af296ec35312dd4b6e20b8526a5b319548f141d5845e075296bc5b50b82097a95ec41925791ec620b87b0a5ab00fc01d8256a5a71aac4dc52d183da161a967c477081e16c2574c5cb0b8e2ba2966c48b0832112a84cc64d21314b2e6628bf70322369a211c1971b4d0ed61da8422a59327e414f8994a58f07b47e352c586ba269a961c18d1a6d4b0611882b706ca0d2a81cc36520714afe20b85288eeb178c3ba4a8b86220c2c54552bd891611da95dc4dd12c90d261c3823506914ae631186a8a56f32ac6a7818b17d5110621a84410b8542c61c390b0a56b355c5f881871b314ace6ac8d9d030e2fca958d0b3252545a62e39168a55f105429352ada21a02ca955d1f5015543d687a9278a5534734045825e8eff171c2c791670efe17f27b5c4191ed54a9e2d985bb08894a962ec8f7aa453)) (q (ReplayFast.packedGroup 6 0x42329d3c5e10c921f0c3e087bb0ec61d8475985fd0cc20e6428552ed8b1e4bb280cd0190b15370e6e1854b0a9a373a6e1cea50a9e370a9d2c003157d40ae3b9902aa7473b6496d53a180062aa29cfc00315954e761f08472a73719249bb90d721193b1e1bc8ec6a7330d5449d539782fa4444118825ca7270dfc50e539181de4442878c6990d2e16a4878538f844a4c2a7b0c5371ec14e261bc903ca6c71eec7598f8aa37346e4785534d9e224d62999c4ff210d101620282190b354a0e88b81e5250543de18890f707514c0e1c29038a5b7179c29b8692a4ef1f0c3b191a8a4230a7c3ba4edf8ba2182c3008edf190546e679c933e892319041e7844723721242205c40b242145fe20a9010a2e7176c8bc5169862e18cc33050fb8bc240427f7c4990a6645ca7d3c5331dc93ca635b903a9d63105c2f390109017192434948098ca23ca23f3cf8b0f6b0d8486847b38d6e19fa39dc6570d561a8c2d991788e630c2c92c4725a1ae2f4a38fc1f91f4d1c7604080ae8ae718cc3908761220a15cc86746af86d21a3230ac1591de916ae1ce8e4e87631a1c73143079e562b1a0ecc1d70aed05ae24c85330f95059e1fa83f92471040e08b84d0800b0c44001832924ee0c7c87d800506da45fa002c00324ee43ec18883710566193400286050c6624b45448789141e08b454282b306e22a243c48a0f13521c240b787310e6a3b6c7dc86b90e760bfc1d381ed0532127c96d8a70800b14b4001927721f60c7c1888371056619bc32681d9000a1cc476d8fb90ec21cec183830105fe421c8c083a9028607fc1fe81bd000213645b787a4800b000c93b90fb03b216ac4f78003062216ac8c88f8304420dc49988d33000a14b42ed8eb10c7a0acc337864d150a291459b8615092e059c843918109fe040c26681ed022e0bfc38e82d082cf1eb43da871f0d764c0c16841038b1a3cac7f7824707920f349c78505093e0fa2002c5ab06220dc4159866f0c9a15740b387311db63ee43b087a50e760c1c18082ff210e460408183a9074e04fc0fd83fd09b206f400241678b560c441b88003056619348c88f8302ce05ac2d185a904522cf493c858f22d21ecc3d687ab0f6a1f9c01b82010d9a1d8c9a687250d760a8c8b385fb060e0c041d483b107e604fc35741d98bb614b431e800324ee43ec18f8371056624b44bf934126c625c4001880b101207649998978a6c70c4432687311db61c847dc87610e760b3c16882ff23020ea41d38145054640ca999c31106e20acc337864d23224cc430a851d1cc1076618883710566193493c92850f5a05c49a6849b03b149de820800306564ccc9b192770c5e2d0a973c7630e6549de820800306564ccc9b1927700062d0c59b909100ae1eb4973527780062d0c93b8b3ca6c70dc4001870902de16ac39a86050c6218bc35c8b491d964abc57a5333800625fc4c2862f21221eb48c092792665410629691268b570c441b882b30cde1934384816f0e621cd476d90411f721d8435c873b060e0c0417f9181075204fc1fe81ff037a000424c84dd0b55000642d800100a93fde2998ff6a38b03f48e253398b1a433a848c355212129ae26c83008f4710542d847238932167a30ac6330c2a1e8c39187ad2671076693287ab0e4a1eb438f872f0c9a18c48b481d905660dc41a89285065a0b44180808714d54ce616785730cc14c7e3aa9238a5bb18bc84387ad21231cbc35b90911f0549de1aa9279200a3f3a0efc1f903bd108e0c88422819b0dec066523181ae48c2924c0d7249100361f7800c8d4b195c3524ae98b922ba27c0c3691f0140263189008a45f18dc91751d380e6166a613cc271b91161632a8584a3431ddc3be87a51f1a16b419951718ba64cf2810c3bd0b1a3fba78dc22506591dd62e5877494cb0d54810867c86570d4c1aa89848007000c19547918a5a1a362ed8eb086571e44195837f0a161a3459d47d59f72464a195c32b0007176c001852d1d610cae195879186aa2992195c7cf06fe1f343978f1b06561c244bb86310f211c261a987088f231d844bb927912f90cae78d82b30c9a0dfc3e78fb906220c0409491a10f9a1d8400180571d961f542c68353230219944a586050c0613fc20a917112ca1374762832b12fa172c3c851718bae07a432284a123a645c427c51d38942474c874862309f13c6e93b8631166a0c448d0800325ba1f563ea86bb0f9a1cbc1bf8f1b27120e9a93bc7cf1f720dfc159864d0622468418087610cde4604843858d07fa015c59a855d0f4a040c26c885aa34f08bc0fa51a180061a4418f831122ea45fe3568e48a2eb0d4c1a8892aa2d70ecc1e84ec58e5e3d2c76245718c8215c242dc14310b50c1e0238045060d0f2e02b917f22d5049632284c9099a0f2c0925097899a134428c83d09d8b425c294456f839615ba466c5d1263d1a361bf864d1d8a23349c9463f8c7e1a32867c63322e9424e8b3908d077a13fc264508d8c624682830c76123253e16338908c824b049403e4a7d8a22154a464c5db2125127e2fb849e88c717dc06181ed219d0f562fb908e80070d3c1bf82b30c9a464c7dc8a650ad2000c348832907aa118c1c88995062249f42fb822d05fe1cec7c2446387aa0d3c1bf8a650006232453e87cd08c61cbc3844a7d86fe142c76288cd8a6a1dc459448c9869e0dfc159864d2326) (ReplayFast.packedGroup 6 0x208c27f851105f61eac846888a85f721fc00c866b1d661d9444288b90932139c34b82fb0d81208e01e8041099614b4442888f1fea173440fc87f1e9e1dc443e481b8076010460a8e9908523a9a40ac2b725152046322863d10b91f76320904287630de418883a6864723042c788bc861301ac03683231cd1006600c83091122238c473803f1d9201b4037859b102a00f401d80410a564f7c26584470a96122c46888931d5d0c2600c88e300da01bc18491710b36239c40a87dd0586239c035803d007e01b4191830d1bc232fc73482cd0762391a3eec0190fb90c26408801911c6239c475862f102a3c2c3e087610c9a217c322803d0082197c33084ff0612133c31493a69023006447188e711d618bc40a8f0b0f821d84408481580d601a401f804100da01bc2c6858f0aee237a408c019219e239a3eec87910bd060e2ae8fb68033206c035803d0076006400b804100da4cf44178f77030604c419288150622207c30b86230c424fac9da84cf0a5a20441b685430fba20c41af8bc11965207e41387b91ece1aac41188310c5e1c8a40dd33d105e207c7bb865510364f7c4118827082e14cc24c87dd27ca14a43be8f8d260d206e03580190a5614b43ee8827103620c41b0862f1fee208c0988f66a67b00f4020913d2292185c31093e727d534f62e285cd0b924cf446a4bd7991a2f5c0c58d3ca7e7172433f53f19afa0b346cb53ef86220c2c42c53ed8c5213428bac35522e93dde7bb908b27d700f402093e98c2e18842684f77807a01047bb908b0c2e18849f3c541099d1afe10283f70d7d4c1e9838814a7cb05bc40a5327991e4c9c69f4c75973e32240c38c749973052c65c53e390d245c443b510d81020344886871c90f3239c9458005056e21e29f0c8ab0a6a22f245cc87f0a6a2212454d0050ccd229e46f85391135225e4548539112d224e44985350a66229a449c8b90a6e224a9efc03d0082144426551718c7645c28ebc04f009617042dd8296a2d70ffc8b550c782ee0afc94346e1a18e1b848eb53dd8c8a0c7a9edc6710cea0db29ecc4ad097e18aa9ebc93b27ae190449b53d79272191448d858f0b8e18f449e835f23ba1f043b090cea4170204886920aa7ab137477f43af875e0f629e9c0ff23a14f3607493cc9f430fc402a448787f2121c7d08506a7a3137c02a51cfa622473a9e7c00312653bfe080885a843f087c77f51c58fd6000c402475b827a4712058c48701621d6a907c153241d4436886809e8b9f0fe442d44fb809a014427d45678b9e159a9e6c27f200d4f2e076815f25e54f260af92929e7317f479c9266a78f0c4456853bf834e07129d3d3b510bd4e3e0738294a6ff0cec1b652e9a5d224127fdc1851ff54df6002893ea5fb0b8418f52618d6e3f3a923c1530389457e0fe8f78a0031284288863d20013e6e2048f9a968b2d143e651218b923d3a87ece3d1d1e0e746e650b18b66491a7fdd37d0cf53fd624c90fc9d37315c22d8e9a9c833a9474f845718b5202e2f3880a969b17b432a931c9697105c80843978c5e17242f0864916962d341ca8397231d2d365a5862f0b921784324850b21fe1f441cf915e9697172431793a723b92ce61b19266906f00fc41b48a38806228c276802b07d12c9e32883791f8d2c3e2eb81e324c12bae83e84f89593122c2234a879fea3f0a232c5dd1ef510062008469092a11942e14a4985ae46ba4fbc5c10b6e4dfa4bdc5db0d1d1e0e1858e608c1b27dc4bd8a8715922ce40b783530f06183439a86b925f22c9c59c816f24a21dc4587460d86ea0cc419785a90c26183479892fd0f991e0e5a6938f150e2b241c58a49167205bc3c18f8d0f8e0d4c81886ab15d62d2a543cb3922420e145438b4d0bea452492f913d21622c9c7b186ab161e1264299834f16961f2c7888aea950f44841c28e411ff62a1c348837906161ab49b0c31f1c9d3fee98191209c8344841c2897b1c820d9c7fd4e4186f22a1c18f830b06ba4d847205121a77e44845a593c58a5a1aba7b8c5db06d23dc29e1c1650f094efe5a6916387124512890c97b14920e0c2f4865122c60d845754ec58d6e41c2575c67f15d619f25a2cf4b24a12bae31b8a870c6a2d142e88ecb15d50cd629a849922423b1419a87cd0b521a6a858c6232162059432b8b270c3e2ce424c8013277e2bac9e0c7bb0ee64aba9dfc623207208c47aa8a8712f60d145758369201e2d2a9c7d14516994d9e24c87caa57f126495f53378d3e045297cc3750a6a193c24c835302de14a489092f88c2315749b3460f8cde19ec3e187bb266e4e3a199c6810665182630786030c1218443d453198ba24c629dec2dd09a149a631a9268a4cf172433d50f18d721f4c3be8f8d06ea43c22c3c58b0b0e0edc93353bb857a08e41a642ed8c8a0bc4176821720a94ee61e484d08b4f3acc3b984990a6a169c5e94ebd893214d475e5251882e4942807c5d1201d49661bb925887971d8c1e553b78bd20dec34d535f8c26182c302835526bd0cae195893f06c22b4a9dac645007e00f4177528b8c8a01b401f803d00d64a2a9d9c58b080a161a771c23106ca3b8a9d8c58f275d1c7e023871ea5bb0d5496e53af853e17948c753ad8c2614a29bcc38920714bb62f192ec83b719bc9bc41c98392076a78ec19f1e3942563249094a757000c55053a986aa0dd48135095a12a)))) (q (q (ReplayFast.packedGroup 6 0x1b4133826b0f1e07d45b243e787ce1bfe00e88e3061223ac00c884f0f9244b43e187632352163401f80410dfe15dc46e46ff803a0064427830911d644b43e187632352163c47343e780320f9c3eb884a87cf0f9c14f86fe8faf1f2437f83e70612006400d806d053e213489687c10ec207d499c92e08dff20ac18488e10f921bfc00c8847228a0e24436926b06b223543208d3c8dff00641bb884687cf1f24184801900d601a403682ab07ce213447086ff063a0c2c1bb8e090712495443b46ff861220c41f3c7c906be18dc334801900d201b4155845100d60c9c37f860d108e0c5c5b388c106ee0e9c1f3873f0932426237fc7c906be006489687c70d761bfc4258317074e0dbc96c46ff8f9244b43e386bb0f861d8c2e4806d00d60c9c1af801900d20aac228803d007601048d4933f07f64fbc6508e0b17ce0eb40c88429028a1bfa3e4c309003200fc020885d1072215c2e485e5053e216440f93ef0c9a4a048c788530b1a15da3afc36d25a91c9624c85268d1306440c28bbc8aeb07d497044278bb61a22184d05d22e2007400c806900da01bc355884f11ba239c47182ab0b360a7c2c7852d1c7500762ba875f003a109c1848724884f0064034806d055615d401f8f44803b1d7c00c806900da0aac2ba8427003a00fc06687c91e8a4f8a3e4c4270ebe03342ba917126820c24429475f884e3d5c2ba801900d201b4155803f0ebe3d14439475f884e15d43e6872f23c20c2442c47258c92109c4368857096e0d5c3fe4575803a2384213829f0ae918460c58d508aeb0074472801d11c2109c2ba88db070645ba2bac01d11c2109c01f80410bae41142bc857510ba18b42c692568ad3191476944b7856215a2224c16f1085109e00c8847003201a403682ab00320074426884310a217840358069007600fc036806f0bb63d143af825b1076088492642fb8bba172401d803f0082095c96b8299089211f4919938084cb0064034803b007e01b42ee82310556096a024c6b724cd007601e803b0062007401f804100da01bc132842705f612dc26586110e4a3b24223859b08fa122c2a58dc307d23abc6f88c1319c23a5c0a28e9f040a03640244725807a010425b84cb09fe099421382fb0c221f242f0803f111a18bc392939b0b1a1d962bb8888896f109c17d82650f92178429587ed110a21fc45c864f06c23dd2213c2650c82109c29584b7111a208c44444278c8218b413287c9007a00ec01f804109964f7c27f842724ce0d3c3088765111a27dc8db47658c824e6c41788888c2300ec02088b915921d92213c7c90f821eec3b08eb3084e192484693e126ed109e3e485e111662f4c46242658f920994213862d2701109e13287c90bc2109c8bf93810c5e2312213c2fb1e1618bc45942658f763acc1328641084d09963eb87bb1d660994213c2fb1eae1f242f08019108245fc42142658f763acc3e187630d9a1f242e485e10cd60064322883910a621642c791670a1617f42fd842704ca18423ebc7d70c821eec75987c10ec21f2400c8f57108a499442547d78f763acc00c82fb0fae3d5c42147d78f763acc3e485e1003245fc7ab88408f931f5c42b86370f923c2c3dd8eb300323d5c42347d78032211c2f487c90c8a0bec3eb88ac90a30064324884a8f931f2401f888b10ae3b242ee88d50b9a217c42886490c19217e00c8383108d214631b8019108e17a41ac902710da0d3c11891548f930064034806d11160aac01f8ec911aa18d43228d3d0032211c01d82571dc60d3c3e4886c903f18bc31b885887cf006400d889d07ce22b240dc2af030520467cc86988fe717842fe47d7a2fe23023adc0450eb5197e31a8f0a86470de4813430986d60ba217dc03d0082128428884ce8033214440f82fb00321a44036806f06461f74356859b0612197c42f8f511fea1f5a32fc03d0076010440d8c1519c63ab429f85471d5e133c6e88535094206443f9430980da01bc00c881f10a21f7417d83230b361a4435686450cbe204442f83170611197e31680190c923d447858ff50f821d8432f87d78fae163c456909d11391f5e44d87711155197e322862d007a00ec018803f0082206c74c8c151be6338c756865f0cc2151c1fa8203059605246e887d701b201523eec03f00821f72191c03f00821f74428881f00320c8c46083971195217e46d858f11c1214601e80410a5a132c27f9171103e006442888bd11821abc84a837510c5214601e80410a5a132c27f863d09a218a424b91712002207c17d8019082a214446a90fb1155214600c863110a222b429a906c90a318c42ae80190c9219ac9cd908d0a6a1eac945918310a1207e17d8019103e14b446288e51ea2228442f87711165217e8bf85e10c19207e9ef88b305f6207c00c48278bc245fa40fc60d0bc245fc46242fb803200f401d803f008201b403782fb111a3b24295882711ad0bee00c82fb105e22248b88641111e34f44428ff5103d1c96324803d0082132c9ef84ff10fe197c3928884905f1a440358069007a00ec018801d007e0104036806f1d9214ac265844727be11f42a5848b0b36235445583e9114e304c6e18eaf19c23a5c74f814501b2165402442fb803200f401d803f008201b4037856305f614ac413c4cb088e4f7c2a5848b0b361d947c88eae8ecb1a44449889685f718c42ae80190c92) (q (ReplayFast.packedGroup 6 0x134e1ba8f311d8642d2007c0d50e321c5c3828fb309a6003c05748a7845a469a10bc21b042e095a452c2eb057207d2450d1f5244522760a1850d1f7e01ba44dc3791d6a3b1a44bc5b50b7610dc8fa9216912719fc33e859d0c023dd2448c1170999223e1c4905a911b0d4c699488b836644040d8488987024302442c21505d50cbe309832e8c130dcc304470d882a467c78543ab82de0eaa307c22506aa179414f85c925ca1ccc3e18f1b0c0e499a304c3550c1d114e1b9835503fd0eae1aa92ff1f1a01a43e386050cf907fe30482250cd217242f2829f0cfe1f0c3dd87c70e2a1d8c2d88edb0d7609d4139933f25464bfc1d583a701ae114c0ff870c8f4719b43d143bb909e0eea439c5d110e521fe2998f7490fb03c424a47a786aa0dd479887cd0e5e1adc33e86070f4d21e623f88408f130dcc3c448778382070c03e4873806600e4857486d8cfe3c440b548698bae08c41b292c103d23b2c9544017802e3e6a248c0170921049600b812490c7005c7d5485f802e48da42ec017247d142600b850890b3005c81b4857802e441a253c017094d214e00b90de8953005c254441f802e107a428c0171e91213e00b8f58909b005c77b402f802e00ba03ec01700f9212e0a193d087070e0c9c947dda19e1f743d548478ce64d92422c6210c4a186c9bd4843802e10247c748418ba246e219ac64f06691c7e01b871e907f171c976483d8c9a45023f6c6350fd9099e23f82669077173493445878b76161a41cc63716711d96318876487cf03ac1f343af87da0eba036c42100d920c629792a48e3b034438e482f8c8a4132415c645207d0bae32282ea85e319141784823833e46ca2b6c6450ad9207e3229008902b0dc494247fd8cd248ba3f6c66920d51f8e336930a8fbb18cc8c147d98c5e43ca3ebc63321311f2698793008f6718c493a478f8c9243fa3b2c64924e11d7e31892788e930de493e46cb809e472a050c6452329006e2e5930480234c448f8400b833a41f2003c42900161b2c05080070022006a1ecc13d01fa138c1ec8c3885a736b41cd8e488207175c32083cf1d92075c0f182d30206113600b83cf094a3d647a480a708991cde0a6814b0cc51c262458f1908ea492c89d46e1838e1b8237fc25304820a0a360c01700a20fa420f801c85df191417746b58112485a205c017081517de2718fae8b57011c35a81ee8b43034c8e743d98da61d2c7e1801107b115d607e91d882b7056c80944498066034435943e788d6031a1acc0ab049e47d2193c675056e46ba18ec0c30bee0e1480543098a72276a17dc53927350ba62f187630eb211fc814429d8ec23ee4326830d219e09be17f858d25a1099e20885e308b9099607a8294846f09b41358dfe83b7310461d8269189d0736665819117f50306013802b0301026e04d8db50732368a04dc3a50b5501be0a1812a80db08dc060809a80d31cd47c686b90f8e149c2d0867e8083176c12b825d039a07aa01fc70900631cdc957401d87d247ec2bd8476803700e421483f30e9100662d985bd04bd005e00c801700361f74422401b803a006400b883b056600c400d83550b9a18d481184490fc500c600e8019002e0dc441d401786ee00fc00e8041002e4114434801b05d20d3c7e787c70d761f043b08fb90f7621cc31a855d0fb219a4018928b055a1934188914105fe460484386c1074e050c0fd83fd09b20a7402a403f8036005c1aa8373007e18bc94582ad24a63c6a01fc041002e411446b926b003500f63d98798803b205400b401b802e0104822806d00de166c184806d0032006c0fa801d25c223aa00bc03d0b1a005c01f804100d21d9400b8069111600f42c7888c807b005c01e8069111500f601e80170f920c24035888f00d30064034806d05560c24132875e80d749dc896403d8032005c1f387c906122134423883f107a18dc2f1826506da0bea01dc5331dc1005e1f38019002e20fc44e85e5061222942e887c9007e0104896829f0f861d8c2fe858d114249fc2bb889a802f1bfc00c8017108e11fc2f18309109a17443e4801b00da00ec3e187630bf616342ba403b8ba244aa00bc01706de451437f401784ce00f418488e10ba21bfc3e4803b00820d64436801708b220ac1c48c0108523a0200bc01700d200641f380c900d61bfc1c4882a80d700ec0208c4d08522e3201ec2670f9201a403783e7084a125400b8019019201ac01e806d03b609bc60d82cb063a3112137c267061223842e887c90c6e19a4034806f07ce109424a882b064e09b413787d70f1e1eec78547d7803201a403682ab16d10c9e18488e10ba201a403783e7084a125437f87c9007a00ec1ac886d07121ff45fe8e87199a064474285491b5d076e18488e10ba21f2431b86690bd601a403783e7084a125437f80170032032401f8b61186e20ac78587c30f7623340ed826f10da0e246f4426780d201bc1f38425092a1bfc00b801901920c2400d803f00da11fc133832716c22d8c61b88310fae37a48ef8dd3055609ac6eb47d78b9609b413787750f1e1e5a193c327003201a401e806d05560a7c65443278f920064034806d05960c9c155829f1c190c9e035806d064d099e2e587c90cd218dc33c847f0b9617ac208806900de0f9c21284950dfe1f0c3dd87590ec617fc2fd858d04ce117c1e9858484cf11fc2e580190036) (ReplayFast.packedGroup 6 0x17748a2937f06760bbc06083d1197933b66768cbd27d24514339937f0d420cec17782d9012e47da676c673095633b48a2937f0d42382404b8df099db40942c24ceb99d60e641d28db299d738841cd8d90995b19049dc802e993b19048a64349869207d2148c5f50521282614f8a0d14062814504859e991316d498d43bb877600ba617cc2f191217e46e591d119b932266178cab23a2363a163cc9d1902321c1638c8885930b246568cc30596379264cc15724110b2665682c9058e3262656cddd196e0b347214ba1995a30fa01cc035007200cc5d04caf8c82078c2688b4d109d2e3e5c78cea98bf32bc62f8141190d1afe1d286be971f037c5c74ceb971e038c06d8bd499cf319c1fd8ce70d852f3e0228d0e84172e2c6478bcf1b8a36641058cfa972f00d401b8033172d30ce1a1862a800f319c61980071a2a383a048c09108ed077e16581de99cf34546bf4cbf85ee0bf46fc4cbd8c3a4fb265ac0e5011237448854cad9b1e17e46e54ca98ae20bca653c0730b3619542f6858b0c820ee2090d11d0241318614f898d08fe262a4c3c3b92086406a370cc610dc117de2fb901a91534b244c388a91325319668b8e4307463832631c1d3005d31866db8d8919ea33ea61fcd8d1b320e7c6d2470381be30fa370ccff191517de2b18c670bee1b8406f81bf0df21b6c3818c6518c607746304c65a28e374c67682cb19cd1b866758d0b18ca34043708d068bef329c06f81bf0df21b6c88e83a518e632f42fb8cb4994f32fc6388cad194e32a407085f6997f447407e86d923a21b8c07087871c5a138c7194ca199420e846514121997e0482633c14518cd2fa665593d31a9d2ec6339869f066e18aa3adc21d1bb5001e23e8e1717d21d6c5d8875b000e343270bc3f307f638a267fcc850bf2324a67ac47d19fe17e467a4d1787420e9470b4bf1a5e20e8470d46bf9a2e32dc72c8e511bba1afc5f84ded8b0a36d61db83e89b2711247d980b299f736dc3ad8cfa9b0745ac1d98dba9afb08146be4d7f9bbe08147314d158406082c6f64d058406082c6c14c21808a3082681c04f041e01f265fcd051a060b3468a4bcba1762f2a64ed3f105920b2c6bf4c97993a32fc1028c96993b080c1058c9c979f11f45c58cfd1b962f3c6ce4d0585920b2c6824d0f8086308a14bc235070e0a5a610c043184133de0a381491cbd32e60a68cb8995f051c0a2813d19ed30ce6548e351c4a38346198d0e91d7012c4754ca5819e2e2c025807c97d332a46578b9b19422fa46524b9f973a0e845cf4c33841636d25f4c14b04160fdc0034bcf87f6082c3ad4b8f971e03640708be8971f2f3c06e8d8c97172e3c61980dd01ae2e2a619cbd501a230ca5c7c0d901c2034c5c74cf59b1a364c67a83fb0eb5319e0a5813f18cd30fe8778c2f187d06d60d88dd70369382e2e4862f1e7138263228ee89be70a647f583a3073e368a6f0cb4d1bc137c63118407263a21741d983c9203137a6317870c9bc307844274ddb969a01f21ffc05107fe01f26ebc673026a1a7c0884dd3828a3c1c09043b9a04a0fa41dc84d09ba34524064484b808a212a5c9c04317261b447d986c3089200e45d04b93a1d648345c94dc389ba3ef26dac3f70eb533fe649875b19fd36be3c390c92239115e56080051681113e22b91ef089e0eba6d4c1af20f934f632282dd0c55338e6fd81fb1c2911e6105932887b7137c8ec847907b5333613e820f03e91cb65e081950e5931d62f78675068a215c311931c862b0c5418081430cc522a6317835f062e22a48ee4b95831a063c5ca4bc1978231d2663c187030a2eaa1ecc3ef08aa0f62648cc0b08523a5262ace4108b2115462a4c4f8406081c6ed46118c222fb2626c20120cd3116002860c9883000c3064c3b87460e947214c1b800a260a2f5c2b70bd6410449e45eb856e17ac49f8651186e306c3dd8eb31e6624e260dcc1b056e18a430e852b207624dc76483cf2779306e15b892f20ca24ea313cfb9107917ae15b87eb0bd624c442f85f3127624e431389090bca30ea313c62f0c4e004c116892f17f23c2c49b87c10ec21d7a2f5c5eb056e24e42f18c3b12120e2c47945eb856e188c60d890923c624c449c85eb1877172449d8c3986220a7c326862f2502463c97189369837188c8a48c1a986f0dc499682b706e230dc3118379229224fa61bc37118370adc4794c158b961d8c3aa842b204217ea600c8511df1102e0af80f508152ff61168bf98bae170a16cc64505b12f9e08390c4802f012c00b4bbd8c3a18a4264414d829205340a78c86971b08f4126828296d30ff40a6805496cf05347d8489386c240ac3dd889296cb43c497c4b63861a183219ac16f06692d866d88ccf030a359259ccc4517e24ad48864ac982de26d24fbd2e91375253e0e9858a91d703a403e48e7981a35d40c58cda91cb013c109807c917b0ac445e48e3832e065464848e1868a0afc0bd48df891e123403e48dd8b6a16cc025805108f5236e29a8537129d235e5fc8cc7032236a246ac37f1269227626e889c91a316dc2d98f9c919b47540fa478582de1e12465c65105fd23160b792509183480c1608180917b0abc52c48b9855e2982459c2871fce170a456c645056e0d9c91448ab86ba476a1abc357096d0cb6158835106591dee7a981f48e2f0de4328835505661d243bd87bb22ad))) (q (q (ReplayFast.packedGroup 6 0x3222106c00723c6007435585190a36153c339858507c647e45c686ff051208341b6864500ae425c31482ef21b62132106c54b23c60dbc355836512160cec18f820d0479007600385190a96146c2f9847508ee19545a68421003a2f5496b8215007201f48fc82a9222d00762a58519000e451432a86ab0a36153c00e82530c8a0db42c8c90b20bd00762f98477084216d423a83e3228a1954339801d0072322491e875b0c820aa42bc820b89560cfc5d8820a807344546578404803b17cc23b84210b6a45145a686550ce647e401c864506ca217c774801d109e06c40f9838c807319548fc914506de17cc23b8b8b08a219cc9bf836d0362422c19b9117067e3cbc01c823d846e23ba01cc31f0c0206c411e80391fa6325c2c8862d134116462c88b93183918b64c789f326a227c2060cdcb018245d44794097812e06d22c3c195178d0fde6d38bd9031e34fa1dcc925120e246c935892a841717cc339836d10ba0e34025805104150b068cb847525ae08544754039847a00e46828d7c846f240c39888f0807300e43008c21182e2eb46dc83f717263de436180fd0dbe1b4408f920d1795083694e823d0bf237041d292b4841711ec0d885b50039074e11b81da836b319461f409799ea2e3a049c0f904ad00ee1078d030552229200ec11506764dba003c673003a12fc25e80070bae15e432a80f8800f024c003801d097e25ec256815d097a19cc2a585190a9e19548a2901b1dd203e4781836f07d20ab412b9129024e009c65a882b05ae083404b81b500e602a42cd8ba10416074c01d890084172fc472383a31c2500ee4fe89d513d6278401d89b683a7163c4e889e713ba270c4f985331dcd03e60ae8f0322324f6204bcef5020e025c04580f904623c040b1c38902f503e604581070301025e12b898701f2079403e920305823f4434f92908127007425684bf0a3248f48a28ee925c2074c784402d8cce372a00ec0070ce6146c28c801d0c82175c1dc802d0caa2d342f685850b32162c6ed809304ba095c11985f68127175c8fa80a9161e2ce47f488a717f100b628c801d0c820ee42eb851b000e19545a685ed228a16142cc858b00fa03bc2488b0f1e11007600e86ab0a9e14642a5851b000e024c04b816320360ee481283e90c5a1914013802b005a0edc09a81b1041a01cc054859b25c2082c1a493d711f623e447b890311ea0d547fb420da44e02aa105d29d25c219942fc820b21ca2132105cc3b187d058e3399207196a314c34e93e9086a44e2090ccc3030a357204bc0930a3208fc127923d02c5024e00e854f0a32152c28d8007084619542f6901b077240941f48645007200ac01691bf026a095c91e8f7d25c2180410788eb194a082c0df86f90df63eb436d8bcf02422e7c66e808319ce31da00ec5190a36001c339801d0116024c32083b90caa2d342c28599022a01f459c80a9161d024e28d80070a9e007404b92090126022c28c870301522384894843527d20b041068586971f372c73c819319b923862a7854b0ce63be489c922702fa060425d933726ad1c0e003851b0a9e007404b851922222e3c039859b228a406c970870307d103066c585f91b49025e04585bd0d3a1a8465a9209036e23840be4093803a146428d80ef047e093c3ad8162803b14642a58007012e095c4c38bd50caa451406083431ec63c841c4911720363d1c049801c97ab16d483142c180fa0b047e884fd03012e3e01680250052498c1e8818127d213f24c3c5b326d5025e28c851b000e19cc32a8b4d0bda261c32085d7022a025c59c8491161d2ce64278cac930f451491e901b25c20fa4107802d0e07477c7a346e1a7322602211c423259606540c98ba68847323c2118bd88d7f0e240db46679cf2065460746659b9635dc0c28cdc8c03319c62f423d847a324c5ee818b1a8117de88a8cae818319cc06083e9203619042eb92ee84830904824458183162f52003c6ab000d094e0ab8dd6842705747fc4007800e029605284bf095a0b6c77440a5895a12fc28d812702123ba2003c519000e0944052831f0c8a0b544c384ab1c110296003825104aa092c2a785190a96146c33982530426191417783b9130e188c15d901b196a04d476483c920f6217405291f5011623946ed85f50d4206d40fb86bf0e0617dc370839d16c1084e129800704a2091412a85190ce60db432a85ed228a170c19b8587067e084c4c386410b35094e003824504aa14640b1c67325c216146da8580800f1464339800704a6058c93782d50caa0cfc8224253800e146418f86450772161211ecfd319b900f601e85fe819719943008666800f14648a286a1000e08f406586450772406c0f485d7208a0bbc12d82331be1032e12991450d421a7c003823d0a32152c28d867306da0e241188387066e0cfc22380cb0432445c6538dda8197153c2a5867319122fe42cd807301961afc5c786e118c20e9414f8b388dc34a745f446bf8a9e152c6e08c611b1d08f628c851b0ce61d6c123824d047a48f465382a90b86190476490430afe4e0c1da4007a28a094c2a785190a96146c6768b8f25c216141dc902507d21914223802b06da32a409a8389070e1b840038c610d7d001e5c7929d000d1b862a7854b0dc23704630929c99eb17e494e4ceda28a1a8428c8673049a08f46f685c284a7146467682530bae) (ReplayFast.packedGroup 6 0x43aa2bcc5d70af1329e7fa93ce994b3aa469784df1d39328631084c8992f37340c98cde98db4f3c4b14c6781e2444203ac07523a530ae49e8c2b13013196317908498c719248ae8660987b30f44fe45298bc24dcc2944c61a6ba285a62fc9b906a2269a62ac22f005d30fe7658976987b000c4dc4c3b8c1a00145664b5396ba061c5a94c139af6304c0c58ce0985f333c6b2818b17fd30ae00189848f930dec75a935c81f31f2407c8d9c984319241ba82b120c23ada07cc7c901f24caa60ecc1d1b1e036c5ec4c1d81be03645f54c17967e4e945a14c0f96a200145694c0d8096014423a4c07883e11da5f8c3890d492fa655d8d33147d06de0db833b03612f761b98f1a8e873d3433e87bb0ee63acc3a1489b8616226a5e5c6bd1d8d2f267ab8a3e91133b0c4444bbf977e33025e1c3e1005d09ee140827b0b1500f62e4803c84d33f74134826d187918463088cb085b3412c7c0817c8023021400841cf85b2073a5e0c3f30e3d2efe0c88bf48d131a246584bb9830a32da5d6c10110a92eae7e08474974f034c0df401181c200425d1c20f1e8522f60a28cb891730acc45c4897858622f20adc10902b511260218448861314dc18441f98b7e225a0eec1f903b90f1e20d83c6974317949724b9f83d24a0a000c14300012d5e31b8ffa93e32d5c4f88b5c897712ec7434b9d81be03847184b9b99a635ac0c58c048c5b0d2422c88cc8137026c3168e22972b0bdc17a8d08972710649134b919d4a44cc71f4b8f9d22399c1cc8e3e949f19048ac43838706293c1be8ad0949f0e0c5274b8da38a203259cc37b22b525466758e111c9a0e746cf48db9672236c4a8853912b92ce64b389710a66256a504d10b2382481c20c8f84940b28149464a0785160a1c2204a05940a14dc29a8afc940b2c1c29c8b1e88cb119490348eb91d635b24f8c18516b1079e0f38c9c93bb470c0d842a785520a9c03e49d1809a06c43f049a19cee35d40c48dc8847b268411e8c8f031231ea11ec9a1032608f24d0ccc51b4e06146af498f9aea336c0c28dc8920f30346ba81871b9123de5bc818916b123ae6a785f91aed238602891f907c6318a2ffcf370bfd233660e8b91031630aa454cdcd1822061c6bc4007800e40c21dcc3b91b29229e62a8e9b1c8115e60f18578906f035c0718c428eb7036c06e8e36839b07346d645879e1e331c2c38c7e8d4f0e249a986a70c46428a396c5c90b96252a381c5c92466499a37fc19503262eaa37dc1450296330201dc03b030e06145ce45819af2337c0c58c108523160463b82911a7516062c08291030e2e8a2c0c58119151b7e7e290d885e32174178469d8c82045464e81e316711a260c88bec8ccf06140c98d628ccb177412285c28127024c760462d9b2a0e6c70a45f7831606345fd45918bba09722c3c191179112ee2fc8e928957252c23f8958874337cc7f58d9507423852225c189030a332201cc4bf00711016055825523e90fde14488cc84830a7c13a40b981724c9a0edccdf1b9a06146bc41d383a6076c1208e1e877332c40c28d5086933354603818b1ad9084e41582128123498c7e8817b083e0242164ce45074a3862163c4190bb2112a160c3f705822fdc0c38d5e858306242c3425384a6363a049c0930d12061c5cd4291830a06445e1425397d60644655424387323862120c2711be9058e339811502c64bba11ec18d1a7d083689484768417363c6d3839f1b39072e15c82ee81f30e7472540c1849a3f3205ccfd318f6061c5d340078a82001a052c5c910d9025e3968bc1172a2ee463640938d1231c201dcbbf032231ca00ec35306c226e2003c673000e17cc2a5801d097e12b425e803b08ca41ec90384770caa3ba442f82128077007425e84ad097e146428d8673012e1954774809301f2084c16b9043007648f49704097814a007201cd3d905b6084a00ec0070d56152c2a785f30ce6007401c8f69014e4b7c20c85dd1e3202a47aa8013244e012c2e184ab09760ecc8a28245048608fc1178ee9200e00bc42e80fb063e025c1dc82c9058e03848e88ca1074a0e8c6594097863e4a7404b82c7074a0d746a981851965025e14f8a09140e12645024039803a001c355854b0a9e17cc83d920708ea11dc32a914507c610840558073019e03bc05c9129007247e40e590db083e213c04b91bf0c8a425a04bc0fb23be19cc3208057022a0d2404b80c123a230bc66a40b9803a001c2a585f3240e11dc21080ab01de01cc2e085b508ea14641f191450caa1aac2a7867304a202e42bf859b052219042bc8253041502e62a58519228a19542f984770d563cbc8ff8cbd21b60bbc1b6859106de1aac2a5937f06da43940d8908b047a4a7433285f91b820e9472b401d800e00742ee92cc803b152c003801d041a195428d85190482465c16085f704ae101488a8837017232ba2fbc21d11d50b061209197009617cc33982c122d632f42fb864505e20794268807d017237822fbc5f711d6083c97045f784ae0bcc97042c18c82175c2b88b0f17f247f4116877a848311bc1608bd4841b195400e86ab0a32152c28d80070a9e17cc339820d0bee465c1208b8d07c618b41b68667230e448c65e82ee8ccf2fe482282331be20cfa316c5f30b1a478c1b783651216422c19d8f21047a2ba427f929d053e22a22fbc42108de406c2cc88eb0bee)) (q (ReplayFast.packedGroup 6 0x18bc188830f143621bc4358a9715760ddc75c84150f861f043dd87c70eaa1d843b986bb210e0e9c1d4829b22064c6455881870e490c3e188862f24ce1f043e387610d761d7c8c0858d228a4b841b79117074e0a7c64e8a1884ef0d843068ab31532287455e887510e242ac1bb85e5053e10543e187bb0f8e00f438a87630ee61aec24291a90e4a0e9c2c6830f08f21b448758276848308941b98240875735f41d5433f8ce6122c96f852b181a02fc5c983c50caa45140d381ad0aaa0cfc25e885d11110eae1ad87a90f6a18bc1d592670f763b6c682930914691ed6458860c8f5329ac1ad860d27e61eec76d93091a6629021becb4115e60dc4198c16f192505fe1bf817e83ff0ba451c81ff16562b341ad82b30ca60dc459e816f09321ea401f863515de3da45a341ff947207fc55b86530656172417493f315821f043dd87c709321d843b986bb06623dac54e92af06fa2b44317875f23024b8c563437d8656298445c836d06161ff45bb8b5716f615245ad433194420ddc14f93c7074d07fe51c832b05d217240ff87b5164507fe0ff8f6b066242ac3dd8edb000a4c245a043319aba2b9a0ffc1ff1aba29120ffc22506fa0cc446781fe94731f9c38b8ab106f22aec35ec3610a6a1af23f3c5c90fcd234e32783791e651d261ad88d30e921eea469c5c922c122d6324864f1565224e32785350932224a436c86d26ba2852436c64f17a63182226c62f0c960ac4226907083ff0d6c112837306622cf446981fe86630d6c24c816f00d20cc2362d0f1275a1b123cad35f06ea01a43ca8f11065d1ef68ee8a808f630d843a146bd8d7a1ef23a0c0031499136678f90b686671ccc5ee42e9866613643d88ab515522afc1748d7d143d0ba6299849915962b3c1888377053e105c32a8741074e0d742908a5f0ef21ddc174876115361d7c6a047418caa0ddc3a0873f05d21d8414e8a9b0ebe350452f47b18f622c44594877d16751ec66be87b1165a341c51d47b1a28a0dbc3d88a430efa28c23d8c353044a341458a8b3f093205bc3d844d9866613644368ab1153e2acc31793810f861d8c45a8d7d142922d65588ab3053e46a493f87750b1a2abc7828a9290db21b458e860d02de18bc1b882b314c921b66be886c91630d6c45a88b103fe28e2436c5c90bda1954307886c87572c741d58a3690db28d43dad3091f0e413a26cc33309b221b455d860d154a05ac1b087b490db35f42e483611a1a21b455e8a1723ba0ddc14f83111f9534365538a130c5e0c441bb829f06c23f2c93344d9866613643068a6b8c9618bc848831125ba167c15983710e4e29aa26cc35b1a1a18bc93387c11f721362686cd0d1afb0e2c8a24d0d86b634341ad87731db634cc520816b145d357624c816f119701a498447b58d721f1485b45978b1a4c52199c3330b2d1a6e0028b2e8b2f165c55b8b2316620d6c5958d0d1db64c222cbc59716423e5c57f85e7156a0dfc32888cb0d35165e2cb8b1d15622bec1ad87428b2f17242cb8aad1e9e2a7a2cbc35b0b2e1d0c0018b1e8b2f0d6c57b837f0ca205bc2cb43338f6a0ccc58c8ad316861df63be8d5c86670cac1998aab159a17244368ac086670cac6618d7d167a1834299862f066535f62e4886d08ad330e0028b168f6b1ed46618aa915962b3c29c93770f9a3d2c0b58abe99870d4c7cb90f125f2000c59f487fa7422c52174c7630b9611fc174933f0be2287a3daccc310fe17242f087b51ac32f4c7a08aa090ff2a9455d836110fd330e1ba835b0c9e420c6618b050bce1e9a661ccc31e65165e2e485e11e66409c3e686070b2d35762998cda9a833b2c56245718b1a15c45634d378b1a163c7828b369a2f178c2e4847f003620fc2fd8d15877a2cdc687c58d0ae111363dd87730f8219a424c92ea858b177422641838ec218cc2e3858f058a060a686c7bb27e521fe32785e710fd14c629886ae8c1f0dcc30747b18a661ec2685c29f074d341e1a98d0585660c443c44333a69a0cca197c32f25f513661b8859f05664b7426c883c866705bc9278332853b0abc14e4cf5893214cc67a87ca9123125c44882d09a030c2c92c43338cf61eec3b9816f0a4a148c2d7861306650c0e0f6830283ff0dcc0ff41f383e6215a67fd3c3258133ee32987fc99eb1ae49b440b181ae02c2676d36327e533ae73a8d1f09ba39f2673c3791d1d0ba62e582e899bb0ac4319866f2341336e0b792be992f12649ca48cb9d864c223eac2b30faa232a471c5cd0c6a409a01dc03b11c5324e24c803e8efb1df47c6930898fb18bc24c870c8fdb12643f64c27984e06240c68c92984f31f40c98d40889735842258daa842719d4109488986da08f23c6cccb1b5a06146b14381870222243c648ab853e22aa4bdc36912f51b161ba86c50d310b1e29882c697b73e343e393f297a3092c077919d22210bbe1b682b903c20bba471cc8717a2062c69b48d7984e1a1c47188d696e70e945b94ba9992e39ea471c8e317b6064c5d44cd59b5a199c6658cd3897239ea42cc62910b133263a4830b2269331e0218d929987172486844bb8976388a65ec665080932e60fe82071bed216642c834c996f34f412b4cb5a2d6079c1ff4c5f98be0d541af899698d3050c0a48c688237052408d4cafa38608f2656c84f20a200ba2d3c5a70f5532ae07e885a903f163c40f4ca99f6a) (ReplayFast.packedGroup 6 0x7440f3836120720d94434836f1cfa0dac29c87cd24c22c6a0f3c361207221a41b7838503cd07460e88a8516460a3c3298b41167a20e469b8252851f2a145858ae7201e1f0c3b187551682345c59e41d18d5a0cc41ab836f06d61f3435b81d120e229ca0e8c36106d61f3435b8539051e074453f428f851e0dae2f38f3a86af0dac539837906ad0dae19885391eb50d5e18f8e4f067f0c5c3634331960a29a431b936326b10c1e0b58b1885df48445a742e9968a3e5c763429386c21d0c81c886906de0e1435e8a2915f217a432888e283cf2bdc5158b030bd2173431a81e68333105c18582af1d8e226c3e787cd0e423d2c290860505a2061492840db862e149c305861322d23adc16782d107fa081408c8055037a066406d83ac851f3b143e642779e821f3c7dc864f0bce476c7e3829903da0a3a129d00522d1087e9f990bc83cf193c81341d18bc2172441c9109150105fe2f88292805300a48b98031806202f40bf80288307037402f417f83062adc45a8ab315621784296868d224e0d3c52b831703a208b47c583790f9e3ee40bf41d18bc22854436837b053e3e620c1c1d10cda12640c181e715a22b34325852d0d1a449c1a78a610c660c5c45c831f16e22dbc3d587570fba49940eb858d060d079e29a8f85081e14b489390fb0c1a414c52d41838bb6060c43d8ad1159a288432585e5053e14b4346912714c218cc18b821f153a172c8c7858d0b1e2b1c7f88f2b03ce0f34128824710ee094c8768e0e843f20c47b483bd0efe2b1a0c1c4990a6a22d4296868d224e0d3c0c1860d1436296c9ae83170f9e1f343e487611e9606ec75b8c8309fe4cd454b41838a5a1a341a79127116a176c33885e110da1f347a58c830306178454c8a5314222ce418b829f102107462ed8ac1157a2aec46987cf06220de43b28ab90c7614b40e8421da1ae3ada018c02922e600c434d8029017a00c400285db0ce214b4346837d030710640ff92cc8063001401480bd0306176c338860d0bc214b4893803108324b3434681ff8bde1992018c16f0f0a2b7453b837509a642d43058030830731140c18005163d060e2969127000a2d04540835306ea17843278f3106ae1f3c5208fb9045a05fe8ed84631f8d02f60149173017a05fc5528acd1562179c32785390d261f347a59367157505fe01480bd02fe07fc10e821f15a2105c8ce8ab70c9614cc24c836b0306298210fc029233a178c05e8537116a1a4c3e78761043e2acc13b916906d6295a13bc58d0b1e3c1455741838cda40743a78761030645a48bd8ac6843f105c2f19010843b105c2f1821d15a22a7455b847f02d61de43b18c15107e2b1a10ec4170bc614dc45a86930fa240443b184170bc62a4c559847f107e305455741ff82fe178c296863d15822ab455e8d61116a1f443e787210ec207fc54a919d06d646741a7886714b218cc44b91690206163c55c41ff8ec620fc55c85d303a3143c1b5834f0ae629620bfcaab153e193c2f0866b154e2a846b0853509321f443e787cd0d9a3d2c6418a91233a05fc1b58a5482ff1d840c1916922f62a8a05ec02922e602f46208c3a8183126466e8c96817b02f434d8cc30efa115a05ec029208200a429685e10d1a0d3c0bf80bd00062c7c502816f018102f657b8afd14ce05bc05e417f8d1a0d3c0bf80030a723d043e68f4b19b62a0418f878282ff17840bf8785275505fe5028b65160d05561a983752101030620b86c4817b1924269402985d207fc01480bd1afa2b3c3268ab5067e2afc54d8acb143e0304065c5cb053e179424c837706224a8c8c7879b0f32181c7dc87611e960c0406584dd190503062c6858f25c22b1488b8c9c817b07fc01482e915a602f47b58a9b156a2afc24c853519061ae43e98ab5157e14d41bc90ad159d02f60ff802905d2287c5698ab5157e14d424c864f0bde0dec9db87cf0f9a1d9c7a58c831536122c29592bd1e320f4c27284ff0aaa069c746402982fe35f4014403f82de00fa014c1ff05d205fc2f9833f0ce640c432a8b4d228a00a40e18551034e11dc858847525560f7443b809317aa0db45cf8c8881272e8c10e92e080530cfc2f99031228a0dbc0aa86550ce600a4247848d0a8a024c235846724b6162c80d81d117f1024e05e8093195e06c2049cc670846041c9b78c672296024c2eb8645024e46fc8598256817b0db43228093080a09da049c47d06a6059497785c523221ccc39a87630d724cfc51d8a27192e290a014c33f0be645141b78155000e2d3432a83530ce6155401480bf017a481c0d68093012e13142588f031dd203044a7925a8183025c1ee83e311c2217410f8a8b17dd024e32a85f306da2e7c049846f19122e8c2c540938c8a2d341a985f30ce6465c06083e310ba3ba442784b1095e15e40498ce5053e291c521816f102905565948b3b06622bb2014c5f308ee10842e090b1228a1954339815505de06c48e18097015647340389117026a454c97080290ad90bbe32a914b02c6191432091bf239905562108b4d0caa17cc339836d0c8a217c9778ee90362129442784b102aa0bba13bc9dd017105fe0ff8c0f04ee0d4c0b7800302fd121631084ce8757470c267403f86e200fa0bfc17f165909de13b8b3e861f0a7c2e58ba084ef000c5a141ff85d207fc19f827685370ddc68542779afa0eac228836104ee))))) (q (q (q (ReplayFast.packedGroup 6 0x61c63c4191832206145e2444b88962e640c38c6e889706440c28bba87db112c69a412187da0482270d16b23450a366ab8bb91b3105368478f0d0519052e45e814d0295083604c820c850303bc14092aa89b314b4356414b9b36051c0a58c8c89af445c7868f22891b0de43288fbb101111be22c80b0824304846d2446398e60624643444b831a32121f6c3ed0312064c63b43ed9a760634645433f86ba0cfa1becc2708950a3e35580db0cae3d9c029846306fa0fb406d9345228a0e241b6831f067e10845458311051d119e02984b909f10df6355837c88830fe402a437d86fa1104231c1ab228911061be8053063e0fb48a2838906da0d7418584219aa632cc0c28d96880b30640c28c2887db45140d2837d81b60cc632b8f6683a30e6495b40db86fa036c0e8833100510f8e11885db130e2f542e143dd862229b21e6c23f22a10f0e0c58cc4875b1a9c014437d81b61aac0e8436b9982356c0c58bf486c74adc94c8399185d0d5e22084ca86630da444740db8662036a19fc35306c2297a198d3c500610c1e0c58cd685df2b940aa8a9885d3062c6b9428f8c1a282c1478a5c853734cc7c390b6852700a40e883890d564812147c35b17b634ca13bc0031575099e3a08a1e84a71264294424d9b1e353c0c38bea846b02e419d8fd6843f0a7c0f3c311043d074603580158052005406d81d10d5a40e443492c106de0e140d081e708fa122c11a8651049a292c52688e9148d09362f4935d0fa21d8c1268b29167645fc576424d95d24cfa11acb31169e29445a88b4916862bd4329858f0195074606d86ad002a1144014903906ca4b040b281a1035606b40f3848b18ce0d8473e8dad1a3e312c5fd81bd241a020436886cf0dae39ec373876d1f5a1ce40e880a319d639d442a853b00b612746f441e78ab615640e8c365097215a441781e5226104667598f3c81b7036c0148119063e19443568a8b03a22cb453c863306ba0abc1bc8e491c9e0cec1c28d5b14764d743e487cf030a42fa0e8c31f1516399c29a8b3b1506178411a81e68233036c5988a8f06ba2d44325831f1fc22d0c24c8b4f16a22a3c31983170d5a2dd43ab87dd03ae16342c78c9d1691036e35680db06c2194400a802903a2224c08c824d03e629d2126c651063e00a400a81d10c6e41c475e87bb1d6643347c5860d146e0c5c11ac379070a393a113c33f06222a020e8c36103a229fc2e48f8b0f9a1adc3de41d186c218dc0e8865106f24d6c58e41d186c2089c30681d109b22f22113c64f0c6e0d840f9c37926b5036e01480150d5a089c33482350f82036c59584991512183418b831f16ea1f5a06dc029002a1ab411a87c70d760d8418f92971cce07cc06d829b141d087e1bb83a683e70d840f98e4881b74a5c18f8b75043e036a0f9c5ef046219d486383851e4a0c74365824d03e5087e31b87c10cd2087a113cb3d150a20e43e0831f252e2dd47338b23252e3ee431b86690ca60abc10f87a5063a1384181421f8ec23ee432982af0f4a135c2708eb7251e429a0e8c361063a3dac0f6821f0f823ee45934199a782403a08cc62f0c6e29da06dca7b1a0228f2035d1630051005601491630052074400a806b070a036c81c8b4f16622c64547811915ea0d7424c88ed0cda194c15781990eee1c8440d8b490a562d44319810283330c1c59841198bc614cc20b849904c619b4641847f0b961de43bb87af0eaa1d6400d826708c20fb41eb871d0da21d1c329881b0785036e014806b002a074406d82b7250e059408c82e915fd036e00a81d11f2e046457f80db14f104660e88015005201ac3568eb1070a2c442f09011082a2b5c1bc852b1d1d01ae00a81d1005201ac08c8b19169e2cc40b587770ec221a45a4875f16a104669c58f9702322bfc51d837b0d321f347a5931724a104669c58cfe80d700540e886ad00d62c645288b3102d61de43b182ef15ea14ac5288b4f053e2a3c5a883171cca4a5471e406b802a07440358aff14f23e5c06dc35d033101ae0e8801527162d2c9c58a6f146222ac588401580520054981802903a20054035822714f62c0445d88b706c218dc20b8b2f062e42dc3e087bb0f8a1f1c39087610ee61bd435d80db02ca4a1c15682cf05a2433c8438119030a0ff410283ad00aa0a8c5954227844e05ac35c87c5046b41c45448a8d0c5e4e02113ca7106c62c5c32590b70f821d848b48b130b1e2c342eb86410ae501ae0e887b11126299c83887bb1d660de479e8afa802b0744356802900d60a4c00a422386c242da00ac029046a105c81c836510d24b041b781650342094c45d88b7147a2c941b0855d0b9a3f3c3e187c10f761f8c7dc8773044e088c29385250c26126c24e80150dd2281441e88551b59094e2998792846b2c041b0903906ca21a49608b0d035618d47e787c10ec22c5c9998cea814b4e8c928406b83a208d40528a7b160228f4595912d0f861d8c31b887915c201ac2c68f05165e49fc59240a584a629c454483610149094e67a8a331a022c4a11ac1d111261ec45338a290c6e194486641d18d5a00a40e88235260608d45a18f971686290c1bd8b3b06ca21a473e8b350f662cfa11acb211612094c1c2823515060d745a1837904ed094e5418b431612179c0f3ca43168622ac59d41d1805207440f39303148a21a459b8b4125022cf20f3c0290d5a) (q (ReplayFast.packedGroup 6 0x1ff44c9925f261226da3fed211234a27523eec415192e1c944db81651eda264c14f8377074e4b04231430d939210542f08659234a13d44eb870707a614dc8c2880a83b30abc867830d24ca163416781d913cd1f5e4e389ff104e27821e6ca010bc20f323e9c9ff13963b9c4f247c98a6a1ef679a8ec6876f0edc59e871715750ede1b087bd17961c5c8d283b68f7b2bbc56682b302de00fc1b8860514c91ed64fd89e913f21ece44989de8f5f3d3c30d89408d3705bc34d47aba5ee46945554795933e41144f3411982321e4e4b7894b22fe25923c6c985129a259c4b88ee50c6e18d4496904512f106664f789cb033226a21f6c04722bd0f364f689e322fe27221bec6ad0ab5093e4c2894d10f2256a090c37d0242025c1e685f9049e0fb208cd3f302321eea3c5c8f106be240a1e6c09702420df41e685f907d91e1682280748f070dfc4db47578c92193c4f04281849e0a023a3c37511e51c1e4eb847f13911bae2f085e712a91a9e1b092c4812701cc04942538a6a094a34dc3550f29124629584908ccf0344905466386a230821dac08f0769186e79a8edf1ee50c5632683148bbf46f463a45d587e2212a248c5d50921102602589d087b70fc41ed40f781ee10242844563834641f229dc01d12060d54479452792ee0d5449b45259ea226fa270c0a5038912fe25f89d485d323dc5ae41f598160ba466c41cba22e072c0fa44d186e22b4225fc9ad00062762254c18717c90c1e60483071ae1129e17080f881b7118c06d44859972338a234c0a508c5113622682f705ea2ebc674818719e5113622682f917c636140c38d4888c70c2c18889a4889b33e45d9818719dd10e6326865113fd10863c686670e8e3252202c40518610fb621083ed0312064c63844219b16328c0c28d4c86b30d644db43fb8c2e12121acc16f13d50cf630680a513be27e44d189b5089a27a2165c4a906990a3e324878b0cc5084e25f821280833b7402040a5863e02920dcc51509ed06a629785d9259903c629b8e4c81b7118c21040a5814a0a3c82e40a581b60a3c1658bf10d36014c097804d01e202940ce81a3034a4d3c9dd86230352092c19e81b906d6149c60941b99faa1a9c2a684a683530b2c34d80a5034a067486a40a581e2029412580db051e0b2c5f8869b00a606e42c3929726fe0de479340a58d360b2c06d828f17e2014c07886ff17520d640b281ab035249042ad8bab01490d66078828f0d36014c37f80ef059608c45d480db0cea0d2c3d486230c5214fc21d835908d213d2165c28f01b61a6c16581a50d4a0cfc1b684d08597036c147869b025e014c1b6833f0f1a4bd40e640a5814a06e63c981db04963922078c0f1051e06e4165869b00a606742c042cb8eae0db406d81b9051e2fc407882cb034a3994673929685971d5c12880db03720a3c07881c3038210e427085150a9a399414780db09aa313c6f78cdf1a5e38f475180370596051c022878701c61bac37487071ef2434c1fd8e0711ca3ab2270c61b01b506e606d80f1037206743b441b9837203c42a3875706da08c406d828f17e21a6c0978053034606949dd8c1306d6149c7ea86a6837303c40dc81df8a563b5a0dcc0f1038214ec3ab82510a8e150c06d836d051e070c0dc81a3034a4d3c00481df1cce356c70a8cc11cbe396c6248de3006a33dc1fc8837010a11646268fc283bf3684314861d189e135429584cf196a13842bf856303be149401a8147073200246218e371c72035c2204525873232c20efcc511c02388c6688deb04d6077a0dcc0f10a861d5c1b680db051e177c0dc934f2776022429245dfa7b60db4118825517e207e42e185df0a8e0d3c26a836f034e1e0c7338d5b1a36396c62488370f091e0e94b8f670c8e3cc43e686b715164fcc85b860c8eaf03c434d81a5033a435406d80f10d360a3c0d286a5067e134672484d11cd910e62508f67024e144430b80230aa610e4264469b8ed2036a29dc1270a56008c90b45258c461a6a0edcbbf1b4503c63ab80f126fe0a3c04d40f181b60a3c3ab93db06da14ec11884d50772161c0ed825104aa1e0c10387a90a7e444c21d80f1029602242008009074a30d46e385251b7e03547d047a98a22156a3c9cda3032633023c2c10108b243ac36886e700de1e1c72f8cc1097239923c1cfdb1b451d5e14783a08e9f490437f46678cce06346a146ff839a1bfc5ef819719291d1e0c48c7e832306445eb43b7957614dc552427184aa47d435e83b7005d09a61348e231bee09c4621444f9c5e310c715844f1aa10f3607783cc88cf128423344d186f24a5a1e6c3cd255510d625084d0876b10d41da4741997e2e5468c461b8c36415a133c26714a11cd607888a08d970f746ac46c79c8a35640c78bf28d8b10a424340a5a52e1944052438386f20e0c1bb80051441118e23181932585112e2258bcc8d7b091412a85c2851f036c29d828e8d730fe49ea46a7981a2f0c23a469b89ee0144429461b8c2e186c27c469981ae19ae22c90ea87872fdc1e18d5e8ccb391465d818d1ab11886428922687bb33c4113c2f91a9500060228000814b089c94b80a507b90a3e06d828f20021ab22b4ce4b1a420be46ff45278a4e089a29dc0530ed114e66d8818717fd14a6288855489d313ac274452787ba14dc94b43dd86160f72292c035006e32020c8c191174a) (ReplayFast.packedGroup 6 0x25c0478f2082431e840be40db8be6301a036c0db06fa156c00c806d228a4094339869f0d420e342c5858504f60a142039115203615ac2e183b5191101b626084af0986451400e85f302fa19cc34f838d0c5610140369207050211dc777885f0afe0db4090833c80db025c036836c880b465c23a885f015a0db4202406d8ce61a7c1c6862b00da217c42e83b3232d036e1be855b0032130425784c30f56451434f8bb110560c7c06d47aba28a1e86339869f186506f6432886106220de41d89181210e0ea410481bd16d11e6e3d891a5154d1e169848ad08e9318343a48abc8e631a6c4f5470d800a26ea1e6c3cd13f11bfe3da8ced0799076e37f8365063e118c0ed4405812e481c20247078e2e24ea280c5010606329c4ae86a994d624d2280c6a90a46174463288d5205e4d7c28046f594d624fa181c30312d91aa64a487bd12d919b647c853511f5148e29189448b5325244b68d3912c5162685b90ab15e50eae573930915390c164e087b1137909de2508f310b52179c4e787a10cb226b47b3882b0252429c4cd421f907a3bfc843419b936200144f54199935e1a6c4ed40cb93ca28044f784990331024e50087d313dd006606580930c1a0df4339801912d6251c4be862f1e161f047dc819b0cae4d147b389130c9a04a41bb883d214a0ab48508926833718bc78587bb0ee610544b08fa70e4a25540b28a6b12720e2448588590366185c1d540198c1a0294322801900d6128432b9345108e3d9c4158a4b0b120ab4326831102522b2c18083531f4a3c6a00cc0a50c8a19cc306806b0942195c9a28fd9108e3d9c4158d3d022e0ab416d812906c242dc3e087bb0f8a3ee43b98edb0dea2fa410f816f065e066c1b7809d00321aa210fca1b06ee20f20dac2771679024e065821f06fa024c4a5896f130206d44b284a10cae4d147b3891702520ddc8d2914512b20e24908893d0f360acc31341b58cda260424c864b22c624f40da892b06da0c7c9a0926d0716245a0dac2b3208a25dc2ae863121e9024e1be80cb043e0294322806b0942195c9a28fd9108e3d9c41582db05720b5c16e830501262a6c6838a2681274d1430580a508fe45140da8f0901260aac3c292e08c172aa46838a30860b2bc458a8a4d159e22349739210843f032c10f837d0c16128432b93451ece04a4229862f27021f043b08fb90cae45142f6836f0c9a0c448c090730609114e4008803122a0ddc229893b10561cc4494460b8c1619542f6914909fa243c30789348c1715c48b1860b128629ac497460b8c5e4e043e1875510e6182c3fa89330cd3195422991491219182e31784991f4e182c330c7d91261182e31793810f8217cc32a914526960dbc14e860b14d6246a305c62f27021f043b085770c1e1d7c82289368aef1f6448445718b922004401896322c624ec1aa915708a61eec48a87731db646441c5816b02ca4a244ab4523929a3fd44a1450192663fd449f41679306059c181c53512c5087e2e480cb014a191410f837d0ce601ac2508657268a3f644238f6710560b6c16e83030c5e4e043e187550ec6148c280888711062a542298a248a0311fc20885008a472a8444c889508a628aa181c8c3118e29042298abc843f032c052864506fa087c31793810f823ee403584a10cae211c7b382ad0252202441e421f86fa032c05285c9043e413c3dd87731db60c0c250865710564c2454c430385262b740b58ad4843f0df40658673014a19142e4841500d6128432b8fd9108e3d9c41582db043e1f0c3dd87550ec63b6c16e830308fe14063ba842f0532027465b4303a6122a9a16ec5f323c6217c0d78476851b128455587ab107e15c210fd3f320760d6c8228ac283b310542e4866927021c3483487c28197032c4fc80cb11fe032c4f480cb0c1a18bc1be89c50ba20d8433d87c10f763ee43b0877303b2277c32b8f6720fa3f6432289a3228a0dbc14e41d9882a18bc773864b0e4a325c0b289b51eda26441bb908709ba4b0485289a28197032c481837d120218bc9c087c10ec245141b7875f053a23f482288f082cf252430d89828197059c4f6816713fa27241be80cb13c6128432b8f6720fa133c32286a7134e0c5c8d291450e0e4f74721904b0519032e4fe84990c9607649578c9702ca26e47b68995019616342c792e113e6445c2bb41d98eee1d843258499007e1d7c4dc89f3261a265468780ca82cf059c1be867313d618bc1b093810f821c843b0875f2302076410f89e70b1a267c4ed86410aee46bc16e8fd8843f18bc9c087c10ec229ac3af91811362279c2c6857725c21954845911682cf1f7431793810f861f043dd87c70eaa3ee43b087730d76156c35681670cae3d9c094907d1fb21914320821f133249944e1421f8ffa18bc957860b0c26118c330858d06064b820b3c62f27021f1c35d87bb0ee61f043b08fb902ce26fc1b0850102ca05bc4d58f6d043e262a280c64b09322064291914506de0c448439181074e140428184dd0b2a0a8c14f858282cf18bc9c087c70d761f043b087c30eaa059c3fec7fd10130dbc8a247fd86c218bc1889181074e0ea42fc87fc82cf105431793810f761dcc3e087611f721f0c3aa92af0e4a184c24e914506de421c41e816710b51ff60c393188fbb17242ad86ad138e0d8482787c30f761f1c3b187731db61aec3ee89e10942))) (q (q (ReplayFast.packedGroup 6 0x12642a584ff0bb2093c0de898f097a111420780bf1352407c75b40bf8c9613fc87d80bf043a268a140c6ab0a5a144427f827b006227844f286af135e198c893899c80630294456803084f714b4119852d0d5e05f2060c9e5137626a44ff80c11395093e338851109160b1c388824e84ef0a4c00a424f9ed214ac24584190e1211dc8588efb0b7216f46c192a68483186431284cc8467449c05242238466315210ac1b103660e2c06441f393be14d44f441db86e224fa047d22d011e06f691683090a6a27320dac6450925066620f939d005d06460028928803314b400c416780e608549cb41218e9e108208cc917121a24248be8723121d043e4b08a6b127101b64808a6b11f101ae250933a803301ac00c8545206101ae035806d12de043c052801500da01ac1938c16821f01ac03689ec81970014563408f8612273a046cecd051622ca036c52b00da01ac4b58971052225b2036c08f00da01ac3b880cb014a0232065c0cb15c62c1430685d10bce0d84324862f0645032e26a85e1064e0d843a493f30c9218bc3e087c70f4e1d8435d81bc811b10e4046408f80da01ac00c847d15ce2cf45a085d10c5e3c2c3e187710eaa1d8c5859235107e345497b406d8a5601ac036808f12d617844ae864f0f4e24d41bc8119207a0d7c31a8923012721a44b4408f80da01ac4b8408d93d627a41b0862f03e501b60368015050901b600a89ef00d7024c03589850a5600644be85e1011a13542a2847d12961cb420a877112b214dc4c093770fa21d5491a806d085d02364b287931d62122c4ac406d9b9e3aac06c83f516cd01ae295806b0126006409d806d1e9e1dc44aa829112ad01b6250847d129a25fc20a877112b6178c4c186590c5e13d4127824107a61f0c3aa87592632443422f406b8126006423e852b011a023c065806b024201b40b38535072e148c317858d0b1e21044af890d0462175c7968f25070a431c12385de819704ec065408f808e023c47a408d88fa25344b3897f120a043c46d8167011a18bc0b2884112324c8437a410f92ce12644a684150f1a14841de931f0ef1032e46d810e812714ac049801908fa032c0c88015181e0de40cc887f0a6e105c2f38f610fa21f3c3e687591f723d2c22e87cb118a0f4c3098acf09ee04a441e41998ee200520c8c0cb012600642a2817d140205ac1bc83911acd05ae0b789b88197032c0b580930322066425089f9061a27f20ccc9e31d62275a0c8c0930ee20f320b5c0cb1402024e2958093002a12840c8816b06c21a6c3cd90b70f763acc7c583b68323024c00a801908fa05ac19585890f861eec3aa87631db61e141d585d124720ef461d877126120a320b5c0930197029419380148127024c065889303221dc40cc40cb8656272c4dd85d1007e4c2430286808127024c065843902d63fd413d8361060a088c3e087bb06f23ee43b98eb31db609da049c0cb0032151423e8093036a1f0c3aa89cb26320c9c32c809d08ce076a049d22d0125032e06582810f661f5c148c62f27110a161b086fe819700642a280cb050312848d240cb88fa032c1b081b50f861d544f289cb24720ef487c813906ca33aa065c3611396174433f87c30eaa4c64065818713ca26a45af849919f509ee29289cc84834e044bf40198a56006211bd0390149073e9bc80a4836b0d8485b916d0c19064600e87430d3626b20b5c7b113a9052e0da860c817f183440589d280772ccc4348a7e8037191415b82ca80330df401d8019077a12bc260801b0cae211c8a28f67055a0dbc09480bf129625bc4c0897d082a1cb441e872b0eaa10ac8d284aa817f195c0a580bf229224020a5c13b0c5e19e431387c0817f114c306401b8032130425784c306fa00ec1de814b02d606444a5896f12ca24f44be872d003625f44c0831112ca192c20a83bd0be6073c39281650caa3ba48a489170bca341414f834f22ea1dfc16e8b9f12ee06c41e480bf05e1073e22882b306e21de43bb87550e2a3ee421882ff0cce07b41208917071649720c8c1910fe21fd4499866912c106467f181910932073c11b87d9125d08de31784991f4e19843178f0b0f861f0424c85f3046e1f6449c42378c9618bc32a91451dd245241b782ad0aee1e942d6830e839f15c4306416b920623e40b581918d5225b20b5c499120223cc317859e8297006426084af06fa00ec8b1816b204a17b40a5416b82d645ac32a91450c86422c1b788ef046e23fa0b5c5f30297195477485850b16422c83a401b92b2006c789816a827717242e88946824314044a5896f12ca260449e853509320dd46418ed92159023e30d808e80d71944036806b0f9a3dca087cf4f0f5e2552047c7c912c102364b38985129a25c463e898280db25ac306897d1fea2582035c6b71e9616a48328522808f19b4482403b86fa19cc00c84c3095e130402380a50ab601ac26a8657268a4cec42391451ece0ecc8b582dd021e1a840d581af10ba00ec1da808d17f100ee15c882b0522064404b8b8b07f2073c16a85d7172e052c01d877b0a0e112c1f6876e808f006426084af09860df403686570ab63d9c8a281210d42211c087933b22d60ecc32b84d50ce604c480180710276023c1c691a5008e0ed45fe40478522064404b803b07f20db40e78bfd00ae2e5c2bf8fe508962e2c02381fd00a9023e15e8337005e) (ReplayFast.packedGroup 6 0x34689804d09fe00642a38e3707f238fc5b691ed188620dc22c80851f861b443b6810d19620524283410d801a344c02684ff0032151c71b83f916da47b46218d511c7e11640588425242e008c04c8153098a41f402981a50986388c2278c37238d02660068d13009a13fc00c85471c6e0fe471f8b6d022647b4621883708b204346a880851f861b443b680990a0e053c70a419599620b1c01a81491c2a063470e8251189e1b0a086c10d011606740bd4113801a344c02684ff0032054c08981a320fa1efc3084113801a344c02684ff00322fb462181130c22064e086819d208d044e0068d13009a13fc00c8e3f0a8e38dc22c83f90016130c6a88e2b085202c2006c12903be365471e800d1c6e14fc71f8e3909ba044c00c804b003e0a14889882517da00a40ca81b71c39044e0ef8e3d001a38dc29f8e391c7e137400c82850fed00360898e3907f2064c62181df1c7a00640288e2f09be003442d4113822612e471e41938096044c0ef8e3d09720062089c1df1b2a038465880fd02261a248e84113996203f40ef8d9501c20af471c8113030a4742089ce3d022614ac903411383be354407e8d9501c247440ef8e3d1c7e044c2718e2f080613546ca812916da064c70e8283036e0d0419d8e2307360b74888836521ca385216ec4431e8e36ea141c02902f9044e0ef8e3d1c7e3654070813f02522db43c386e90dda1b8c3a686d30e721bdc0df81931c3a0b74717828318861164924853d06f6388c089904b06760294014864509d10a0e388920701ca177412281ad086e32f414185f126ad0b761ec82dd24010af60ef847d09fe156a0efc1df1c6e0af46a881011c7a150c71f8e3909ba173a16ecc43084a481a15ece3d057a38ac0ef8e370a86130c71f8e39196213741fc8caa857b0bbc658813d03be38dc16e8b6d05f60bfc90d8bed0eb638f42a18e3f057a38e217fc1df1c6e0bec16e83f3188620dc3ae42fb88a23c7462184591c7d0bbe71f81df1c6e0b741f982d5188620dc22c875c85bb10942148ed717d90b56083819f21850b2e89c9206851706cc0d88c53050e0a2c21e41df8a8e38f204cc0ed1de2026471e40bf820e022c81c818081330b1c0ef85471c6e150c71c83f91c7e029417082e305ae35449ea8d13034606941a38e230052026435280be858f057c0768cb1058e354407f8e3d1c7e151c2a181c51c6e38e4052814907f20b0c08f93d50db2344c7d981a3188620dc33542c79c7a2db490d8c4301da38fc9208e3708b220dc76b842519623bc42a1819d1c72344c0a482bd89ba121a158c3ad00610a6e28882918032155a05dc20f01750a3639b831b07510a160268fde85030dcc36f8bdc846f0d5411286090c06181c3f18332806300c400a41738cc613fc158835123261c843198317112216920b8c943137e08dc56f828115b62b740b98ae11102029401483672542288c0668ad902e2143a140c23715be0a044648a628503250c16180a5137d05ce0b989be846f08dc4df427b8c5e19249ad4253903e142a127c30b06be18dc8ed83a70b3a422439e42378cee05cc00a8942846700642aa421d83424b020dec355053505ce0b98389046e250a0b9c029128505c62a48541003105568cc8909122617241b88909056645f4484919906aa19ec3e0891102aa135408c41559f7224340aa89190cae3d9c094883d122905564848717233102fe84783828177445c45240478a5a18f421385110d5602ec05f852d008e1abc06084ff11fe05543a38f330f9e1d844808eb7224e23c20aad2e9127d011e288852d0d5602fc05d8047278a05f46ba40c18ca2194c4b340bb817e1aac29684ff0182087405f852d09fe449c35780bb124e18343318938817714b4346834f09fe144428c854b0a9e02fc10e912702aa1abc32881bd081219dc28d85e1046624a4181880112c624ec1c0869309320dd40b8817323321f3c3e68fb90ece1cbc27384e5065a04a411481b1018602ec4ab807d1f8e0f5c0fb85aa846714b435791270a2202fc32886ab09fe08cc4908663126508ce9b887cf0ec23adc002891a843b02fc0f9c6ab0a5a260c357937c837b14b489384ff0a2214b42a586ab017e059406081551306001405f86ab0a5a1abc49f41558ca20554494860d0bc2134c357893a82ab055449389610b4e3ada0aac379212a142c3e787611d6e24844928253081e10547ca891c818325ac4b8896d0bc2449c0aa8922817f14b411980bf0d5627bc28880c103e602fc4f5852d09fe1784893899f02ab18cc18b8379051d030605f89eb0a221d5c0aa80bf0d56153c29681bd13d213fc9cd93770f9e1d8406041bd897a235c4c78bd12222449c35790e5072225420aac0bf0d56144427f824f011e273c4f789db13d627a440582fb0eae1f3c4f38761079e030675b8794817f1aac2a7854b0a5a1444140827b006203040aa89ff224e02fa0aac5110a5a152c2a786ab050209ec01880c10bb2093c0de898f097a111420790fb0c1a02fc0aa88ad1369030627f80c10a6a263c4d084bd050a22b4173821d26862714177939b13850a16357821d13320bbc33189aa843b14d48bf85e1159235d2060c9ff0c96087404780c1224e26a418b831f2565030631e86710e2242c4347834f224e1abc4fb80c0843b35d435789f6817f1444296854f0d560a0413d80310c96)) (q (ReplayFast.packedGroup 6 0x1534142401f80c6018412281c5063a06540318021003e449c093401f80c6019403080670616091441a8825105214d400f80cd004205ec4c7831d8a5a0652122c195048a033405280292356151488f430b832a0c2c8bc4195863a20cc0ca806300ca01840338b4d106a178441491211042122c40e917f052e209218ec245019a018c030806500ce02948d8903911810656416824500a20134948854d0a8e154427b8195115d04860908ba8848b09147e88333048a0334031806100ca019c052864511820c7419d832d092a131c19b432d819a02943228051009a237419e85450a7e1a2c196433d819a237405286450d1e0cde14b801486670914031806125e50916066806300c2014402682450a9a151c2a884f705620712122c24506660334031806100ca019c5a68337102e20cc414869b10690cde025804d036109168208671066603340318021024e029419b85db067a02e41228ef30e690cf619b80cd003e444c343858686670dbc1994337819a025c11e843b20f50cce025804d036211f4960881306663b542a28f70866703341ae882d00c601840328067106644b42e486370f861d8c99f880f0302490c41a432d89ee0052193d3d91df90c8e1c480bc863b018c0308021003e012c026806500ce05ec35f88c0863717842ff430f8a960a120b9c63d02e50c2e030806711ba176424a4281808e155a0c0c38703010656028804d194906068eb88d11edd03360ca8807019a0c2c0c086ab171906060308195100e019c0c08ebf1e2e011c46e84950aa506060ca852d100d03360c0828100c2018c0e280cd07160e145c640cd850206544038155061e1524355850f100a1ffc40680cd0ff50c3e0ca91eb100d0a06187818106de0654403867100c201943ff880506220a041558b4d101a2e343b283e30ff641ec297850e850306041408b8d070a1f82187c30b169a2e32185c19506d2201a0c0c30b00c60184010801f063607140c091b086171f8418d8b4d101a0654403804f0ff20c2c18e87ef0a6e1ffc18785491f010c2e3fc831b00c22d34406815506f6014402580650ffe0aac14f8e231c42154429b830a86374a443f0430f900a1784030806700c601940ca8807223e1f94319831718c6163c9a487fa86130de472541958fc22d343ff8677061205543568194861711d43f7430986121fac3fc87ff0b922d34406804f063a3d3c3f743098ffe2d344068f8b0f9a1adc89687e90e5e1f443b185c900c2007c1aa883b1f061fec11085d700ae07a4765858d01564cbc3f942978a220a12140c04f009617d414b82810fc10656030806504c60a7c0ca428180c60184025804d00ca019c46081b084ef44fc82b84cb09ea19048b542758dc20d841a98ace843f0c4418582ee82230e9c7af8eb8821f0ddc0aa40ad815a458c08893450c1a0a4c087897c822304440568771052625f2088c11122c602b413b8938822302b408881d3837a1832088c0ad122628fc034c37105660d54984816f00d102b608881d306121dc42f980ad043d0446088830903a64d2c9a2864705260acc1b8811912da258c3f68974815b0a7c056421f85260552088cd7d04ea0a7c088411985660d542e4862f14d6424481187270f5a46042c9821e82230444149811884eb074c1b881d306120d5413a87c70d760e9c3dd8edb0f861d8c18883550b9249ec2fe858d0616015c17742758b92455a056c3550b9219bc2f2822506e609d433d86030c0e0a045ee80ad0e661d8c2d8933f081e3cfa13ac2250bca19bc3e187bb0e2a1d8c76d8275267e4cc4056847d259d01261aa8789074e181c024873c86131dc41848293061b35f40aa43098ee20a4c4c0830903a64d047b48673169a19544958d05069e175c82281e9161e0f24050822310ad0c263b8829313021dc4149830d1afa0c22186c5c712ed0c26184864d062205549d88976861318c44bb43058c9a0c4431893ae85f7191442e862a845f177411785c28223175c90a86570ce614442508f670c823da427d933b034a04441f0823304460bea0e9d163060a17240e98655229209dc3b881191276179461c42778ee209da182d1630ee20a4c49e41d3a2c6029449e91630caa45240e9914506de029448d8303a25a0a743e041d385de340450e40f984c6074c41180f885ff0bfc19f893c85ff0cfc1af8355123508de2e4823685f7123c20042ef934a0294494406994ca181403441838852060a16ec4eb00710b1e23192b2857b0dc44da428388b2312a098c153034a41f409882bb1df9077e30b8ca0836f0e7c006419585560032089c2db0c550436052815481330de422b401181a632a45d3400d9c7a026471c8511001a344c04c8e390a8614fc71b84b91962004462191e90772365407093d31aa100466ca8e3f001a344c0ab801124123542008c145030a004204cc00d1a26013427f80190a8e38fc04c84d509b638bc8e1800d1a26483c6a88e3707f238fc5b68cb1029203fc0868bed23da0024621883708b243ac36886dd032a0472086c035001a344c9078d511c7e38dc0a9875b031604340e181a30012310c22c90eb221e1b4471586c303ee0ffa086c00d2196344a04cc00d1a26013427f801902a602640ce87be813302640068d13009a13fc00c8547021a2fb471b8e3f001a344c0a981131886039c0d181c482271164333410d9aa2) (ReplayFast.packedGroup 6 0xdc408c40a18ce619542f6914506de0a7c112866f0822178c2e5877517421e643cb87330ea60c84389855d266209cc293834f22ea07b42eb904503d2162c1de83b3014210b4111825e84df24f449d80790c5e21e40aa4229a31a4bda0dfc7910c7a14b41a7817304de0c9420885cb0d223e2c3e882fb12f61d8c177893b24221dd434a82a1054608a41ba8f8b0f9e3ee43288b27214e33240f7813f0dfa06fa137c26f00060c92137c17304de0c960f9842684df0d3c3488f8b0fa21f3c3b1883f04de174c17d897b0ae6246a137c97b126d05ce4ab826f02e625644ad82fb064a247a137c17322e625620b9c5cb12ae09bc4ad81730bca0c56129815482e7255c18a858f02e6254a18ac04712ae18bc2e5918d0bf505ce4ab85cb04de256c2c68057123e05cc8a2426f8c5e178432483971f160bfc9d4858f0fa2247c498895306ca08c41e5404788fe0c54137808712b6451432a85ed06de0e2c1c4804712610c569b1826f08fe41944ab426f88fe255c23f895904de247c18a83258c923e2c3e787210ec245a42c6858f12a618ec8a681d71f92462c498431d858a25ea18ac47f22e6256a137c47f20822562060c101113901364b080c118da0132060cc6d22e6259a026c96312ca259c31783150f823ee43b080c1126601348c082b306e2193413740c192ca0c543e087610ebe257c43489211a0203040aa43158b9244b48ee8921069e0d5449985eb10d23ff44af928102a903064b193c512ca094c4b380c112420d7c181c37904f5094e32a9149010d0306636886912be171c81c836f06ca0adc34889630182094a17fcf8b22861f32168c547003107ae93981ea82cf118c94c4139894a0afc315413384624aa4939816703d50446052896a80f310948188133022201e449d8029136d0446212903102661aac5678111156904ce16282d0822340c43558079127a135401489b880f340c4355842504c618bc16282d1026601e405680871e160d843e187c10eaa3ee43b089b10c9618bc7738873136a45141889181210e0dbc2c985950a06137408882a30b0501e68188425058a0b44099862f00f224c47d3893480f304cc317802900f226c2099c933005226ba03ccfa7135900ae099905f027204dc42284cd099600ac03c905885a34d1425085110cae2bac13b41a98336055401489888337066c50f81a90e7628820d4c65905fe287450d86490336287c33881a90fa21f3c36687630e421d8429684a1200218f408b90930c5628641568fed0a1e28441a782db0b964bdc5018eb7062e196c16841a985fe287432492db142d066e50e81a90d22286c1cb858d0b1e28640cd838304f506a60d482ff8ee2284a0d4c4511436287451084a10a224cec8a2836f20620b141f283df0cae3d9c339838d060606ac0d281af14061554322801f235e415c0aa841d05b621f4160419b8cee015c17f40f185f614c4078831f014a4a5c1c889f702fa47246aa40f18a624104052919d03520e4418f84632392066c07884be861f000c4cb430b9252134c49d41ff80a63d9a0d4c671035210640ff425f813a097a182c5c70b1e0c1217dd12709b22322178c365014906f681c936082e70dbc18140958b7a16dc0758094810f23fc0b98903037a1eec75980871f1624120b9c52d120205cc34642cf86de4d1a0b9c087120a192482088f106d223cc3a38172858b15142a48541046506f60de82c511ea1744167915711e50b3e16288f510d2197c47e42c5a07623f476581bd8cee23c43c5906e810f01b48b989030f1606f429d406da2e6240c0368087037b0adc1b288691ffa23f40aa88ff25022402043c90111e206f41578086837b45cc85b8902810f23c418b9173120618dc3e087210ec20b3c0eb88ff230216342c78c9d11f901b647981bd02aa01b4043890122e6240c478863711e601b41b8864d14d64b7484888f909fe1c9c25084f902524292036d1731206195c0364087920219cc32280870c56125c8b987d91205021e47d85f522e6240c33987db0fbe0ab415d82b9186e014447a85d1120242dc3178a6b0fb21f049c29023093612747dc8761010e08a4358883d062a3ea2028c051227106f64799173120606f4480401f803e0bea14dc01f053508ce00f82328523007c1484223803e088a0ccc01f0331006600f801881b7007c06d40f7803e03da00dc01f00350aae00f840a84e3007c13842a7803e188214bc01f19590a1600f82a68503007c34e4245803e0bc20cac01f0775060600f8c00824b007c46f4103803e0b1207cc01f1085033600f8102817b007c248407d803e0492033c01f10b9019600f850880c7007c8f34061803e107a028c01f10a100be00f802e809f007c03e404d8622258a025c16f0b92413c3dd87731db60cba010d14507160e241b785ed0caa1aac05680a505860084025804714262a9c2f29281053e165c705404b8c162c52023c60f023228ba010c36106a62aa200fc0cd008e0294010804b00a2007c23a8297017a0d9c3c840478042007c0318061038a011c2968554808f011c010c04b00a2007c23a8297019a018c030806500ce00845a68015104220cc41a9121105100860258051003e11d444f88a7019a20b414b806300c2013c0268065017a005435f832303020c942a491b1055603e4424401f803e06541878021050214fc1424021803e)))) (q (q (q (ReplayFast.packedGroup 6 0x1cc678815f032e0f0c3c08d45119a03443c386e9217245dc6bb4073834a01ca057c18b016901960c58117013a010c36886e70f0e135403280b5060d019608b809d0172436c0578ef08087045c04e80b9001e23340c5929901aa236467880ef00ca1b4437380430f0e0c1c26a80af8a9e0ac2032c117013a003c05c80ef11ce02940c5929901aa236467882f91a96233404080d1015e4834131862d039601941078d4e81df062c04e8117253202e400780d511b233c4466808101a207140b0830700861b44057813504c6154481883928087062c17c8d4b01a2010c04e8117006a1b9c1e0857501dd035604e81172532051c05c8197078623340688043031600d407980f5256e0d240e180d5023a352c365826b21961c7426a86d1020e1b0c18383ef09da2e6a08ec117013a062c0cb83c301aa0d240a388cd01a2010c01a8135023a1b4209ac09d119a4834090c62d1ae90476361847907de03be0778d76801f045c04e88cd023a027408b8c2f032e0f0c05c818b02be04d40e280a505860b7c6a2800f18ba353a007c15f01a20a641368201001e0a946bc8551024104d604e80b902be034407980f521ca4adc16182df04da3514100800f054a04868bb88ea823b027408b8c2f119a02e494c811d01e6074208ec117013a02e40c5929905ee33c40a982f51a96051c0688043006a071405283991a9e340c10783eb0396098c991871d00521b4426a85150eda1b0c18383130a19046e05c80e7244a07147788153253233c417c82f71a960fdc6174107822e027405c9225253e052401a815300e6218c949929906924adc103844081ab02e41038201253244dc6a24065822e027405c854d060e062c0328d4b0102034404e813d022e035437486e30da602bc13191171a8a080485c84491aee0fc4077c57f173503560c58787016b13746ba40658102034408b809d032e0f0c05c818b01fa04f401a804503f609ac17c929902be1c7436886d50d9e1c14361870f1f5a1e046a2922b038e077406a90d3054a1ac41df86390906104c2b3405fa1ca071202ecbeb17fe0e645f9400b80ba002c675805f00ba39d40058d1f01ee332c07e885b00ba39d407b83f907fa0fc47398e7f1ce204841558e490016347c17c857f1bf9017e083805d001633aa02ec00b1a3e03dc66580fd05f636b40f791d100ba0194738405d85f603dc73e81211ce6073402f805d1b5a07bc0058d1f199603f409e845509c60f640958c4b0dd2481c3a6921e80cb03dc17d81cd00be100c05a824901de019411f8de6816b017c00681fb041237f42bf8e7e80bf0bec6d681ef0016347c07b8ccb027a00d4022811b189604d409081cd084239cc08e8e7d0d861164368805f1f3e02d4212829f2722387209ac2fb1b5a07bc0058d1f01ee332c09e8035008a04d490e411b823604d608e82051ce5047617d8dad03de002c68f80f7199603f41f98e6f23a20bec07b84b51751046e17d8dad03de002c68f80f7199604f401a8045243a1acc210811b0dc602940d6878720721354014411b81ee2df438881cc820f002c68f80f71b5e332a07bc0e101ee09cc73940f799a639d41fc800b1a3e046c73d800b1a3e038425c8e750286130c73782d50a5639f46758c4b1dae04d45fd40dd81c2002c68f84d501ee39bc6698e750286047430a8645202e041c5fd85471ce6037416a86c5050639f209ac0d108b21b12083c1070c2a43140d080be823b03dc7378cd31cea0fd40058d1f0237358c9ea8e7c81ef130c73d40e199a60a42005c0e100160a42070c11d0236002c6d6815704ee417c8e18c99026a332c6b180fb028a00448e88c4b01c2037c0d78e731c3a39b407b82d284ef04740058c9919a907be06c81ef17f5047600587a900160472102c53f1cf5046e005811b023b081473d411b8016114473e8e730ab6115413c400b9cfa09cc739811d001611642b18c4a8017047483e8b7d023a002c6b1810505f639d41398e7307f2046c26a81a31896035c87586d10e8a1db473d84c52376130c73785072426053c7388e4905ae13c208ec2fb1cea09cc7398e7d1996052408e82771896035c22c8315033a02946b182c301fe43ac36886dd023d09de08e8ccb16fa47b413b4315823a332c0a981c501da09de2fb8276823b0bec08d84d51cea09cc73983f91996064c6b180ff1f79046e865920f05f639f40d181a5238639ec2a38d63199603fc73a8149189639cc06b845921d61b4436e811b014a047208dc2c320ee00a408d42fb8a8639ea13cc8a31ce109de0c98d6280e7438c0398ef0847f080c72442058a7e00620f7cb7d01c2037c0698e731c3a312c90385dd086608fc8f2827918a503560e381fb01aa1c6438581ee81ab081406a826b20660a92139c5471cf509be27790a084bf128413b42298ac2157c54341bf8c460b6c7fc4173a55a4d52049c285045a17742c882590152079402740578712021a023c04702e606fc05080570452178c2e58f5112da18bc324839705fe4ea42c78923012624d202bc98512de172c2f189810c9214dc18d92db0fa21d8c3e78fb908221d6422e83d3107e25dc2fd858d053e055402b850506f24b1c49542298142260c31781730b9608a44c1858d0b1e25e432085d700ae24b4896835f0ae61f02050c04702e606fc05082238caa17b427e8086814309bc05083148233) (ReplayFast.packedGroup 6 0xc69038c53083202942ee8089045e122c7bd8f1900860ecc0cc81230071009601b800f240e019401885bf004900c690385dd014a00c432280890596014420d80391e0619640214039814a0aec1228efd03ca415201bc00f240e16e42dd802323da00960e080a50bba024c77d81b90085008e01180a5001e005c86a8db1004a08f2011c0a5001e005c86a81bb047a008c012c025036500c681a827d03a9009607292072386054425080250126314c90a8382804b01ec289807c804735940c48e6a802f003c04480e5004a02940d381af224e4b04011838f001e481c00b8025034e02942ee827f050e00c412c823d05c6082c0c482c88063003c00b8025034e481c0d7803701860a2c503827f051202941288039006233f4688818518d60e941708d188063029416180311b1e36e46e08d8107e6038c38f8141027a36741708c8e806302941618b9d027e00c46ec8e311782389a018c185014a0b0c01890d319360b841d28dde80631c043718030807337546fa8d091b0e380c702820101be011409f92210dd200c601884d5175900de0078025034e029417489f116ba092c1708b7316d500967758710802f003c04480e516b21c4405281a7035e449c00b8023815a085200bc00f16b21c440d38d3f035e33c409f8045014a4b04903838f11163b441448a070516353c5ce8d4b03aa35a41538d6d03f603ec91080310dd20982007c00f006e005c05280231a7e0b041708d59004a36a467883a51a9e03a417c8ba31a9500c601880ba804b00dc0118d3f001e005c05282c105c235641cd8d648047005c007803701ce158c0d38d6519e2056417b82fd1ab202bc6a54017801e4e3c0118037001e0b0400b82e11ab234fc1d28d4f01d209f406280251999008e01b800f0582005c1708d5920fa0f7200bc037001e41f4678801700463ffc6ac8227001e00dc00b80231ffe35640128d3f199a0e941264017806e2f1c69f80d9001e41f46788033002e3ffc0938d5900e205740628d71007207f41038d4b04fa353a01cc0391ada0f9c2ea8d6a807304fc02283f9016a015200bc00f01f600dc83e8d75007235e401b800f097a41f46788d3f027e011400b8d69178e00cc288854b1ada111c1f984290306270429989be802f003c01b84bd1ad205745e381f7002e35b42238429138e266428c8319009e4394959403999e235c42aa80eb07ce031c6b5845107b500de007807305824bf403992b3058201740078039006e01fc0468b53020e03ca046c07300ba003c83e80c101de3b3203fc0732566003c5a98039006e41f42da85b30582023403f855505ba11ca046c00f00e64acc01c803720fa03040a080950b8a0b0404685590d0a1ab2046c00f00e641f404a84510182040402e836f08fa11ac245808d120e138c0b889e513b604ac4ef851f0dd21d2c1d7842b0ea23acc28589e0812b114403980c102022d4c160805d001e1a44083890708d6023427190e1025502366de8187180900de01b808d00630a4c018408d8b6a00dc039800f0582029416d86450b662d4c046855509d211ca046c07300ba06bc01b807f88d63e24454403780e6003c16080a505ce034402e81af006e030201cc07325660b0402e800f012a023405281af05ce03040688037808a04040a0803901d602ec26a812b01de032403f82f901aa2e8c1268c1d006d02ee1918030806f080c01b86e50dd23eb47bc83eb092a109491580ba807301cc02e800f05822d4c08385550062196401c408d812a01cc5a982c100ba003c04680f7020f15542ac869f007103de02e80732566003c079d07d01820e4c077c28905f2035205dc3a517b1025602e807316a64acc07780950582003c05d803901e615642318391115a1ab2079c69f0ab103be05280ef224e02b2077c073058201745a980310a52479419c91008177155404ac46d116602548f2407380ba003c0738159277d0176007805d00e603cc83e810700a501ce02e8073001e02ec10890ec8177017407980bb2566030417b85388177003c07381590a9e0714052864505b6010c05d861f0c4a13e205dc4a10cb218aa02ec00f0582039c0ac84e101de01cc02e827d017503be00782c101ce01cc108815b1de20b9405282e321d101ce00780ef01ee056408b807305c6317412b405d8d8e01740c782431cd501ce08b86c701ee019403982f70ad1045e00780f701de0b8403281170e8237fa08bc7411a420be472540f781ee003c07782c101e6041e16d8645224e1ab402184a1108d03de00780ef05820b84959907d089903be077831f014a0b1a077c0ef001d03ce747800f115230440c780f701de0b84732856305ee34ba077c15901ce138206ac4a91b0d03466c0818717c103065da818719f901ce5da818f1a39003e00780b901ce01940608073034e30bc17b82fd2532057c0578be50316327a039c8e70172039c0078065018201cc1a485510b010306635818b176901ce05c81c502c20c1c1fc8ef125320c440604043814a4b04014400f98f62f1c08b809d0172062c00780e7008630bc0398cf105ee0bf494c8d4b02be02be873884c80e7045c04e800f0172019607381a3248d010e05c81a70235003e08b809d0172062c466800f008601cc6788065241a02bc183854d024102be0c58117013a02e4021800f00e633c4057818b022e027405c8043001e)) (q (ReplayFast.packedGroup 6 0x40043578359136e134c32381fe80c71a44078405fa2ca4032020d07d20ad00d6052807a806300c40529293253e4894031803500be00cc0208077014a0b62019c05f006a02940e2929f244a018c018929301ea039c006807700663994660808d1cb631245fa854319ee4dfc7338e5f1c9e11641fc826d02e6331c2148485041208047298e690ade378a019c077006601cc9bf8b8e8067039c047800d00e60db49bf834100660e646284033801a03d401983991d0d00ce006820701ce002407a8459073233440a380331d1e0fe42a18e8a806700cc0678f9f030612ec03a8e82811f0034047807380e6002a047d37f0732300a03bc46906d501d603a91150bae096a02fc035014a071407a80e7253e48940318031252618540298009001a017c03b8c25176e346c6948033040e34bc2a184c31a6234b4692845907f2053c0c1407788d2396c73285431cce1ae472f405f88c6356a01ac0a50a9200c401a84631cc100d605285490a9e024c0e280f501ce033c94f922500c600c49498095011e185402f81930069017e052929300624a7c9128063038a039c07a80930a9e152404a808f0c2a025c0c984d500be118c65d8e5717e6383c3c386e90da6311c22c826d0165017e68c8d11176a308c6938d2b00be081c1368076812f029485484691976395c6238bf31cba346422c920d01fa1374767806e806b2f3c6678d211d12392c7428c691c3e00d407e84dd07f2081c7f9408f814a025c0478363024e04242f784770b820d3423491c91c95023e052808e812f0d8c029812702164e1a04ac0a5012615241c886af0d59024e052929f244a018c01892932062024c2a486ab08d202549bf9144812b01cc7224093814a40c42a4854f038a03d494f922500c600c4044805308d239846ac8d191cae1ae472e4089814a059a03bc3f908b2331a039c045067d017e0a7814719ad00c6052805e804f08c4018834b057e18a430e92c1229e01149128089004e17740538181087e0964017921900e615ec1e34027808a03b4778823100620d2c30e8623038a058404485491daa151c0fc8629057e411c27c929f0cea1c44960879f229e02ac01384cf07a2175c79082591e1a47cc360807708ea023c2318f63001600346fd80971891022611880310696188c02280ed038a058433a861d25821e7c7b240318112011407681a1006208c43ce93cb17ce20bc049854900e6143c35640318112068402280930a9203b40e2816117ce3b5c11886a10061024e02280ed011206840e28161046219d476b80950bda024a04bc26b02aa0d741b08a0c812719d411880451dae02240d080ed038a058404a879d1e1a024a04ac43d22a2154a049c045011206841c9867524363bba044c04501da08c433a90d520723aec045921b0f3a0afc0a684d702f602940aa82691d7618a430e804521aa3b5c044854f235901de3db8b910c1901ce91281ea808b01dc03980450d5a06dc005407380e6025441782310126188c1a5834500ee011404b81a10d5a03846d183a30019025e0398095105e01dc0228bd5130e40b4356800d0742399c14a826501ce01d423b8e5b189239a422c85f913a5025612b902d0126025404b8219222a426c1fd4097812a01dc11880450d5a003400580930c460d2c0398987205a095c1cf808d0d5a0034005839f1cce0e8417981931a3639942a1807b1cbe025c83c92ba812b01dc11880450d5a01cc0498623069618541d0409384ae261c816809304ae02540398077008a261c81693b310560adc33a80b52542445a05ac3270d5a0a4413284b10aa502be1b0800a812f0d7c356800a812b40b412b898700e620bc049c2f3276502360058bf5032e3302039c21720aa01dc10b80450d5a01ca03bc655005901ce8988290805b261c046838904ae40b47b19117005a4a7c912859b25c100b64c386a3011a08c41628257205a01dc1c4836f1ec6445c12e867500e64f641198087012600b410c85648127163497040738d460b14039808680ef0e241a182bf056e446c03b9225024e025c043408da5723aea044c0bf0c2901fe16b84b280fb06ac3b4407b924e01f43e686b700f501f60248f8b125901ee03d852d125601fc9c0407b809224b4493807b123601f449585db269208c41b4897b124a0bbc30e82cf213d01f603e807f8c5e0bba03ec92700924e24496407b83220126493808720621aac49586550bda45148a484fd06de055448d821f0091011e023894a80970d6c0254049853e0122020c8c9008101ce11a8422804b1944012405d8c3a06fa02ac379049d014605286a6808b19d41f14043895a084a01cc675027100de29f82d0806309041ab402586fe1f52011c19b06b6099a00fce4f1d161974749401d9ace063466840178bba19cc96f8017015a1c4200bc2c52599003e0078017003a1c445bf86750ce6472200ec00f003a092c0118065004a007c5ae839d16d5007e021800f003a02940118017004a00c404492070c8a10d482b84a1078a13bc00f4031814a40e4322808901ca481c08282db23861284137884700fa0a5c1c181f103a900960078023003a029403280170496129c5b040238ed2010a00ec00f002e43540118711141200745bc4023801e005c86a8023004a00dc018867307062dfa01bc00f004600946298065002e435423885f30706010c27b854f1d1d) (ReplayFast.packedGroup 6 0x5e00b80268047005c01140c9802e45d2063c0171855031600b82748183005c43f40bf802e4e7a05dc0170c15005600b80148173005c61e40b5802e4dfa059c017065502be00b8fe0815b005c7d140ab802e275a053c0171301028600b89fc812f005c49e4091802e25f2047c0171401022e00b89848113005c526407f802e294203ec017165101e600b8b1080eb005c5a74071802e2b2a036c017167501ae00b89a680cf005c4f94063802e291a023c01706d9006628880188037005c8e18165020a130c00d80510656134485b87c10ec2411461d875f0195006e00d82b7069a13cc047404398a2035c74340399d42035c62c40319d1e00c41bc8042806329f47478165006201d40238038806315342a88165038200c4158864520ad0186007903080bf005c4fc405d8aae03e42ac40218042183202bcd7b058a35d2016c0170059014600b8379181d009601282568097005c056404986f225fa023c10f264601ca021c12d170e0dbc35280410326010c7329297072a037402e91ae80870c7c170863f001641dc195404186de373487e839b18ba399201cc21f1cc9005e82e801703e600e400b80430082003c3864043858a1aba020c60d0042005c0f98039a0820292012c08d0369005e162868d002e0b1489382ef0c1a1784007834f06d200e47c5821f1002200c3288073061624ec4b682af23b61f440128cc9096e466c246829905460a843ac81ed004204fc0aa85a1044216bc7d7849f243a14d44ab848108c100e689380a50f060e441ac817d1ac9005e16280170d1900d618883790ec9005e820800f000a00d40528683058a005c4bd8938802f1a0c162897b006a02943428683069e005c7c587cf06f20c5c3b28573126d00d6162800f006a0c7c1c8830f062e0c2201ac683063900b600786ac80570d840434021810e00b44fe802113fe4104015402d805a0084992402d805a0bbc01a88c913fa00a40434035936e00844ff802d05de23244fe8731010d00b6161802113fe021c015c06313d500a61b280ae804300848184027a73e2d3a00bd0410069003e3558017001e009c306802b005a25f41598371062219341a98029268a0cc452581290e5234ca016c60d00030d5431782b306e20c443268a6b25ba4244393873d0f5a0c041d483a72302037c10483fd000100ae15e82b3062219344fc862f14d64244393830113be04a41984027801e005c16286ab004e008401581190072191401689ed13c614ec036849902d600fc40a89c91d9627ca01cc00f00420c4435582c5002e0c7c8ba836d1c8900ae013802b015a04640238d7d02aa4d041828c3f00690086013800f002e0b143558039008202b4015896d00420c32020c017058a1aac007803913d60dc401ec04b010d00e64fe802700562602007c017058a1aac0078039127200a4288802a8073009c01580ad12760c4432680a1127a24bc31785c900723b2c49b92810b1e017c0d483bd03be452201cc31f00920db41af8e44805702b433980a50052191432b84a1066201ac4239057202e3e4c1ef806700fe02548a285ed026201f4160802b0465003e00b89b7002e26d400b82c5004e00e4322802d007a18bc2e4817d1362021c4d78fef001e26b432a92df23c626ac03c838c807b005c9694039802e1aac01c862f0c66297a01cc0170d5600e44dc89971356340403c81a88073005c16286ab1372317c4cb9267055e1f043908761019a1d7c4d94033857207540f082eb042206d2016c041066100ae89291f4804f144400340218c1a08dc306802112ad005e8a283890d3e1a8416286ab002e009c19d808700560c7c23180511c8900ae1a1833b07120e1c3398645022a00ac0168327014e08cc89790b324760234092402ba4c60602013c017004e08cc02b8389070e1a841b782c50d5619cc01589950066264a015c47d0ce600ac30689f900670c441b0823125820c7c04b8e4504aa1cd2015c5e5053e00ac4fe8361007900ae14f85e5005600cc0f392c100a100ce39f829d2582269a015c62f06c21c0a013c057002e1a7c35082c5071219cc02185110172263c003871113be18344f485330622274c94d92bd0059005e1c486a1058a19cc2a7922520aa005c015802708c6021c018815909964a6433283b50d79009e1c3838925620cec013402b87121a7c41582b7070e005c94f86a10ce6428425183e92582498c80a40178712154434f86a1002e191401c80912581005e3558389002e05640198086802f1a7c1c486ab002e00b4015854f0aa20b14030821f1976397472b8e611a3203f41fc8dc280c31a7c3558017005a0e1c35082c5006242cc045806100e20222015c54f058a41f412f802a812f0b1c0434071871208c4339920704aa1cd4955807101da08cc0838511000e04dc4d18b632536025a030c2c50d561a8434f8017011608c43398045229e0d2c90382bf00c2036c5fc847b0a9645ac5de408b871219cc19d8045240e319c04590b1041a49cc5f38163026615b414040a7856e0d949608327004e01146338232805b0e1c18f90db248a0d9496091110059025e0d88086812b1914089409393ce05bc4d9408f8b8208ec11c8194811b086c4424077926e1d9449c4075863e0dbc81c807386f2076a031c0a500c627f444989e10f621dc44ea40638a5a0294177860d0bc2018c4e3917f13c2))) (q (q (ReplayFast.packedGroup 6 0x175c035808706ba009c32085730141009e02683790f9e3cf400140258c5e18dc177401d821a0d9400e810d004a000c4348063006a0222012c15500c201fc052802386ca0076016803c802f02e402640038006008c00b80a5004e00542888042802f009c4bf801d12aa008c0018017004a3c9414c8055260601ea012c017005619440aa935d0f9a1adc7e78973007619fa001c003004a00743b88aa4804b009c0128022804f008c00e8017001e012c89e8047145a074c5524023803a00a4019801d0052008c3b889de803b00740438017003a009c3d8806113f50076016806108a2009c00b8039002a25fc37589611ea22f4c01589470f9a007435b8fcf12e500e600b829b03761834020897f009200e2020c511001201043b440478caa4d4a001c017004e01a4001403b803a04ec00b4027804e2aec01d8b1d0c1a29ac00b4027917e00ec58e80170c1a18bc016802b004e1f043dd87c71f721d8475986bb008e2cf432a935313d100ee4f48059167a015c00b802b00b628fc7ab87cd0d6e009c7e786370075016e02b83852072044202cc0570942195c415811080af2aec02b801706b625aa02bc0570f763b6c4b58abb002e0d6c0a58be9268a27a2013c0171f9e19ec59985d1004d015e00b8fcf21562ccc013c01d15c5008e043801713f6224c4f4401d803a14ac76481e30206293a00ecf0500461034295801c80473b240f18f0504320f3c320852b020613240ae80230179005e016805f00c201d4306801700ae0de418880271d22399c14881a125820c7a02bc06d00ae01e429b806100e9015e02b807500be183405f80270122010c05240278a22009a02bc04b00bd009e013805f00ae01d40e7809080af1a4402f80150121009e02b807500fa01c41bf802700da0cd4048405780be012c03c807100fa007c3be806c80a3114422d88a31ca9013e041809f1ab602049e68c48808b4f340224033801e00ca026c061011d00f6015800a805300a44d683710156274c01e89ce805302ac026899b010e013c4ec800f0051013e4e980870fce02aa026c9d301563404896898d0f764c347598f8b13b1011e325935d005618bc1bc9181210e0c4476383b100720a341fe820909ba037c2c14043803200ba01cc02b21ed00ce32a87b8805f00b4148402b86c20d7c01c807b069e00ac9508155258240e4434816506de010c328935d0f9a1adc81d8969008e0d841af803900f60d3c01592a102aa010c328935d0f9a1adc81d92c102f200cc0bb802f207206ac0b288690a6e4dd44af89530a220f8427b4043869e00ac01c835f06c201ec43492a102aa010c4c18979250225fa023c6971eba1f347948968808700e41b0822280730d8400f4025802a007e03080c7000700e4012801f000600b49be8f1514d60132001c0390006007a01cc0390e0e260a01cc253004b018400f8c1b003e0d540aa801f044a17a48cd401f9276025c012801f1271009649c802500c224fa012c097060624ea011c0a9009d007e1aa862f003e01ec188806100e602cc3c792e300ed007e16180c8803b19041e785790206132200dc0470015006610e903880130b1400a80a50032070c004800b004a064c46c90770166006c1bc801c80370294004801500320b140e1802511b2064c83b800b0166031400d84a10a2200dc8c484c3208a008c28883791702292400f4023a71a48f44728eef04d2008a012c7690029006e1628009001614ac00a80190a2202940d386b50346067c27b90dd1ece0d1c17680c5004a15f41b082e300a2007a004c015094214449c382c5006e005429580190a220d3c17891890942070c06580bb04c6029416184d511b2019409780430036002402b8c2d1a8e35cc6b78d6701ae49241fc809900a21b4436b87050eda1c6c39c805b0a0e48c4244853d0c5e01642f081c903b1006e32284a1114e13cc00d80391fb202545aa8459170900e61ff916b0b3232d200dc4f30c8a12845c484f1012a0ae460985f104e1002600a801900ca070c46c82c5006e14441a782f10942032c05d826309aa02940048eab1d4a3a4462d83f90132014404280d7016e02c436886d70eda1c6c28384890292186c00d8ce08013005400c82f1058a00dc288834f0942070c06580bb11b2019413180a509aa02bc0048b851d0e3a8462b8b830132014404280b70a3a1b4436b876d0e72016c29e90b70c5e19243e087a5055a46ba004c01500320bc416280370a220d3c25081c3019602ec46c8065045a002401c8c59010a1a643678fad02fe092c0fa8c0b098632440514043848e0532004c2c5002a006403280090386236401b8511069e0bc425080cb0176098c05282c309aa02bc1fc8043013201440b4816f02da03045aa80ad0a0e1dac36d811f183e196404a40ad829e052462480ad183d030628e83f908de035c34c90ab0ba21b4436a86d70f861f043b6871b0e721d5402d84890a7a21cc31785e10c9208a43d287a3056a08aa021c3f9002a135462880430d321b4436b876d0e361ce402d84890a7a09ec3b880c08177005426a838f07063a446b38e871d160fe49ea8d2300ca314402184590d321b4436b876d0e361ce402d84890a7a09ec3b880ba819700540c99386819303241af80968083010474781a50aad00c635280310aad01061b786a5025a0104018c19d006235e2013c2b300e1) (ReplayFast.packedGroup 5 0x64c68d87870dd21b4c9248e5b006e3992008c00f043e002c002802d063e00040528263189244345fa823121aa092c0bf4005804200048b1800b001e029418f801100ca001408780c30031003618f821f001a393a008c001001e0294005831f043e004400d810f005a393a00dc0210002458c005800f014a0c7c9b6801991b600b400bc2910a2a145c142809a802300840009163001e0294005831f043e08c40cf834d000a043c06188db21ba153c2a18e64801b13647254005801e0014005c001001e002c029831f043e008419480a5001a00440d08159024e03ec0168d5b1892346c04281750de21bcc37386d30d32396c2a68e5f09ba01ba008c00d001e002c02981b1236a00ba006c00f00160c7c10f81ad034e00b40298d5b1a36368c14886c9097212f45fa84651dd9002e1b7800f043e008c03d800122c60e1400e800b034e000c01680190bca006c319828f09fe0a42005c001004600848b1800b001e0c7c10f8329001a06c401280170042003c18f821f005a0a446d180510df60042012d163001e0c7c10f8024801b069400b800d004b312426c8c46802f356c26c8d58801b021400684d90aa2395c34c86cf0dde05d407f8cba801b02146608d1b01fe05d437886f30dce1b4c3c3869909ba396c2a68e5e8017002c0d680168017003c05a831f000206840d58601070a0074011800f00f60c7c10f802d1b463304624800b059a034c5d38de30df2445c7d68dfb04d60034124804f17e9008e00780a500010086016800f063e087c733401b85fe029a00cc98326a2022a00bc33b0cea1c44022400f805a0d94007801900364f249498159105d003e1b28003001e005c1b282311e0200041c29245105e12e4148401786ca0adc00d808d04623c0400b90b300b9006e1b28003001f08c4780800d001e005e1c28000801f01841c9829f00390016016821f0379000600180170002018400789a90c6e00ac89687c10e4244140eb876113fe49948c089f50b1a3272000c001000a26dc0008005002e000c2e4862f20fe1f043b091810ebe1634989400f802e00ac67640058046005a000c017005600140008329001e006a000c0250002175c82281e91d96021c1de82b306e2005c015867d14ca00840b789c08003009400b82b306e20ca40158087004e1734811800106b1009e194801701262992012c0170c6a1814194802b004a279c04380931195009601280170c5e1814765808713d600fc4e34025804a005a010c02b0f763b6c7c185a30f8e1aec3dd8edb0f861d541b88f83232208842d78431013a061c7bf825a800b001401040178006005c033804d006a028200bc01710d2)) (q (ReplayFast.packedGroup 2 0x1840038015001229f2003c00100160a4400680070029003614d800ba06200542a680370ed206940184005803e003c00080a522c60014087800b0019001600280210002458c00780a500160c7c10f867504c6431c0168c49221a2fd4008801707aa004c1549110802f098c05288db09aa005c0e081271982) (ReplayFast.packedGroup 0 0x14001802d0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26578 : (runProg 6 (evenMask 217) (s26578,get4 s26578 0) p26578).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1.H4 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [1, 2] 1 0 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4523 := (m.poolC true [38, 44] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h27 h32 h46 h64 h78 h86 h91 h96 h106 h109 h111 h112 h115 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u51 := (R u115 Z2613 115)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u117 (R u115 Z2544 115) 117) 121)
  have good : Claims4 f s26578 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4037 u78 78) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z982 4),(R Z5056 u15 15),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1851 68),(R Z6853 u111 111),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u57 Z2914 57),(R Z7604 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z176 1),Z4480,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1164,(R (R Z5394 u109 109) u124 124),Z1164,Z1164⟩,⟨Z2036,Z7068,Z2036,Z2036⟩,⟨(R Z3183 u46 46),(R Z7773 u111 111),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4748 u15 15) u78 78) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u27 Z1364 27),Z5724,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2250,Z7203,Z2250,Z2250⟩,Z3488⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4901 u78 78) u124 124),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1568,(R Z6600 u64 64),Z1568,Z1568⟩,⟨(R u115 Z2658 115),(R Z7407 u46 46),(R u115 Z2658 115),(R u115 Z2658 115)⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4080 u15 15),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,Z5234,Z1023,Z1023⟩,⟨(R u117 Z1913 117),Z6902,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u121 Z2937 121),(R Z7657 u111 111),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z250,(R Z4542 u124 124),Z250,Z250⟩,⟨(R u32 Z1200 32),(R Z5534 u109 109),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z7107,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3246,(R Z7836 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R Z466 u42 42),(R Z4790 u78 78),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z5794 u109 109),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R Z2316 u46 46),(R Z7261 u46 46),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3566⟩,⟨⟨Z734,(R Z4946 u15 15),Z734,Z734⟩,⟨(R u32 Z1618 32),Z6740,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u53 Z2724 53),Z7442,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3833⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4218,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z1107 86),(R (R Z5289 u109 109) u124 124),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z1969,(R Z6978 u46 46),Z1969,Z1969⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7688,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z323,(R (R Z4634 u109 109) u120 120),Z323,Z323⟩,⟨(R Z1282 u91 91),(R Z5565 u109 109),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u106 Z2179 106),(R Z7127 u64 64),(R u106 Z2179 106),(R u106 Z2179 106)⟩,Z3352⟩,⟨⟨(R u4 Z554 4),(R Z4838 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1481,(R (R Z5836 u109 109) u124 124),Z1481,Z1481⟩,⟨(R u112 Z2492 112),Z7305,(R u112 Z2492 112),(R u112 Z2492 112)⟩,Z3617⟩,⟨⟨(R u112 Z791 112),(R (R Z4994 u15 15) u109 109),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨(R Z1734 u42 42),Z6769,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u117 Z2751 117),(R Z7475 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3876⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4389 u109 109),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u86 Z1128 86),Z5339,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2001,Z7039,Z2001,Z2001⟩,⟨(R Z3074 u64 64),(R (R Z7727 u46 46) u111 111),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4714 u120 120),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1326,Z5679,Z1326,Z1326⟩,⟨Z2202,(R (R Z7171 u64 64) u111 111),Z2202,Z2202⟩,Z3418⟩,⟨⟨(R u68 Z590 68),(R (R Z4872 u78 78) u120 120),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1516 32),Z6377,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7360,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3696⟩,⟨⟨(R u86 Z895 86),(R (R Z5026 u15 15) u124 124),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1802,(R Z6802 u46 46),Z1802,Z1802⟩,⟨(R u53 Z2808 53),Z7520,(R u53 Z2808 53),(R u53 Z2808 53)⟩,(R (R Z3976 u15 15) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4045 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z989 4),Z5202,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1862 68),(R Z6874 u46 46),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u57 Z2920 57),Z7634,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z202 65),Z4490,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1172,(R Z5414 u120 120),Z1172,Z1172⟩,⟨(R Z2055 u48 48),Z7072,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z3205,(R Z7787 u46 46),Z3205,Z3205⟩⟩,⟨⟨(R u65 Z421 65),(R Z4770 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1394,(R Z5730 u109 109),Z1394,Z1394⟩,⟨(R (R Z2265 u42 42) u48 48),(R Z7223 u46 46),(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,Z3498⟩,⟨⟨Z655,(R Z4923 u15 15),Z655,Z655⟩,⟨Z1595,(R (R Z6708 u64 64) u111 111),Z1595,Z1595⟩,⟨(R u115 (R Z2662 u113 113) 115),Z7423,(R u115 (R Z2662 u113 113) 115),(R u115 (R Z2662 u113 113) 115)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4092 u15 15) u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1041 53),Z5259,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1937,Z6922,Z1937,Z1937⟩,⟨(R u121 Z2944 121),Z7665,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u86 Z270 86),(R Z4590 u109 109),(R u86 Z270 86),(R u86 Z270 86)⟩,⟨(R u86 Z1211 86),Z5540,(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R u121 Z2125 121),Z7112,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3263 u111 111),(R (R Z7845 u46 46) u64 64),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z493,(R (R Z4796 u78 78) u124 124),Z493,Z493⟩,⟨Z1447,(R Z5812 u120 120),Z1447,Z1447⟩,⟨Z2321,(R Z7282 u64 64),Z2321,Z2321⟩,Z3575⟩,⟨⟨Z742,(R Z4951 u15 15),Z742,Z742⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z6745 u111 111),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R u53 Z2729 53),(R Z7450 u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3854⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4240 u120 120),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1114 86),(R (R Z5307 u120 120) u124 124),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z1973,(R Z6991 u64 64),Z1973,Z1973⟩,⟨(R u57 Z3000 57),(R Z7696 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z330,(R Z4641 u109 109),Z330,Z330⟩,⟨Z1300,(R (R Z5581 u120 120) u124 124),Z1300,Z1300⟩,⟨(R u106 Z2183 106),Z7135,(R u106 Z2183 106),(R u106 Z2183 106)⟩,Z3373⟩,⟨⟨(R u4 Z561 4),(R (R Z4846 u78 78) u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1497,Z5862,Z1497,Z1497⟩,⟨(R u112 Z2496 112),Z7323,(R u112 Z2496 112),(R u112 Z2496 112)⟩,Z3641⟩,⟨⟨(R u1 Z817 1),(R Z5000 u15 15),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u106 Z1746 106),(R Z6778 u64 64),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2755 53),(R (R Z7483 u46 46) u111 111),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3880⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4398,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1134,(R Z5365 u109 109),Z1134,Z1134⟩,⟨Z2009,Z7044,Z2009,Z2009⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7732 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4727 u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1335,Z5696,Z1335,Z1335⟩,⟨Z2217,Z7175,Z2217,Z2217⟩,Z3427⟩,⟨⟨Z606,(R (R Z4877 u78 78) u109 109),Z606,Z606⟩,⟨(R u86 Z1535 86),Z6469,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2582,(R Z7373 u46 46),Z2582,Z2582⟩,Z3725⟩,⟨⟨(R u86 Z908 86),(R (R (R Z5032 u15 15) u109 109) u120 120),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1813,Z6823,Z1813,Z1813⟩,⟨(R u53 Z2821 53),Z7533,(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R Z3988 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4058 u15 15),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1004 68),Z5223,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1874 53),(R (R Z6880 u46 46) u64 64),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z2927 57),(R Z7640 u111 111),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z212 65),Z4510,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1178,Z5521,Z1178,Z1178⟩,⟨(R u112 Z2067 112),(R Z7079 u111 111),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3211,(R (R Z7795 u64 64) u111 111),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z428 65),(R Z4778 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 (R u27 Z1401 27) 32),(R Z5748 u120 120),(R u32 (R u27 Z1401 27) 32),(R u32 (R u27 Z1401 27) 32)⟩,⟨(R u112 (R u106 Z2269 106) 112),(R Z7234 u46 46),(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,Z3524⟩,⟨⟨Z663,(R (R Z4933 u15 15) u120 120),Z663,Z663⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z6727 u46 46),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2678,(R Z7431 u111 111),Z2678,Z2678⟩,Z3803⟩⟩,⟨⟨⟨Z35,(R Z4114 u15 15),Z35,Z35⟩,⟨(R u117 (R u86 Z1058 86) 117),Z5266,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R Z1949 u46 46),Z6936,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2948 57),(R Z7674 u46 46),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4609 u124 124),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u57 Z1242 57),(R Z5555 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2169 106),(R Z7117 u64 64),(R u106 Z2169 106),(R u106 Z2169 106)⟩,Z3319⟩,⟨⟨(R Z540 u91 91),(R Z4815 u78 78),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1471,Z5816,Z1471,Z1471⟩,⟨(R u106 Z2391 106),(R (R Z7291 u64 64) u111 111),(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3593⟩,⟨⟨(R Z753 u111 111),(R (R Z4971 u15 15) u109 109),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u1 Z1668 1),Z6752,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u53 Z2736 53),(R Z7457 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4278,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1119 86),Z5312,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z1977,(R Z7008 u64 64),Z1977,Z1977⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7706,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4646 u109 109),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1311,(R Z5585 u124 124),Z1311,Z1311⟩,⟨(R u106 Z2187 106),(R Z7144 u64 64),(R u106 Z2187 106),(R u106 Z2187 106)⟩,Z3385⟩,⟨⟨(R u68 Z574 68),(R (R Z4851 u78 78) u109 109),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1501 32),(R Z5872 u124 124),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u112 Z2500 112),(R Z7342 u64 64),(R u112 Z2500 112),(R u112 Z2500 112)⟩,Z3671⟩,⟨⟨(R u65 Z849 65),(R Z5006 u15 15),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1761,Z6782,Z1761,Z1761⟩,⟨(R u53 Z2761 53),(R Z7488 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3884⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4409 u124 124),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1146,Z5372,Z1146,Z1146⟩,⟨Z2022,Z7056,Z2022,Z2022⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7753 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4735 u15 15) u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1339,(R Z5705 u124 124),Z1339,Z1339⟩,⟨Z2230,(R Z7184 u46 46),Z2230,Z2230⟩,Z3445⟩,⟨⟨Z618,(R (R Z4882 u78 78) u109 109),Z618,Z618⟩,⟨(R u32 (R u27 Z1554 27) 32),(R Z6519 u46 46),(R u32 (R u27 Z1554 27) 32),(R u32 (R u27 Z1554 27) 32)⟩,⟨(R Z2607 u113 113),(R Z7388 u46 46),(R Z2607 u113 113),(R Z2607 u113 113)⟩,Z3730⟩,⟨⟨Z944,(R (R Z5044 u15 15) u124 124),Z944,Z944⟩,⟨(R u4 Z1827 4),Z6833,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 (R u115 Z2845 115) 117),(R (R Z7565 u64 64) u111 111),(R u117 (R u115 Z2845 115) 117),(R u117 (R u115 Z2845 115) 117)⟩,(R Z4013 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4073 u15 15),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1012 68),Z5229,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1900 117),Z6891,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u121 Z2931 121),(R Z7648 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4523 u109 109),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1182,(R Z5529 u124 124),Z1182,Z1182⟩,⟨(R u57 Z2095 57),Z7089,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3235 u64 64),(R Z7817 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z452,(R Z4783 u78 78),Z452,Z452⟩,⟨Z1409,Z5752,Z1409,Z1409⟩,⟨(R u112 (R u106 Z2279 106) 112),(R Z7244 u46 46),(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,Z3547⟩,⟨⟨(R Z676 u46 46),(R Z4940 u15 15),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u32 Z1611 32),Z6735,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u115 Z2696 115),Z7438,(R u115 Z2696 115),(R u115 Z2696 115)⟩,Z3827⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4190,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1067 117),(R Z5282 u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1963,(R Z6958 u64 64),Z1963,Z1963⟩,⟨(R u57 Z2955 57),(R Z7681 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z311,Z4618,Z311,Z311⟩,⟨(R u121 Z1270 121),(R Z5560 u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2175 106),Z7123,(R u106 Z2175 106),(R u106 Z2175 106)⟩,Z3337⟩,⟨⟨(R Z545 u91 91),(R (R Z4822 u78 78) u120 120),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1475,(R (R (R Z5832 u109 109) u120 120) u124 124),Z1475,Z1475⟩,⟨Z2418,Z7297,Z2418,Z2418⟩,Z3613⟩,⟨⟨(R Z757 u111 111),(R Z4977 u15 15),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u65 Z1700 65),Z6764,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2743 117),(R Z7464 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3868⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4302 u124 124),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u86 Z1124 86),(R Z5332 u109 109),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1986,(R Z7030 u64 64),Z1986,Z1986⟩,⟨(R u121 (R u115 Z3039 115) 121),Z7721,(R u121 (R u115 Z3039 115) 121),(R u121 (R u115 Z3039 115) 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4683 u124 124),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1319,Z5674,Z1319,Z1319⟩,⟨Z2193,(R Z7166 u64 64),Z2193,Z2193⟩,Z3412⟩,⟨⟨(R u68 Z583 68),(R Z4857 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1507,(R Z6280 u46 46),Z1507,Z1507⟩,⟨(R u112 (R Z2504 u111 111) 112),(R Z7349 u46 46),(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,Z3684⟩,⟨⟨Z873,(R Z5011 u15 15),Z873,Z873⟩,⟨Z1787,(R Z6789 u46 46),Z1787,Z1787⟩,⟨(R u117 Z2787 117),(R Z7508 u46 46),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3919⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4418,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1158,Z5388,Z1158,Z1158⟩,⟨(R Z2028 u111 111),Z7063,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7764 u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z384,(R (R Z4742 u15 15) u78 78),Z384,Z384⟩,⟨(R u27 Z1349 27),Z5719,(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨(R Z2238 u111 111),Z7193,(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3470⟩,⟨⟨Z639,(R Z4893 u78 78),Z639,Z639⟩,⟨(R u32 (R u27 Z1560 27) 32),(R Z6556 u46 46),(R u32 (R u27 Z1560 27) 32),(R u32 (R u27 Z1560 27) 32)⟩,⟨(R Z2611 u113 113),(R (R Z7394 u46 46) u64 64),(R Z2611 u113 113),(R Z2611 u113 113)⟩,Z3738⟩,⟨⟨(R u4 Z973 4),(R (R Z5052 u15 15) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1836 4),(R Z6845 u111 111),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2878,(R Z7584 u46 46),Z2878,Z2878⟩,(R (R Z4020 u78 78) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4039 u78 78) u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u4 Z984 4),Z5194,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1853 68),(R Z6855 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u57 Z2916 57),(R Z7608 u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4481 u109 109),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1165,(R Z5395 u109 109),Z1165,Z1165⟩,⟨Z2042,Z7069,Z2042,Z2042⟩,⟨Z3197,(R Z7775 u64 64),Z3197,Z3197⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4749 u15 15) u78 78),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u27 Z1365 27),(R Z5726 u109 109),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2252,Z7204,Z2252,Z2252⟩,Z3489⟩,⟨⟨(R Z651 u109 109),(R (R Z4902 u78 78) u124 124),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u27 Z1571 27),(R Z6669 u64 64),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u115 Z2659 115),Z7409,(R u115 Z2659 115),(R u115 Z2659 115)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4086 u15 15),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u53 Z1036 53),Z5249,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R Z1919 u109 109),(R Z6913 u46 46),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 Z2938 121),(R Z7659 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z251 u22 22),(R Z4543 u124 124),(R Z251 u22 22),(R Z251 u22 22)⟩,⟨(R u32 Z1202 32),Z5536,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z7108,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R Z3258 u111 111),(R (R Z7839 u46 46) u64 64),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u106 Z476 106),(R (R Z4791 u78 78) u109 109),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5795 u109 109),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R Z2318 u46 46),(R Z7264 u64 64),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3570⟩,⟨⟨Z736,(R (R Z4948 u15 15) u120 120),Z736,Z736⟩,⟨(R u32 Z1620 32),Z6742,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u53 Z2725 53),(R Z7443 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3835⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4222 u109 109),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u86 Z1108 86),(R Z5290 u109 109),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1970,(R Z6981 u64 64),Z1970,Z1970⟩,⟨(R u121 Z2981 121),Z7691,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z327,(R (R Z4637 u109 109) u124 124),Z327,Z327⟩,⟨Z1288,(R Z5574 u124 124),Z1288,Z1288⟩,⟨(R u106 Z2180 106),Z7131,(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3353⟩,⟨⟨(R u4 Z555 4),(R Z4840 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1485,(R Z5837 u109 109),Z1485,Z1485⟩,⟨(R u112 Z2493 112),(R Z7306 u64 64),(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3619⟩,⟨⟨(R u112 Z793 112),(R Z4996 u15 15),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨(R Z1736 u42 42),Z6773,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u117 (R Z2752 u113 113) 117),(R Z7476 u111 111),(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩,Z3877⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4390 u109 109),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1129,Z5354,Z1129,Z1129⟩,⟨Z2003,Z7040,Z2003,Z2003⟩,⟨(R Z3075 u64 64),(R Z7728 u46 46),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4718 u120 120),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1328,(R (R Z5683 u109 109) u120 120),Z1328,Z1328⟩,⟨Z2207,(R Z7172 u64 64),Z2207,Z2207⟩,Z3422⟩,⟨⟨(R u68 Z592 68),(R (R Z4873 u78 78) u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1519,Z6379,Z1519,Z1519⟩,⟨Z2560,(R Z7361 u64 64),Z2560,Z2560⟩,Z3697⟩,⟨⟨(R u86 Z897 86),(R Z5027 u15 15),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u115 Z1803 115),Z6809,(R u115 Z1803 115),(R u115 Z1803 115)⟩,⟨(R u53 Z2809 53),(R Z7521 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩,(R Z3982 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4047 u78 78),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z990 4),(R Z5205 u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1863 68),(R Z6877 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u57 Z2921 57),Z7635,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4498 u120 120),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1175,(R Z5415 u124 124),Z1175,Z1175⟩,⟨(R u112 Z2058 112),Z7076,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3206,(R Z7790 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u65 Z422 65),(R Z4773 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 (R u27 Z1395 27) 32),(R Z5731 u109 109),(R u32 (R u27 Z1395 27) 32),(R u32 (R u27 Z1395 27) 32)⟩,⟨(R Z2266 u42 42),Z7227,(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3501⟩,⟨⟨Z657,(R Z4925 u15 15),Z657,Z657⟩,⟨Z1599,Z6716,Z1599,Z1599⟩,⟨(R u115 (R Z2665 u113 113) 115),Z7424,(R u115 (R Z2665 u113 113) 115),(R u115 (R Z2665 u113 113) 115)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4106 u15 15) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1044 u22 22),(R Z5260 u109 109),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z1945 u46 46),(R Z6928 u46 46),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 (R Z2945 u113 113) 121),(R Z7666 u64 64),(R u121 (R Z2945 u113 113) 121),(R u121 (R Z2945 u113 113) 121)⟩⟩,⟨⟨(R Z276 u78 78),Z4598,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R (R Z1233 u96 96) u120 120),Z5541,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u106 Z2164 106),(R Z7114 u46 46),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u112 Z3293 112),(R (R Z7847 u64 64) u111 111),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4797 u78 78),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1455,(R Z5813 u120 120),Z1455,Z1455⟩,⟨(R u112 (R u106 Z2385 106) 112),(R Z7283 u46 46),(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,Z3577⟩,⟨⟨Z743,(R Z4967 u15 15),Z743,Z743⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z6747 u64 64),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u53 Z2731 53),Z7451,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3858⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4242 u124 124),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1116 86),(R Z5308 u120 120),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z1974,(R Z7000 u64 64),Z1974,Z1974⟩,⟨(R u57 Z3002 57),(R Z7701 u46 46),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z332,(R Z4642 u109 109),Z332,Z332⟩,⟨Z1302,(R Z5582 u120 120),Z1302,Z1302⟩,⟨(R u106 Z2184 106),(R Z7136 u64 64),(R u106 Z2184 106),(R u106 Z2184 106)⟩,Z3375⟩,⟨⟨(R u4 Z563 4),(R Z4847 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1498,(R (R Z5869 u120 120) u124 124),Z1498,Z1498⟩,⟨(R u112 Z2497 112),(R Z7328 u46 46),(R u112 Z2497 112),(R u112 Z2497 112)⟩,Z3645⟩,⟨⟨(R u65 Z840 65),(R Z5001 u15 15),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u106 Z1749 106),Z6779,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u53 Z2756 53),(R Z7484 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3881⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4405 u120 120),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1135,(R Z5369 u120 120),Z1135,Z1135⟩,⟨Z2010,(R Z7049 u46 46),Z2010,Z2010⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7737 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4730,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1336,(R (R Z5702 u120 120) u124 124),Z1336,Z1336⟩,⟨Z2223,Z7176,Z2223,Z2223⟩,Z3428⟩,⟨⟨Z607,(R (R (R Z4879 u78 78) u109 109) u120 120),Z607,Z607⟩,⟨(R u86 Z1544 86),(R Z6480 u46 46),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2598,(R Z7379 u46 46),Z2598,Z2598⟩,Z3726⟩,⟨⟨Z914,(R (R (R Z5033 u15 15) u109 109) u124 124),Z914,Z914⟩,⟨Z1818,(R Z6825 u46 46),Z1818,Z1818⟩,⟨(R u53 Z2822 53),(R Z7538 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R Z3996 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4060 u15 15),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1006 68),Z5224,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1877 53),(R (R Z6882 u64 64) u111 111),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u57 Z2928 57),Z7641,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z213 65),Z4518,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1179,Z5523,Z1179,Z1179⟩,⟨(R u112 Z2071 112),Z7080,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3232 u64 64),(R Z7796 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4780 u78 78) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u27 Z1403 27),(R Z5749 u120 120),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u106 Z2270 106),(R Z7237 u64 64),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3536⟩,⟨⟨Z664,(R (R Z4934 u15 15) u124 124),Z664,Z664⟩,⟨(R (R Z1604 u91 91) u96 96),Z6732,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2683,Z7432,Z2683,Z2683⟩,Z3806⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4116 u15 15),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z5267,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1954,Z6940,Z1954,Z1954⟩,⟨(R u57 Z2950 57),(R Z7675 u111 111),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z304,(R Z4610 u124 124),Z304,Z304⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z5556 u124 124),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u106 Z2171 106),Z7118,(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3323⟩,⟨⟨Z541,(R Z4817 u78 78),Z541,Z541⟩,⟨Z1472,(R (R Z5824 u109 109) u120 120),Z1472,Z1472⟩,⟨Z2412,Z7294,Z2412,Z2412⟩,Z3594⟩,⟨⟨(R Z754 u111 111),(R Z4973 u15 15),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u65 Z1689 65),Z6755,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2737 117),(R Z7458 u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3862⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4290,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u86 Z1120 86),Z5328,(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z1981,(R Z7015 u64 64),Z1981,Z1981⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7711 u64 64),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4647 u109 109),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1313,Z5586,Z1313,Z1313⟩,⟨(R u106 Z2188 106),(R Z7154 u46 46),(R u106 Z2188 106),(R u106 Z2188 106)⟩,Z3386⟩,⟨⟨(R u68 Z577 68),(R Z4853 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1503 32),(R Z6016 u46 46),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u112 (R Z2501 u111 111) 112),Z7343,(R u112 (R Z2501 u111 111) 112),(R u112 (R Z2501 u111 111) 112)⟩,Z3672⟩,⟨⟨(R u65 Z851 65),(R (R Z5008 u15 15) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,Z6783,Z1765,Z1765⟩,⟨(R u117 Z2784 117),Z7495,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3885⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4410 u124 124),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1151,(R Z5382 u109 109),Z1151,Z1151⟩,⟨(R Z2024 u111 111),Z7057,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7758 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4737 u15 15) u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1340,(R Z5706 u124 124),Z1340,Z1340⟩,⟨Z2235,Z7189,Z2235,Z2235⟩,Z3446⟩,⟨⟨Z619,(R (R Z4890 u78 78) u120 120),Z619,Z619⟩,⟨(R u32 Z1555 32),(R Z6520 u46 46),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R Z2608 u113 113),(R Z7391 u64 64),(R Z2608 u113 113),(R Z2608 u113 113)⟩,Z3733⟩,⟨⟨(R u115 Z956 115),(R Z5045 u15 15),(R u115 Z956 115),(R u115 Z956 115)⟩,⟨(R u4 Z1831 4),(R Z6835 u46 46),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2846 117),(R Z7566 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩,(R Z4014 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4074 u15 15),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1013 68),(R Z5231 u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1903 117),Z6895,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2933 121),Z7650,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z225,Z4530,Z225,Z225⟩,⟨(R u32 Z1187 32),Z5530,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u57 Z2100 57),(R Z7091 u46 46),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3237,(R Z7822 u64 64),Z3237,Z3237⟩⟩,⟨⟨Z461,(R Z4785 u78 78),Z461,Z461⟩,⟨(R u32 Z1413 32),(R Z5790 u109 109),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u112 (R u106 Z2281 106) 112),(R Z7247 u64 64),(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,Z3550⟩,⟨⟨(R Z677 u46 46),(R Z4941 u15 15),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u32 Z1612 32),Z6736,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R (R Z2718 u120 120) u124 124),Z7439,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,Z3828⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4198,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1069 117),Z5283,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1965,(R Z6967 u46 46),Z1965,Z1965⟩,⟨(R u121 Z2977 121),(R Z7683 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z315,Z4619,Z315,Z315⟩,⟨(R u121 Z1271 121),(R (R Z5562 u109 109) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2176 106),(R Z7124 u46 46),(R u106 Z2176 106),(R u106 Z2176 106)⟩,Z3339⟩,⟨⟨Z546,(R (R Z4823 u78 78) u124 124),Z546,Z546⟩,⟨Z1476,(R (R Z5833 u109 109) u120 120),Z1476,Z1476⟩,⟨(R (R Z2423 u15 15) u48 48),Z7301,(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,Z3614⟩,⟨⟨Z758,(R Z4978 u15 15),Z758,Z758⟩,⟨(R Z1706 u113 113),Z6766,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R u117 Z2744 117),Z7466,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3873⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4303 u124 124),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u86 Z1125 86),(R Z5336 u120 120),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1995,(R (R Z7035 u64 64) u111 111),Z1995,Z1995⟩,⟨Z3066,(R Z7722 u64 64),Z3066,Z3066⟩⟩,⟨⟨(R u4 Z346 4),Z4686,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1320,(R Z5676 u120 120),Z1320,Z1320⟩,⟨Z2194,(R (R Z7167 u46 46) u111 111),Z2194,Z2194⟩,Z3413⟩,⟨⟨(R u68 Z586 68),(R Z4858 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1510,Z6309,Z1510,Z1510⟩,⟨(R u112 (R Z2505 u111 111) 112),(R Z7352 u64 64),(R u112 (R Z2505 u111 111) 112),(R u112 (R Z2505 u111 111) 112)⟩,Z3689⟩,⟨⟨(R Z885 u22 22),(R (R Z5021 u15 15) u109 109),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R Z1790 u51 51),(R Z6790 u111 111),(R Z1790 u51 51),(R Z1790 u51 51)⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z7511 u64 64),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩,(R (R Z3973 u15 15) u78 78)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4420,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1160,Z5389,Z1160,Z1160⟩,⟨(R Z2029 u111 111),(R Z7064 u46 46),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z3180 u64 64),(R (R Z7765 u46 46) u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z387,(R (R (R Z4743 u15 15) u78 78) u109 109),Z387,Z387⟩,⟨(R u27 Z1353 27),(R Z5721 u120 120),(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨Z2239,Z7196,Z2239,Z2239⟩,Z3471⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R (R Z4898 u78 78) u120 120) u124 124),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u32 Z1562 32),(R Z6565 u64 64),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u115 Z2645 115),(R (R Z7396 u64 64) u111 111),(R u115 Z2645 115),(R u115 Z2645 115)⟩,Z3739⟩,⟨⟨(R u4 Z976 4),(R (R Z5053 u15 15) u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1837 4),(R Z6847 u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2880 u64 64),(R Z7587 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R Z4028 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4040 u78 78) u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z986 4),Z5199,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1854 68),(R Z6865 u46 46),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u57 Z2917 57),(R Z7619 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4482 u109 109),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1166,(R Z5396 u109 109),Z1166,Z1166⟩,⟨Z2046,Z7070,Z2046,Z2046⟩,⟨Z3199,(R Z7783 u46 46),Z3199,Z3199⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4750 u15 15) u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u27 Z1366 27),(R (R Z5728 u109 109) u120 120),(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R (R Z2263 u42 42) u48 48),Z7205,(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,Z3491⟩,⟨⟨Z653,(R Z4903 u78 78),Z653,Z653⟩,⟨Z1593,(R Z6672 u64 64),Z1593,Z1593⟩,⟨(R u115 (R Z2660 u113 113) 115),Z7414,(R u115 (R Z2660 u113 113) 115),(R u115 (R Z2660 u113 113) 115)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4088 u15 15),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u53 Z1038 53),(R Z5250 u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1924,(R Z6916 u64 64),Z1924,Z1924⟩,⟨(R u121 Z2940 121),Z7661,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u86 Z257 86),Z4546,(R u86 Z257 86),(R u86 Z257 86)⟩,⟨(R Z1205 u22 22),(R Z5538 u120 120),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z7110,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R Z3260 u111 111),(R (R Z7841 u64 64) u111 111),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4793 u78 78),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z5806,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R Z2319 u46 46),(R Z7271 u64 64),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3572⟩,⟨⟨Z737,(R (R Z4949 u15 15) u124 124),Z737,Z737⟩,⟨(R u32 Z1623 32),Z6743,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u53 Z2726 53),Z7447,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3837⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4230,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1110 86),(R Z5291 u109 109),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z1971,Z6986,Z1971,Z1971⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7693 u46 46),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z328,(R (R Z4638 u109 109) u124 124),Z328,Z328⟩,⟨Z1290,Z5575,Z1290,Z1290⟩,⟨(R u106 Z2181 106),(R Z7133 u46 46),(R u106 Z2181 106),(R u106 Z2181 106)⟩,Z3355⟩,⟨⟨(R u4 Z557 4),(R (R Z4841 u78 78) u109 109),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1495,(R (R Z5857 u120 120) u124 124),Z1495,Z1495⟩,⟨(R u112 Z2494 112),(R Z7316 u46 46),(R u112 Z2494 112),(R u112 Z2494 112)⟩,Z3620⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z4998 u15 15) u120 120),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u106 Z1743 106),Z6774,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2753,Z7477,Z2753,Z2753⟩,Z3878⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4391 u109 109),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1131,(R Z5355 u109 109),Z1131,Z1131⟩,⟨Z2004,Z7041,Z2004,Z2004⟩,⟨(R Z3077 u64 64),(R (R Z7729 u46 46) u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4722 u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1330,(R (R Z5684 u109 109) u124 124),Z1330,Z1330⟩,⟨Z2210,Z7173,Z2210,Z2210⟩,Z3424⟩,⟨⟨Z599,(R Z4874 u78 78),Z599,Z599⟩,⟨(R u86 Z1531 86),Z6425,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2576,(R Z7366 u46 46),Z2576,Z2576⟩,Z3716⟩,⟨⟨(R u86 Z901 86),(R Z5028 u15 15),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u115 Z1805 115),(R Z6814 u46 46),(R u115 Z1805 115),(R u115 Z1805 115)⟩,⟨(R u53 Z2810 53),Z7525,(R u53 Z2810 53),(R u53 Z2810 53)⟩,(R Z3984 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4048 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z999 68),Z5206,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1864 68),(R (R Z6878 u46 46) u111 111),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 Z2922 57),Z7637,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4502 u124 124),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1176,(R Z5416 u124 124),Z1176,Z1176⟩,⟨(R u112 Z2061 112),Z7077,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3207,(R (R Z7791 u46 46) u111 111),Z3207,Z3207⟩⟩,⟨⟨(R u65 Z424 65),(R Z4775 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u27 Z1398 27),Z5742,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2267 u48 48),Z7230,(R Z2267 u48 48),(R Z2267 u48 48)⟩,Z3503⟩,⟨⟨Z658,(R Z4926 u15 15),Z658,Z658⟩,⟨(R (R Z1600 u91 91) u96 96),Z6722,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2666,Z7428,Z2666,Z2666⟩,Z3797⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4108 u15 15) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z5264 u120 120),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1947,(R Z6931 u64 64),Z1947,Z1947⟩,⟨Z2946,Z7667,Z2946,Z2946⟩⟩,⟨⟨Z281,(R Z4606 u120 120),Z281,Z281⟩,⟨Z1235,(R Z5551 u109 109),Z1235,Z1235⟩,⟨(R u106 Z2166 106),(R Z7115 u111 111),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R Z7851 u46 46) u64 64),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z526,(R Z4798 u78 78),Z526,Z526⟩,⟨Z1469,(R Z5814 u124 124),Z1469,Z1469⟩,⟨(R u112 (R u106 Z2386 106) 112),(R Z7286 u64 64),(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,Z3589⟩,⟨⟨Z745,(R Z4968 u15 15),Z745,Z745⟩,⟨(R (R u32 Z1632 32) u64 64),Z6749,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R u53 Z2732 53),(R Z7452 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3859⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4246,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1117 86),(R Z5310 u124 124),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z1975,Z7001,Z1975,Z1975⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7702 u111 111),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z333,(R Z4643 u109 109),Z333,Z333⟩,⟨Z1305,(R Z5583 u120 120),Z1305,Z1305⟩,⟨(R u106 Z2185 106),Z7139,(R u106 Z2185 106),(R u106 Z2185 106)⟩,Z3382⟩,⟨⟨(R u4 Z564 4),(R Z4848 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1499,(R (R Z5870 u120 120) u124 124),Z1499,Z1499⟩,⟨(R u112 Z2498 112),Z7333,(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3647⟩,⟨⟨(R u65 Z843 65),(R Z5003 u15 15),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u106 Z1752 106),Z6780,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u53 Z2758 53),(R (R Z7485 u46 46) u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3882⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4406 u120 120),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1137,(R Z5370 u124 124),Z1137,Z1137⟩,⟨Z2013,Z7053,Z2013,Z2013⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7740 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4732,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1337,(R Z5703 u120 120),Z1337,Z1337⟩,⟨Z2224,Z7177,Z2224,Z2224⟩,Z3430⟩,⟨⟨Z608,(R (R (R Z4880 u78 78) u109 109) u124 124),Z608,Z608⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z6492 u64 64),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2601,(R Z7384 u46 46),Z2601,Z2601⟩,Z3727⟩,⟨⟨Z917,(R (R Z5034 u15 15) u109 109),Z917,Z917⟩,⟨(R u4 Z1822 4),(R Z6828 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 (R u115 Z2843 115) 117),(R Z7562 u46 46),(R u117 (R u115 Z2843 115) 117),(R u117 (R u115 Z2843 115) 117)⟩,(R Z4002 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4066 u15 15),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1008 68),Z5226,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1879 53),(R Z6883 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 Z2929 57),(R Z7642 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4521 u109 109),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1180,(R Z5524 u109 109),Z1180,Z1180⟩,⟨(R Z2079 u120 120),(R Z7081 u64 64),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R Z3233 u64 64),(R Z7811 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4781 u78 78) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u27 Z1404 27),(R Z5750 u124 124),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u112 Z2273 112),Z7238,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3540⟩,⟨⟨Z666,(R Z4935 u15 15),Z666,Z666⟩,⟨(R u32 Z1607 32),Z6733,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2684,(R Z7433 u64 64),Z2684,Z2684⟩,Z3823⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4118 u15 15),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1064 117),(R Z5277 u109 109),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1957,(R Z6945 u64 64),Z1957,Z1957⟩,⟨(R u57 Z2951 57),Z7676,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4611 u124 124),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u57 (R u27 Z1250 27) 57),Z5557,(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨(R u106 Z2173 106),Z7121,(R u106 Z2173 106),(R u106 Z2173 106)⟩,Z3325⟩,⟨⟨(R Z543 u91 91),(R (R Z4818 u78 78) u109 109),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1473,(R Z5826 u109 109),Z1473,Z1473⟩,⟨Z2413,Z7295,Z2413,Z2413⟩,Z3595⟩,⟨⟨(R Z755 u111 111),(R (R Z4975 u15 15) u120 120),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u65 Z1692 65),(R Z6760 u46 46),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2740 117),(R Z7460 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3864⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4291,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u86 Z1122 86),Z5329,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1982,(R Z7021 u64 64),Z1982,Z1982⟩,⟨(R u121 (R u115 Z3036 115) 121),(R Z7717 u64 64),(R u121 (R u115 Z3036 115) 121),(R u121 (R u115 Z3036 115) 121)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4678 u120 120),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1315,(R Z5660 u124 124),Z1315,Z1315⟩,⟨Z2189,(R Z7159 u46 46),Z2189,Z2189⟩,Z3388⟩,⟨⟨(R u68 Z580 68),(R (R Z4855 u78 78) u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1504 32),(R Z6100 u64 64),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u112 (R Z2502 u111 111) 112),Z7344,(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩,Z3675⟩,⟨⟨(R Z859 u113 113),(R (R Z5009 u15 15) u124 124),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1770,Z6787,Z1770,Z1770⟩,⟨(R u117 Z2785 117),(R Z7497 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3886⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4411 u124 124),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1153,(R Z5386 u120 120),Z1153,Z1153⟩,⟨(R Z2025 u111 111),Z7058,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7762 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4739 u15 15) u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u27 Z1346 27),Z5707,(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨(R Z2236 u111 111),Z7190,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3456⟩,⟨⟨(R Z620 u15 15),(R (R Z4891 u78 78) u124 124),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u32 Z1557 32),(R Z6529 u64 64),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R Z2609 u113 113),(R (R Z7392 u46 46) u111 111),(R Z2609 u113 113),(R Z2609 u113 113)⟩,Z3735⟩,⟨⟨(R Z964 u91 91),(R Z5046 u15 15),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1833 4),(R Z6838 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2847 117),(R Z7574 u46 46),(R u117 Z2847 117),(R u117 Z2847 117)⟩,(R Z4015 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4076 u15 15),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1015 68),(R Z5232 u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1907 117),(R Z6897 u46 46),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u121 Z2934 121),(R Z7651 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z228,(R Z4538 u120 120),Z228,Z228⟩,⟨(R u32 Z1190 32),Z5531,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u57 Z2102 57),Z7093,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3242,(R (R Z7829 u46 46) u64 64),Z3242,Z3242⟩⟩,⟨⟨(R Z462 u42 42),(R Z4787 u78 78),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5792 u109 109) u120 120),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2308,(R Z7253 u46 46),Z2308,Z2308⟩,Z3563⟩,⟨⟨Z732,(R Z4943 u15 15),Z732,Z732⟩,⟨(R u32 Z1614 32),Z6737,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u53 Z2721 53),(R Z7440 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3829⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4206,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u86 Z1104 86),Z5284,(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z1966,(R Z6970 u64 64),Z1966,Z1966⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R Z7684 u46 46) u64 64),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z316,(R Z4626 u109 109),Z316,Z316⟩,⟨(R u121 Z1279 121),(R (R Z5563 u109 109) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2177 106),(R Z7125 u111 111),(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3341⟩,⟨⟨(R u4 Z548 4),(R Z4824 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1478,(R (R Z5834 u109 109) u120 120),Z1478,Z1478⟩,⟨(R (R Z2426 u15 15) u48 48),Z7302,(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,Z3615⟩,⟨⟨(R u32 Z772 32),(R Z4991 u15 15),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1712,Z6767,Z1712,Z1712⟩,⟨(R u117 Z2745 117),(R Z7470 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3874⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4306,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u86 Z1126 86),(R Z5337 u124 124),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1998,(R Z7036 u64 64),Z1998,Z1998⟩,⟨Z3072,(R Z7723 u46 46),Z3072,Z3072⟩⟩,⟨⟨(R u4 Z347 4),Z4690,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1322,(R Z5677 u124 124),Z1322,Z1322⟩,⟨Z2196,(R Z7168 u46 46),Z2196,Z2196⟩,Z3415⟩,⟨⟨(R u68 Z587 68),(R (R Z4868 u78 78) u109 109),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1512 32),(R Z6336 u46 46),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7356,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3691⟩,⟨⟨(R Z887 u22 22),(R Z5023 u15 15),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u115 Z1797 115),Z6791,(R u115 Z1797 115),(R u115 Z1797 115)⟩,⟨(R u117 (R u86 Z2789 86) 117),Z7516,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩,(R (R Z3974 u15 15) u78 78)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4470,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1161,(R Z5391 u109 109),Z1161,Z1161⟩,⟨Z2030,Z7066,Z2030,Z2030⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z7767 u64 64) u111 111),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4745 u15 15) u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u27 Z1358 27),(R Z5722 u124 124),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R Z2240 u111 111),(R Z7198 u46 46),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3472⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z4899 u78 78) u120 120),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u27 Z1564 27),(R Z6568 u64 64),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u115 Z2647 115),Z7400,(R u115 Z2647 115),(R u115 Z2647 115)⟩,Z3741⟩,⟨⟨(R u4 Z978 4),(R (R Z5054 u15 15) u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1838 4),Z6850,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2881 u64 64),(R Z7596 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R (R Z4034 u78 78) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4044 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z987 4),(R Z5200 u109 109),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1860 68),(R Z6870 u46 46),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u57 Z2918 57),(R (R Z7629 u46 46) u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z192 1),(R Z4483 u109 109),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1169,(R (R Z5412 u120 120) u124 124),Z1169,Z1169⟩,⟨(R Z2052 u48 48),Z7071,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3200,(R Z7786 u64 64),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z418 65),(R Z4768 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u27 Z1367 27),(R (R Z5729 u109 109) u124 124),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R (R Z2264 u42 42) u48 48),Z7215,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,Z3495⟩,⟨⟨Z654,(R Z4921 u15 15),Z654,Z654⟩,⟨Z1594,(R (R Z6700 u46 46) u64 64),Z1594,Z1594⟩,⟨(R u115 (R Z2661 u113 113) 115),(R Z7419 u46 46),(R u115 (R Z2661 u113 113) 115),(R u115 (R Z2661 u113 113) 115)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4090 u15 15) u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1039 53),Z5256,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1925,Z6917,Z1925,Z1925⟩,⟨(R u121 Z2941 121),(R Z7663 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u86 Z264 86),Z4550,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R u86 Z1209 86),(R Z5539 u124 124),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R u121 Z2123 121),Z7111,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3261 u111 111),(R Z7842 u64 64),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4795 u78 78) u120 120),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z5811 u120 120) u124 124),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R Z2320 u46 46),(R Z7279 u46 46),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3574⟩,⟨⟨Z739,(R Z4950 u15 15),Z739,Z739⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z6744 u46 46),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u53 Z2728 53),(R Z7449 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3841⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4238 u120 120),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1113 86),Z5301,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z1972,(R Z6988 u46 46),Z1972,Z1972⟩,⟨Z2999,Z7695,Z2999,Z2999⟩⟩,⟨⟨Z329,(R (R Z4639 u109 109) u124 124),Z329,Z329⟩,⟨Z1299,Z5576,Z1299,Z1299⟩,⟨(R u106 Z2182 106),(R Z7134 u111 111),(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3359⟩,⟨⟨(R u4 Z560 4),(R (R Z4845 u78 78) u120 120),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1496,(R Z5859 u120 120),Z1496,Z1496⟩,⟨(R u112 Z2495 112),(R Z7319 u64 64),(R u112 Z2495 112),(R u112 Z2495 112)⟩,Z3635⟩,⟨⟨(R u1 Z814 1),(R (R Z4999 u15 15) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1744,(R Z6775 u46 46),Z1744,Z1744⟩,⟨(R u53 Z2754 53),(R Z7482 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3879⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4392 u109 109),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1132,Z5364,Z1132,Z1132⟩,⟨Z2007,Z7042,Z2007,Z2007⟩,⟨(R Z3078 u64 64),(R (R Z7731 u64 64) u111 111),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4726 u124 124),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1331,(R Z5686 u109 109),Z1331,Z1331⟩,⟨Z2212,Z7174,Z2212,Z2212⟩,Z3425⟩,⟨⟨Z605,(R Z4875 u78 78),Z605,Z605⟩,⟨Z1533,Z6449,Z1533,Z1533⟩,⟨Z2581,(R Z7369 u64 64),Z2581,Z2581⟩,Z3719⟩,⟨⟨(R u86 Z903 86),(R (R Z5030 u15 15) u109 109),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u115 Z1808 115),Z6818,(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨(R u53 Z2820 53),(R Z7530 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R Z3986 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4056 u15 15),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1002 68),Z5207,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1871,(R Z6879 u46 46),Z1871,Z1871⟩,⟨(R u57 Z2926 57),(R Z7639 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z208 65),Z4506,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1177,Z5417,Z1177,Z1177⟩,⟨(R u112 Z2065 112),(R Z7078 u46 46),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3209,(R (R Z7793 u46 46) u64 64),Z3209,Z3209⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4776 u78 78) u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 (R u27 Z1400 27) 32),(R (R Z5747 u120 120) u124 124),(R u32 (R u27 Z1400 27) 32),(R u32 (R u27 Z1400 27) 32)⟩,⟨(R (R Z2268 u42 42) u48 48),Z7232,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,Z3505⟩,⟨⟨Z660,(R Z4931 u15 15),Z660,Z660⟩,⟨(R (R Z1601 u91 91) u96 96),Z6725,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2677,(R Z7430 u46 46),Z2677,Z2677⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4110 u15 15) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z5265 u124 124),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R Z1948 u46 46),Z6934,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2947 57),(R Z7672 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4608 u120 120),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z5553,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u106 Z2167 106),Z7116,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3317,(R (R Z7852 u64 64) u111 111),Z3317,Z3317⟩⟩,⟨⟨Z532,(R Z4814 u78 78),Z532,Z532⟩,⟨Z1470,(R Z5815 u124 124),Z1470,Z1470⟩,⟨(R u112 Z2388 112),(R (R Z7289 u46 46) u64 64),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3591⟩,⟨⟨Z748,(R Z4970 u15 15),Z748,Z748⟩,⟨(R u1 Z1663 1),Z6751,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2735 53),Z7455,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3860⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4250,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1118 86),(R Z5311 u124 124),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z1976,(R Z7005 u46 46),Z1976,Z1976⟩,⟨(R u57 Z3011 57),(R Z7704 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z334,(R Z4645 u109 109),Z334,Z334⟩,⟨Z1310,(R Z5584 u124 124),Z1310,Z1310⟩,⟨(R u106 Z2186 106),(R Z7141 u46 46),(R u106 Z2186 106),(R u106 Z2186 106)⟩,Z3384⟩,⟨⟨(R u4 Z566 4),(R Z4850 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1500,(R Z5871 u120 120),Z1500,Z1500⟩,⟨(R u112 Z2499 112),(R Z7339 u46 46),(R u112 Z2499 112),(R u112 Z2499 112)⟩,Z3651⟩,⟨⟨(R u65 Z845 65),(R (R Z5004 u15 15) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u106 Z1755 106),Z6781,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u53 Z2759 53),(R (R Z7487 u64 64) u111 111),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3883⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4407 u120 120),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1143,Z5371,Z1143,Z1143⟩,⟨Z2016,Z7055,Z2016,Z2016⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7747 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4734 u15 15) u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1338,(R Z5704 u120 120),Z1338,Z1338⟩,⟨Z2225,Z7179,Z2225,Z2225⟩,Z3443⟩,⟨⟨Z609,(R (R Z4881 u78 78) u109 109),Z609,Z609⟩,⟨Z1553,(R Z6517 u46 46),Z1553,Z1553⟩,⟨Z2602,(R Z7387 u64 64),Z2602,Z2602⟩,Z3729⟩,⟨⟨(R Z940 u51 51),(R (R Z5035 u15 15) u109 109),(R Z940 u51 51),(R Z940 u51 51)⟩,⟨(R u4 Z1825 4),Z6829,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 (R u115 Z2844 115) 117),(R (R Z7563 u46 46) u64 64),(R u117 (R u115 Z2844 115) 117),(R u117 (R u115 Z2844 115) 117)⟩,(R Z4008 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4068 u15 15),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1010 68),(R Z5227 u109 109),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1885 53),Z6886,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u121 Z2930 121),Z7646,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4522 u109 109),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1181,(R Z5528 u120 120),Z1181,Z1181⟩,⟨Z2083,Z7084,Z2083,Z2083⟩,⟨(R Z3234 u64 64),(R (R Z7816 u64 64) u111 111),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z440,(R Z4782 u78 78),Z440,Z440⟩,⟨(R u32 Z1407 32),(R Z5751 u124 124),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u112 Z2275 112),Z7242,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3545⟩,⟨⟨Z669,(R Z4938 u15 15),Z669,Z669⟩,⟨(R u32 Z1608 32),Z6734,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R Z2690 u51 51),Z7434,(R Z2690 u51 51),(R Z2690 u51 51)⟩,Z3826⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4120 u15 15),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1065 117),(R Z5281 u120 120),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1959,Z6953,Z1959,Z1959⟩,⟨(R u57 Z2953 57),(R Z7677 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z307 u15 15),Z4617,(R Z307 u15 15),(R Z307 u15 15)⟩,⟨(R u121 Z1268 121),Z5558,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2174 106),Z7122,(R u106 Z2174 106),(R u106 Z2174 106)⟩,Z3331⟩,⟨⟨(R Z544 u91 91),(R Z4820 u78 78),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1474,(R Z5827 u109 109),Z1474,Z1474⟩,⟨Z2415,Z7296,Z2415,Z2415⟩,Z3596⟩,⟨⟨(R Z756 u111 111),(R (R Z4976 u15 15) u124 124),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u65 Z1698 65),(R Z6763 u64 64),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2741 117),Z7462,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3866⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4298 u120 120),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u86 Z1123 86),Z5331,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1984,(R Z7026 u64 64),Z1984,Z1984⟩,⟨(R u121 Z3037 121),(R Z7719 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4682 u124 124),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1317,Z5661,Z1317,Z1317⟩,⟨Z2190,(R Z7163 u46 46),Z2190,Z2190⟩,Z3390⟩,⟨⟨(R u68 Z581 68),(R (R Z4856 u78 78) u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1506,(R Z6156 u46 46),Z1506,Z1506⟩,⟨(R u112 (R Z2503 u111 111) 112),Z7347,(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,Z3677⟩,⟨⟨Z864,(R Z5010 u15 15),Z864,Z864⟩,⟨Z1776,Z6788,Z1776,Z1776⟩,⟨(R u117 (R u86 Z2786 86) 117),Z7506,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,Z3911⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4414,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1154,(R Z5387 u124 124),Z1154,Z1154⟩,⟨(R Z2027 u111 111),Z7062,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z3158,(R (R Z7763 u46 46) u111 111),Z3158,Z3158⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4740 u15 15) u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u27 Z1347 27),(R Z5717 u109 109),(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨(R Z2237 u111 111),Z7191,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3469⟩,⟨⟨Z637,(R Z4892 u78 78),Z637,Z637⟩,⟨(R u32 (R u27 Z1558 27) 32),(R Z6553 u46 46),(R u32 (R u27 Z1558 27) 32),(R u32 (R u27 Z1558 27) 32)⟩,⟨(R Z2610 u113 113),(R Z7393 u46 46),(R Z2610 u113 113),(R Z2610 u113 113)⟩,Z3737⟩,⟨⟨Z970,(R (R (R Z5051 u15 15) u120 120) u124 124),Z970,Z970⟩,⟨(R u4 Z1834 4),(R Z6844 u46 46),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2848 117),(R Z7577 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩,(R Z4016 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4078 u15 15),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1016 68),Z5233,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1909 117),(R Z6900 u64 64),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2935 121),(R Z7656 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z249 u22 22),(R Z4540 u120 120),(R Z249 u22 22),(R Z249 u22 22)⟩,⟨(R u32 Z1191 32),Z5533,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2105 u42 42),(R Z7103 u46 46),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3244,(R (R Z7831 u64 64) u111 111),Z3244,Z3244⟩⟩,⟨⟨(R Z464 u42 42),(R Z4788 u78 78),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R Z5793 u109 109) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2310,(R Z7256 u64 64),Z2310,Z2310⟩,Z3564⟩,⟨⟨Z733,(R (R Z4944 u15 15) u109 109),Z733,Z733⟩,⟨(R u32 Z1617 32),Z6738,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u53 Z2722 53),(R Z7441 u111 111),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4210,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z1105 86),(R (R Z5288 u109 109) u120 120),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1968,Z6976,Z1968,Z1968⟩,⟨(R u121 Z2979 121),(R (R Z7686 u64 64) u111 111),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z322,(R (R Z4633 u109 109) u120 120),Z322,Z322⟩,⟨(R u121 Z1280 121),(R Z5564 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2178 106),Z7126,(R u106 Z2178 106),(R u106 Z2178 106)⟩,Z3351⟩,⟨⟨(R u4 Z551 4),(R Z4825 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1479,(R (R Z5835 u109 109) u124 124),Z1479,Z1479⟩,⟨(R u112 Z2491 112),(R Z7303 u46 46),(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3616⟩,⟨⟨(R (R Z780 u15 15) u48 48),(R Z4993 u15 15),(R (R Z780 u15 15) u48 48),(R (R Z780 u15 15) u48 48)⟩,⟨Z1724,Z6768,Z1724,Z1724⟩,⟨(R u117 Z2749 117),(R Z7473 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3875⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4310,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u86 Z1127 86),Z5338,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2000,Z7038,Z2000,Z2000⟩,⟨(R Z3073 u64 64),(R Z7726 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z351 4),Z4692,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1325,Z5678,Z1325,Z1325⟩,⟨Z2198,(R (R Z7169 u46 46) u64 64),Z2198,Z2198⟩,Z3417⟩,⟨⟨(R u68 Z589 68),(R Z4870 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1513 32),(R Z6345 u64 64),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7358 u46 46),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3692⟩,⟨⟨Z888,(R (R Z5025 u15 15) u120 120),Z888,Z888⟩,⟨(R u115 Z1799 115),(R Z6792 u64 64),(R u115 Z1799 115),(R u115 Z1799 115)⟩,⟨Z2806,(R Z7518 u46 46),Z2806,Z2806⟩,(R (R Z3975 u15 15) u78 78)⟩⟩,⟨⟨⟨Z175,Z4478,Z175,Z175⟩,⟨Z1163,(R (R Z5393 u109 109) u120 120),Z1163,Z1163⟩,⟨Z2033,(R Z7067 u64 64),Z2033,Z2033⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7768 u64 64),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4747 u15 15) u78 78) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u27 Z1363 27),Z5723,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2242,Z7200,Z2242,Z2242⟩,Z3475⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z4900 u78 78) u120 120),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u27 Z1566 27),(R Z6588 u46 46),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u115 Z2649 115),Z7401,(R u115 Z2649 115),(R u115 Z2649 115)⟩,Z3756⟩,⟨⟨(R u4 Z980 4),(R (R Z5055 u15 15) u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1848 68),(R Z6852 u46 46),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2883 u64 64),(R Z7601 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R (R Z4036 u78 78) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26578 ok26578)
