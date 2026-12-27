import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s31423 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3482023) (lf 90117) (lf 90117)) (node (lf 125905692565667) (lf 15435874358) (lf 125905692565667) (lf 125905692565667)) (node (lf 127008023044291) (lf 6493920523659648335884) (lf 127008023044291) (lf 127008023044291)) (node (lf 7315693613) (lf 7305739403486046912544) (lf 7315693613) (lf 7315693613))) (node (node (lf 1384601) (lf 138547525812278) (lf 1384601) (lf 1384601)) (node (lf 103915460059301) (lf 125359358771296) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027382927) (lf 846759202847375374) (lf 14027382927) (lf 14027382927)) (node (lf 138554908639412) (lf 972880885416919088) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 7674638256168252850316) (lf 117653516222492) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1482805) (lf 1022424877619511318) (lf 1482805) (lf 1482805)) (node (lf 53332287348761) (lf 846766899831537684) (lf 53332287348761) (lf 53332287348761)) (lf 3244303)) (node (node (lf 50031738707979) (lf 11677384750) (lf 50031738707979) (lf 50031738707979)) (node (lf 69823216705583) (lf 103365904982064) (lf 69823216705583) (lf 69823216705583)) (node (lf 827491) (lf 7674701301061115166742) (lf 827491) (lf 827491)) (lf 3227973))) (node (node (node (lf 1204359) (lf 3539325) (lf 1204359) (lf 1204359)) (node (lf 96218610196643) (lf 9371927876426256826426) (lf 96218610196643) (lf 96218610196643)) (node (lf 14564270279) (lf 7674539165976971395084) (lf 14564270279) (lf 14564270279)) (node (lf 7449927727) (lf 990896382364074016) (lf 7449927727) (lf 7449927727))) (node (node (lf 7453250302387237781643) (lf 138547525812308) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707709976289488486540) (lf 1022407284762116108) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15101206733) (lf 846767998940528654) (lf 15101206733) (lf 15101206733)) (node (lf 2072827) (lf 7674701319752812838968) (lf 2072827) (lf 2072827))) (node (node (lf 1220629) (lf 16912449564) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424645268) (lf 1022424877887946778) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 52232909840411) (lf 936852086518841364) (lf 52232909840411) (lf 52232909840411)) (lf 3391773)) (node (node (lf 12819112091) (lf 123156980039726) (lf 12819112091) (lf 12819112091)) (node (lf 1564857) (lf 124809335210040) (lf 1564857) (lf 1564857)) (node (lf 9003074083391570215076) (lf 846766900234190874) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3244369))) (node (node (node (lf 1351813) (lf 139647037456412) (lf 1351813) (lf 1351813)) (node (lf 401449) (lf 126457528238156) (lf 401449) (lf 401449)) (node (lf 1663115) (lf 7010555458514021908492) (lf 1663115) (lf 1663115)) (node (lf 974947) (lf 990893084097576996) (lf 974947) (lf 974947))) (node (node (lf 1171471) (lf 15301640199) (lf 1171471) (lf 1171471)) (node (lf 131403519221903) (lf 1022413881966198798) (lf 131403519221903) (lf 131403519221903)) (node (lf 981902380672499858) (lf 855762000834707470) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 14093884496544902529118) (lf 120960776110168) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10256777044238822162438) (lf 11543167020) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12416622745) (lf 1022421579755667488) (lf 12416622745) (lf 12416622745)) (node (lf 139103322218701) (lf 6493974572352735019030) (lf 139103322218701) (lf 139103322218701)) (lf 3260711)) (node (node (lf 53328528777233) (lf 8043744285419708792884) (lf 53328528777233) (lf 53328528777233)) (node (lf 13624713411) (lf 15235252318) (lf 13624713411) (lf 13624713411)) (node (lf 909421) (lf 990899680496353306) (lf 909421) (lf 909421)) (lf 3359067))) (node (node (node (lf 598033) (lf 11677319173) (lf 598033) (lf 598033)) (node (lf 11611234443) (lf 8412724221582542372950) (lf 11611234443) (lf 11611234443)) (node (lf 114912724033677) (lf 990900779068473356) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056419) (lf 936852087726800934) (lf 2056419) (lf 2056419))) (node (node (lf 2214731789) (lf 1144008871808172060) (lf 2214731789) (lf 2214731789)) (node (lf 11879686313) (lf 103364025933844) (lf 11879686313) (lf 11879686313)) (node (lf 119311441748167) (lf 7010456383720266088468) (lf 119311441748167) (lf 119311441748167)) (lf 3449251)) (node (node (lf 10268893333) (lf 123156845821996) (lf 10268893333) (lf 10268893333)) (node (lf 9224218816401005428890) (lf 1022431475628900388) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332287299617) (lf 747680007824130070) (lf 53332287299617) (lf 53332287299617)) (lf 3178809)) (node (node (lf 11476983971) (lf 963882476215304246) (lf 11476983971) (lf 11476983971)) (node (lf 8412634141899923931268) (lf 124809066037336) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1958115) (lf 846768000148488224) (lf 1958115) (lf 1958115)) (lf 3408231)))) (node (node (node (node (lf 155655) (lf 3424627) (lf 155655) (lf 155655)) (node (lf 125906229502117) (lf 7896125300132025040954) (lf 125906229502117) (lf 125906229502117)) (node (lf 4899528773) (lf 7231790286609372577804) (lf 4899528773) (lf 4899528773)) (node (lf 16980484325) (lf 828750298675085344) (lf 16980484325) (lf 16980484325))) (node (node (lf 1138699) (lf 12483338298) (lf 1138699) (lf 1138699)) (node (lf 97318390243469) (lf 126459138850916) (lf 97318390243469) (lf 97318390243469)) (node (lf 130855844004038) (lf 6493974567954688507918) (lf 130855844004038) (lf 130855844004038)) (node (lf 8523800631) (lf 990896383437815856) (lf 8523800631) (lf 8523800631))) (node (node (lf 3422724115) (lf 981902372551442460) (lf 3422724115) (lf 3422724115)) (node (lf 101716973740197) (lf 124809334931478) (lf 101716973740197) (lf 101716973740197)) (node (lf 12691792317210438467608) (lf 7010510426915794632724) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3178773)) (node (node (lf 14698111115) (lf 8264979110216524578862) (lf 14698111115) (lf 14698111115)) (node (lf 1564859) (lf 1022424879364341808) (lf 1564859) (lf 1564859)) (node (lf 1876195) (lf 990900779739562006) (lf 1876195) (lf 1876195)) (lf 3162439))) (node (node (node (lf 1335435) (lf 3441023) (lf 1335435) (lf 1335435)) (node (lf 1035920284480454790) (lf 125356808634426) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 972891882211819716) (lf 6789122472035066576908) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 16040911023) (lf 990899680899006496) (lf 16040911023) (lf 16040911023))) (node (node (lf 42333143965709) (lf 1035945571099918422) (lf 42333143965709) (lf 42333143965709)) (node (lf 34637904994343) (lf 103363489062924) (lf 34637904994343) (lf 34637904994343)) (node (lf 123709085556937) (lf 990883187016384526) (lf 123709085556937) (lf 123709085556937)) (node (lf 2072701) (lf 990906279579484216) (lf 2072701) (lf 2072701))) (node (node (lf 83418980732527781374738436) (lf 6862972516317008347180) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 65425170178103) (lf 1022435873004388378) (lf 65425170178103) (lf 65425170178103)) (node (lf 12765696389844702937114) (lf 7674701299961603538964) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3244321)) (node (node (lf 10403111055) (lf 9298194936729743179822) (lf 10403111055) (lf 10403111055)) (node (lf 12685090977) (lf 107764756799556) (lf 12685090977) (lf 12685090977)) (node (lf 131407143297191) (lf 846773497304055834) (lf 131407143297191) (lf 131407143297191)) (lf 3424597))) (node (node (node (lf 319495) (lf 11543814188) (lf 319495) (lf 319495)) (node (lf 12416524455) (lf 1144031961552699476) (lf 12416524455) (lf 12416524455)) (node (lf 44535388872717) (lf 990893082486964236) (lf 44535388872717) (lf 44535388872717)) (node (lf 811059) (lf 972880884611612708) (lf 811059) (lf 811059))) (node (node (lf 1215997189164187654) (lf 16912449541) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 8781505959783715651750) (lf 1022425976594284558) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12544308436063486623812) (lf 5903633724897170210836) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 115457101795695841518534718) (lf 990900782826569796) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 963853893275631750) (lf 102266124582956) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11585104751532957909034) (lf 1022431475360464928) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 138553297944780) (lf 7231844335302459260950) (lf 138553297944780) (lf 138553297944780)) (lf 3457325)) (node (node (lf 10625756950164750401552) (lf 8265123228703135580212) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 8338874188302428700867) (lf 1022431477776384068) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 909411) (lf 990910675612794906) (lf 909411) (lf 909411)) (lf 3490139))) (node (node (node (lf 79791760605869320014184452) (lf 1144009971924451374) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550758563) (lf 126458199326806) (lf 12550758563) (lf 12550758563)) (node (lf 121509793800333) (lf 120955675066380) (lf 121509793800333) (lf 121509793800333)) (node (lf 1728691) (lf 7674701309857208188966) (lf 1728691) (lf 1728691))) (node (node (lf 5436088337) (lf 1035926877187244060) (lf 5436088337) (lf 5436088337)) (node (lf 3691421747) (lf 1022431474555158548) (lf 3691421747) (lf 3691421747)) (node (lf 135804250415255) (lf 6125039689778361270292) (lf 135804250415255) (lf 135804250415255)) (lf 3178761)) (node (node (lf 10805780629) (lf 138550008840236) (lf 10805780629) (lf 10805780629)) (node (lf 16980091067) (lf 1022413883576811558) (lf 16980091067) (lf 16980091067)) (node (lf 1585320401054597152) (lf 7231952421693516349462) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3359035)) (node (node (lf 1351717) (lf 139646433132598) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 6124958620587021942796) (lf 1630279) (lf 1630279)) (node (lf 1859787) (lf 990883188224344096) (lf 1859787) (lf 1859787)) (lf 3228009)))) (node (node (node (node (lf 286739) (lf 3187075) (lf 286739) (lf 286739)) (node (lf 8412526040113556504708) (lf 1144016568389894202) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436416069) (lf 846759202713157644) (lf 5436416069) (lf 5436416069)) (node (lf 16980484269) (lf 936852087324147744) (lf 16980484269) (lf 16980484269))) (node (node (lf 9597722763) (lf 13690830853) (lf 9597722763) (lf 9597722763)) (node (lf 130304007577741) (lf 139653412798566) (lf 130304007577741) (lf 130304007577741)) (node (lf 130855843971214) (lf 7674566188674247294990) (lf 130855843971214) (lf 130855843971214)) (node (lf 17114783975) (lf 936845485825196080) (lf 17114783975) (lf 17114783975))) (node (node (lf 12013707411) (lf 1144031961552699420) (lf 12013707411) (lf 12013707411)) (node (lf 101716973625493) (lf 1022405086678351898) (lf 101716973625493) (lf 101716973625493)) (node (lf 123159866687688) (lf 7674638249566820237332) (lf 123159866687688) (lf 123159866687688)) (lf 3293461)) (node (node (lf 18143888236557) (lf 11677630510) (lf 18143888236557) (lf 18143888236557)) (node (lf 2089151) (lf 124809335144496) (lf 2089151) (lf 2089151)) (node (lf 1876069) (lf 936831192174034966) (lf 1876069) (lf 1876069)) (lf 3293511))) (node (node (node (lf 1597603) (lf 95666437472284) (lf 1597603) (lf 1597603)) (node (lf 2751782949) (lf 9372080998813587701818) (lf 2751782949) (lf 2751782949)) (node (lf 5167996939) (lf 990879888347234316) (lf 5167996939) (lf 5167996939)) (node (lf 909393) (lf 7969930276531855818784) (lf 909393) (lf 909393))) (node (node (lf 81000834017446539126980612) (lf 1135024762902249558) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 91277957943850287122169894) (lf 1022425976460066828) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6107603027) (lf 990888684574605326) (lf 6107603027) (lf 6107603027)) (node (lf 1711436586065756268) (lf 936853188714823742) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 810731505810817156) (lf 7527082324569524437036) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93696104730989123407855654) (lf 1022407286104293408) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1126020867820241098) (lf 990900779605344276) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3178789)) (node (node (lf 855771900466610318) (lf 12080037940) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1548449) (lf 114361826566224) (lf 1548449) (lf 1548449)) (node (lf 1071983720075411622) (lf 7674674281662374150170) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3424599))) (node (node (node (lf 1368199) (lf 95661135872005) (lf 1368199) (lf 1368199)) (node (lf 828759099802173604) (lf 15033172052) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 12249124496039062568972) (lf 972880883000999948) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2056437) (lf 6789194543922755797030) (lf 2056437) (lf 2056437))) (node (node (lf 1171595) (lf 17046741118) (lf 1171595) (lf 1171595)) (node (lf 8781505959233624260750) (lf 124804099981326) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12544308436063486509076) (lf 7231799298206673846292) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2089185) (lf 120960775340120) (lf 2089185) (lf 2089185))) (node (node (lf 3825410071) (lf 9371864818334892130348) (lf 3825410071) (lf 3825410071)) (node (lf 94905178124557991190806554) (lf 124805307940896) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 69825498701911) (lf 990879889018322966) (lf 69825498701911) (lf 69825498701911)) (lf 3244337)) (node (node (lf 15100813457) (lf 9371954894725486215220) (lf 15100813457) (lf 15100813457)) (node (lf 97926090784102505085681668) (lf 1022431477910601798) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 811051) (lf 6789140497428692369440) (lf 811051) (lf 811051)) (lf 3277151))) (node (node (node (lf 1646727) (lf 1144013270459334708) (lf 1646727) (lf 1646727)) (node (lf 26941055131661) (lf 8412724223781565628506) (lf 26941055131661) (lf 26941055131661)) (node (lf 8117504253868195217548) (lf 6789068429939049660430) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389566549) (lf 936839988267057190) (lf 8389566549) (lf 8389566549))) (node (node (lf 11879456911) (lf 117653515976732) (lf 11879456911) (lf 11879456911)) (node (lf 3959840803) (lf 1022401787874983958) (lf 3959840803) (lf 3959840803)) (node (lf 972895731106496662) (lf 7010483405318030360596) (lf 972895731106496662) (lf 972895731106496662)) (lf 3293449)) (node (node (lf 14563942553) (lf 7896017207143898185774) (lf 14563942553) (lf 14563942553)) (node (lf 12685058221) (lf 1022421580158320678) (lf 12685058221) (lf 12685058221)) (node (lf 15101305041) (lf 990893083158052886) (lf 15101305041) (lf 15101305041)) (lf 3506491)) (node (node (lf 88255274378863047984037892) (lf 1135024762163740726) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12027736550504451858438) (lf 7010402336126691033100) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 9224444023323630321834) (lf 7010555469509138186272) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3391851)))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 1138821) (lf 1138821)) (node (lf 56628540203047) (lf 9371909862027747311674) (lf 56628540203047) (lf 56628540203047)) (node (lf 663625) (lf 6493947545257412608012) (lf 663625) (lf 663625)) (node (lf 909415) (lf 7231979448788838760480) (lf 909415) (lf 909415))) (node (node (lf 10403045515) (lf 125353251864660) (lf 10403045515) (lf 10403045515)) (node (lf 130304812884109) (lf 1022398488668962828) (lf 130304812884109) (lf 130304812884109)) (node (lf 5436448785) (lf 6125057700878335901710) (lf 5436448785) (lf 5436448785)) (node (lf 1024123) (lf 936852088934760504) (lf 1024123) (lf 1024123))) (node (node (lf 14161207443) (lf 15033171996) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759972) (lf 1022418280818081818) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1008925627905540248) (lf 7969822183543728963604) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3227927)) (node (node (lf 1279039888305635340) (lf 9298122879135705120814) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12819341473) (lf 1022424879901212728) (lf 12819341473) (lf 12819341473)) (node (lf 1099008066820260036) (lf 846764701210902554) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3457357))) (node (node (node (lf 303109) (lf 229381) (lf 303109) (lf 303109)) (node (lf 3288670245) (lf 117661435084876) (lf 3288670245) (lf 3288670245)) (node (lf 14698520779) (lf 7010510422517748121612) (lf 14698520779) (lf 14698520779)) (node (lf 974965) (lf 6789194542823244169252) (lf 974965) (lf 974965))) (node (node (lf 918813498284261508) (lf 15033491552) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 97318524510375) (lf 124803965763596) (lf 97318524510375) (lf 97318524510375)) (node (lf 14430134467) (lf 972880883135217678) (lf 14430134467) (lf 14430134467)) (node (lf 16980484285) (lf 107764756758596) (lf 16980484285) (lf 16980484285))) (node (node (lf 10256632912558071889926) (lf 9371756731943835041836) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 11511025036863824265240) (lf 1022418281220735008) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1126020317460381850) (lf 846761402407534614) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3309861)) (node (node (lf 104464343285902) (lf 112162266251316) (lf 104464343285902) (lf 104464343285902)) (node (lf 1450145) (lf 14765490275) (lf 1450145) (lf 1450145)) (node (lf 843817) (lf 972880883940524058) (lf 843817) (lf 843817)) (lf 3227993))) (node (node (node (lf 204805) (lf 918829990421299246) (lf 204805) (lf 204805)) (node (lf 3959808043) (lf 16912449620) (lf 3959808043) (lf 3959808043)) (node (lf 121509793849541) (lf 990896381021896716) (lf 121509793849541) (lf 121509793849541)) (node (lf 2056439) (lf 846777896155938854) (lf 2056439) (lf 2056439))) (node (node (lf 1140973581) (lf 783720896249823260) (lf 1140973581) (lf 1140973581)) (node (lf 11215841098488869093392) (lf 1130491477332590612) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48934106488855) (lf 6125012668180596998164) (lf 48934106488855) (lf 48934106488855)) (lf 3195139)) (node (node (lf 5972893717) (lf 117659287601196) (lf 5972893717) (lf 5972893717)) (node (lf 105015911276699) (lf 124807187562532) (lf 105015911276699) (lf 105015911276699)) (node (lf 1843297) (lf 7305658333195195957270) (lf 1843297) (lf 1843297)) (lf 3473717)) (node (node (lf 3422855203) (lf 139650057355316) (lf 3422855203) (lf 3422855203)) (node (lf 112713432342723) (lf 1022435876628267088) (lf 112713432342723) (lf 112713432342723)) (node (lf 1941731) (lf 7674584212968361459744) (lf 1941731) (lf 1941731)) (lf 3490145))) (node (node (node (lf 1646725) (lf 119855693643830) (lf 1646725) (lf 1646725)) (node (lf 11068532859376786292748) (lf 126458467762266) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 8707854109071898083468) (lf 7969660050658608447502) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7852433461) (lf 855787295105073200) (lf 7852433461) (lf 7852433461))) (node (node (lf 14026940557) (lf 139646432886812) (lf 14026940557) (lf 14026940557)) (node (lf 12148170899) (lf 1022413882503069718) (lf 12148170899) (lf 12148170899)) (node (lf 1108003719927611542) (lf 7969714097152671875092) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3260685)) (node (node (lf 50029725442067) (lf 963865983540707374) (lf 50029725442067) (lf 50029725442067)) (node (lf 1135011022429913260) (lf 1022435873809694758) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 123709622460577) (lf 936852086653059094) (lf 123709622460577) (lf 123709622460577)) (lf 3350935)) (node (node (lf 95119098552483) (lf 15033172022) (lf 95119098552483) (lf 95119098552483)) (node (lf 15503794375) (lf 5534689831825006821388) (lf 15503794375) (lf 15503794375)) (node (lf 893005) (lf 990888685782564896) (lf 893005) (lf 893005)) (lf 3285391))))) (node (node (node (node (node (lf 155653) (lf 3539313) (lf 155653) (lf 155653)) (node (lf 125906229436579) (lf 16912449590) (lf 125906229436579) (lf 125906229436579)) (node (lf 15503909063) (lf 6789068428839538032652) (lf 15503909063) (lf 15503909063)) (node (lf 8389501005) (lf 7674674284960909033504) (lf 8389501005) (lf 8389501005))) (node (node (lf 1646745) (lf 102263507550266) (lf 1646745) (lf 1646745)) (node (lf 95119232770189) (lf 126458870415456) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040730767) (lf 675618015739559950) (lf 16040730767) (lf 16040730767)) (node (lf 2023543) (lf 120958896963632) (lf 2023543) (lf 2023543))) (node (node (lf 1204243) (lf 125351037141020) (lf 1204243) (lf 1204243)) (node (lf 31339638464533) (lf 1022425977131155478) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332287332377) (lf 7231862348601457147924) (lf 53332287332377) (lf 53332287332377)) (lf 3260687)) (node (node (lf 12550627475) (lf 1135002771930923054) (lf 12550627475) (lf 12550627475)) (node (lf 69823216672815) (lf 124807187660848) (lf 69823216672815) (lf 69823216672815)) (node (lf 843875) (lf 990896381692985366) (lf 843875) (lf 843875)) (lf 3260741))) (node (node (node (lf 1335431) (lf 3359103) (lf 1335431) (lf 1335431)) (node (lf 127005338427555) (lf 123157785346106) (lf 127005338427555) (lf 127005338427555)) (node (lf 14027399365) (lf 990876589812301836) (lf 14027399365) (lf 14027399365)) (node (lf 8523735087) (lf 7305793446681575456800) (lf 8523735087) (lf 8523735087))) (node (node (lf 1155085) (lf 139647037456468) (lf 1155085) (lf 1155085)) (node (lf 8707709974640019669132) (lf 1022408384273760268) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027432081) (lf 7231871352502177021966) (lf 14027432081) (lf 14027432081)) (node (lf 2089211) (lf 990896383974686776) (lf 2089211) (lf 2089211))) (node (node (lf 46731190542357) (lf 17046683676) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772796951) (lf 1022425977399590938) (lf 31339772796951) (lf 31339772796951)) (node (lf 50033349713947) (lf 972880883537870868) (lf 50033349713947) (lf 50033349713947)) (lf 3490077)) (node (node (lf 10805764239) (lf 9371954891426951331886) (lf 10805764239) (lf 10805764239)) (node (lf 1564849) (lf 138003474743352) (lf 1564849) (lf 1564849)) (node (lf 1892455) (lf 990882088310046746) (lf 1892455) (lf 1892455)) (lf 3260753))) (node (node (node (lf 1613957) (lf 783720902088310828) (lf 1613957) (lf 1613957)) (node (lf 466985) (lf 138552156323916) (lf 466985) (lf 466985)) (node (lf 14698504387) (lf 7674638245168773726220) (lf 14698504387) (lf 14698504387)) (node (lf 974931) (lf 855787294299766820) (lf 974931) (lf 974931))) (node (node (lf 1215980696489771014) (lf 15435874309) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 105015105872015) (lf 103363623280654) (lf 105015105872015) (lf 105015105872015)) (node (lf 48933972369429) (lf 7305793436785970806798) (lf 48933972369429) (lf 48933972369429)) (node (lf 14093884496544902529086) (lf 118759873036376) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 118207768879251) (lf 1135001672419295276) (lf 118207768879251) (lf 118207768879251)) (node (lf 101716906541208) (lf 1130507970812559392) (lf 101716906541208) (lf 101716906541208)) (node (lf 123160135155916) (lf 6789122477532624715798) (lf 123160135155916) (lf 123160135155916)) (lf 3309863)) (node (node (lf 1297054836503805968) (lf 8265105214304626065460) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 14161584323) (lf 1022424880303865918) (lf 14161584323) (lf 14161584323)) (node (lf 893027) (lf 7674737332057157451802) (lf 893027) (lf 893027)) (lf 3391835))) (node (node (node (lf 335897) (lf 11678031918) (lf 335897) (lf 335897)) (node (lf 11745452195) (lf 123159664394326) (lf 11745452195) (lf 11745452195)) (node (lf 121510062301325) (lf 7969930265536739541004) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056371) (lf 972880884745830438) (lf 2056371) (lf 2056371))) (node (node (lf 3288473613) (lf 11677319196) (lf 3288473613) (lf 3288473613)) (node (lf 11879686289) (lf 124807187431444) (lf 11879686289) (lf 11879686289)) (node (lf 119311441748119) (lf 7674539170375017906196) (lf 119311441748119) (lf 119311441748119)) (lf 3514795)) (node (node (lf 10805780631) (lf 125355869110316) (lf 10805780631) (lf 10805780631)) (node (lf 9224227823600260169882) (lf 1022435873675477028) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1585320401457315920) (lf 846773497035620374) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3227961)) (node (node (lf 12013854883) (lf 981896874993221686) (lf 12013854883) (lf 12013854883)) (node (lf 1026930679425286276) (lf 15235514462) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2056431) (lf 7010510433512864399392) (lf 2056431) (lf 2056431)) (lf 3457383)))) (node (node (node (node (lf 548871) (lf 3506547) (lf 548871) (lf 548871)) (node (lf 6641602578041397330052) (lf 112162668904506) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5436416071) (lf 7674512144379207122956) (lf 5436416071) (lf 5436416071)) (node (lf 15906676941) (lf 855787294031331360) (lf 15906676941) (lf 15906676941))) (node (node (lf 1006739467) (lf 12483354682) (lf 1006739467) (lf 1006739467)) (node (lf 130304007577765) (lf 138553766936676) (lf 130304007577765) (lf 130304007577765)) (node (lf 114362766901390) (lf 6789122473134578204686) (lf 114362766901390) (lf 114362766901390)) (node (lf 7986798679) (lf 855780692532379696) (lf 7986798679) (lf 7986798679))) (node (node (lf 1812127763) (lf 1008923970718318620) (lf 1812127763) (lf 1812127763)) (node (lf 101716973740181) (lf 138003474464790) (lf 101716973740181) (lf 101716973740181)) (node (lf 12691792317210304249880) (lf 990883187419037716) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3195157)) (node (node (lf 14698373275) (lf 102266258800686) (lf 14698373275) (lf 14698373275)) (node (lf 17114325179) (lf 1022425978875985968) (lf 17114325179) (lf 17114325179)) (node (lf 1892579) (lf 891795195900248086) (lf 1892579) (lf 1892579)) (lf 3211591))) (node (node (node (lf 1597579) (lf 3473791) (lf 1597579) (lf 1597579)) (node (lf 1035923583082487942) (lf 126456320278586) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1663051) (lf 846764700271378444) (lf 1663051) (lf 1663051)) (node (lf 2089199) (lf 882793494203629600) (lf 2089199) (lf 2089199))) (node (node (lf 42334217805837) (lf 14362001413) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941189316623) (lf 124807187365900) (lf 26941189316623) (lf 26941189316623)) (node (lf 1008921229187940496) (lf 846773496498749454) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1711436586065756268) (lf 936849883871707192) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 83418980840614172431630340) (lf 95669054717996) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772698647) (lf 124809334964250) (lf 31339772698647) (lf 31339772698647)) (node (lf 12765696388194831515674) (lf 990896381558767636) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3277089)) (node (node (lf 12819062935) (lf 138550143057966) (lf 12819062935) (lf 12819062935)) (node (lf 1548473) (lf 124807724630084) (lf 1548473) (lf 1548473)) (node (lf 135805189808295) (lf 7010555466210603302938) (lf 135805189808295) (lf 135805189808295)) (lf 3473749))) (node (node (node (lf 581639) (lf 11543085063) (lf 581639) (lf 581639)) (node (lf 11879653541) (lf 14630469716) (lf 11879653541) (lf 11879653541)) (node (lf 12249124497688531386436) (lf 855787292689154060) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 679987) (lf 120958896865316) (lf 679987) (lf 679987))) (node (node (lf 96216999387275) (lf 16912523388) (lf 96216999387275) (lf 96216999387275)) (node (lf 8781442908838841073806) (lf 1022431474152505358) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12544182333624451366932) (lf 6493929535256949604372) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1148555360443678910) (lf 7969930296323065118788) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1253401) (lf 9371783753541599313964) (lf 1253401) (lf 1253401)) (node (lf 11585104751532957909018) (lf 1022435873407041568) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 138553499295948) (lf 7305631311597431685142) (lf 138553499295948) (lf 138553499295948)) (lf 3522861)) (node (node (lf 1319065) (lf 119858847760436) (lf 1319065) (lf 1319065)) (node (lf 1613893) (lf 1022435875822960708) (lf 1613893) (lf 1613893)) (node (lf 909387) (lf 120956614590490) (lf 909387) (lf 909387)) (lf 3539291))) (node (node (node (lf 1187975) (lf 98964972421172) (lf 1187975) (lf 1187975)) (node (lf 12550758539) (lf 9298194958719975735382) (lf 12550758539) (lf 12550758539)) (node (lf 130305886822541) (lf 5903624714399380570126) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224480056518695862450) (lf 7969849215037097885734) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5436219409) (lf 12080021532) (lf 5436219409) (lf 5436219409)) (node (lf 3959857203) (lf 1130517865612050452) (lf 3959857203) (lf 3959857203)) (node (lf 118211661586583) (lf 6493974571253223391252) (lf 118211661586583) (lf 118211661586583)) (lf 3211529)) (node (node (lf 12416393365) (lf 139649520484396) (lf 12416393365) (lf 12416393365)) (node (lf 103916399665325) (lf 1022418281623388198) (lf 103916399665325) (lf 103916399665325)) (node (lf 123709890961617) (lf 7305739397988488773654) (lf 123709890961617) (lf 123709890961617)) (lf 3391803)) (node (node (lf 55528357437477) (lf 981902372551442486) (lf 55528357437477) (lf 55528357437477)) (node (lf 12027664485213765386246) (lf 6493893502061884063756) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1859755) (lf 747685505382268960) (lf 1859755) (lf 1859755)) (lf 3260777)))) (node (node (node (node (lf 548883) (lf 3219847) (lf 548883) (lf 548883)) (node (lf 8412526040113757855876) (lf 8043744288718243676218) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5973286981) (lf 7674521151578461880332) (lf 5973286981) (lf 5973286981)) (node (lf 15906480301) (lf 972880884343177248) (lf 15906480301) (lf 15906480301))) (node (node (lf 10403029131) (lf 13691297868) (lf 10403029131) (lf 10403029131)) (node (lf 103915460010125) (lf 139654889193596) (lf 103915460010125) (lf 103915460010125)) (node (lf 130855441318030) (lf 7969714093854136991758) (lf 130855441318030) (lf 130855441318030)) (node (lf 17114783959) (lf 990910677089189936) (lf 17114783959) (lf 17114783959))) (node (node (lf 14161191059) (lf 1008926169741606940) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025301) (lf 1022407285701640218) (lf 134702591025301) (lf 134702591025301)) (node (lf 1008925627905540248) (lf 990888684977258516) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3326229)) (node (node (lf 15944730714125) (lf 1144009971320127534) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819325103) (lf 103366441852984) (lf 12819325103) (lf 12819325103)) (node (lf 6778560549) (lf 6125039693076896153626) (lf 6778560549) (lf 6778560549)) (lf 3342663))) (node (node (node (lf 7158066364012550996100) (lf 95666571690012) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288670247) (lf 13690896460) (lf 3288670247) (lf 3288670247)) (node (lf 6107521091) (lf 6493992581253686394892) (lf 6107521091) (lf 6107521091)) (node (lf 7449747505) (lf 990906277968871456) (lf 7449747505) (lf 7449747505))) (node (node (lf 81000834017453136398098436) (lf 14630469637) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 91277957880799342247591950) (lf 1022431474018287628) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 6107619411) (lf 855787292823371790) (lf 6107619411) (lf 6107619411)) (node (lf 16980549853) (lf 972881985733853246) (lf 16980549853) (lf 16980549853))) (node (node (lf 98966046916740) (lf 8043591158634331406380) (lf 98966046916740) (lf 98966046916740)) (node (lf 93696104730988573316399126) (lf 1130493677161185312) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1126020867820241050) (lf 990906277163565076) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3195173)) (node (node (lf 87971266216078) (lf 7896044232040197341236) (lf 87971266216078) (lf 87971266216078)) (node (lf 12416589985) (lf 124808529936464) (lf 12416589985) (lf 12416589985)) (node (lf 9076870067985174806694) (lf 990893083426488346) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3490135))) (node (node (node (lf 1630343) (lf 95666437537838) (lf 1630343) (lf 1630343)) (node (lf 1400875) (lf 1144037459110920276) (lf 1400875) (lf 1400875)) (node (lf 12249124497688531337228) (lf 120958896668684) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2007267) (lf 846773498109362214) (lf 2007267) (lf 2007267))) (node (node (lf 11745222795) (lf 17046683655) (lf 11745222795) (lf 11745222795)) (node (lf 1450033) (lf 1022399588717477908) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 7674521155976508391444) (lf 1761367) (lf 1761367)) (lf 2072801)) (node (node (lf 5972893719) (lf 11543412780) (lf 5972893719) (lf 5972893719)) (node (lf 105016045559963) (lf 1022408385884373028) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825364451415) (lf 720658410059857942) (lf 69825364451415) (lf 69825364451415)) (lf 3260721)) (node (node (lf 1335331) (lf 125356405981236) (lf 1335331) (lf 1335331)) (node (lf 97926681079912863791333380) (lf 1022435875957178438) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 614443) (lf 846766900636844064) (lf 614443) (lf 614443)) (lf 3318163))) (node (node (node (lf 1187973) (lf 102263507337270) (lf 1187973) (lf 1187973)) (node (lf 24741897609229) (lf 123159932829786) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707800064226900869260) (lf 846758103335731214) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389566517) (lf 846777896827027504) (lf 8389566517) (lf 8389566517))) (node (node (lf 14026940559) (lf 119852807667740) (lf 14026940559) (lf 14026940559)) (node (lf 3959840787) (lf 1022405086409916438) (lf 3959840787) (lf 3959840787)) (node (lf 1108004270019068054) (lf 7231844334202947633172) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3326217)) (node (node (lf 14564139161) (lf 8412526041208705155118) (lf 14564139161) (lf 14564139161)) (node (lf 16980091061) (lf 1022424878693253158) (lf 16980091061) (lf 16980091061)) (node (lf 123709890896033) (lf 855787293360242710) (lf 123709890896033) (lf 123709890896033)) (lf 3522875)) (node (node (lf 88255274414891845003001860) (lf 1144031961552699446) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12027736550504384708614) (lf 7674485122781442850828) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1941613) (lf 7231916398394055458848) (lf 1941613) (lf 1941613)) (lf 3457387)))) (node (node (node (node (lf 1204357) (lf 3441021) (lf 1204357) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 8265123232001670463546) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 729161) (lf 6789095450437302304780) (lf 729161) (lf 729161)) (node (lf 1040495) (lf 7305766425083811184672) (lf 1040495) (lf 1040495))) (node (node (lf 13624270987) (lf 688133) (lf 13624270987) (lf 13624270987)) (node (lf 6936768500368374268044) (lf 1022399588180606988) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6510223377) (lf 846766899428884494) (lf 6510223377) (lf 6510223377)) (node (lf 1040507) (lf 972880885953790008) (lf 1040507) (lf 1040507))) (node (node (lf 12013756563) (lf 1144037459110920220) (lf 12013756563) (lf 12013756563)) (node (lf 9002857885867424759956) (lf 103364428587034) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123159866572952) (lf 990893083023835156) (lf 123159866572952) (lf 123159866572952)) (lf 3277079)) (node (node (lf 1279038238836817932) (lf 9371909855430677545006) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1564861) (lf 1022425979412856888) (lf 1564861) (lf 1564861)) (node (lf 1099008066820260004) (lf 7010483408616565243930) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3490125))) (node (node (node (lf 565253) (lf 1089564) (lf 565253) (lf 565253)) (node (lf 3825541157) (lf 119860458373196) (lf 3825541157) (lf 3825541157)) (node (lf 13758980235) (lf 990883186882166796) (lf 13758980235) (lf 13758980235)) (node (lf 958563) (lf 846773497975144484) (lf 958563) (lf 958563))) (node (node (lf 7527046280383705464964) (lf 1035953267547095140) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318524510351) (lf 1022398488803180558) (lf 97318524510351) (lf 97318524510351)) (node (lf 14430134419) (lf 120958896685070) (lf 14430134419) (lf 14430134419)) (node (lf 16980353213) (lf 972891881338503248) (lf 16980353213) (lf 16980353213))) (node (node (lf 10256777027746147745798) (lf 837764092583657516) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1405154423445192728) (lf 1130504672277626912) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 123709890977997) (lf 7674539171474529533974) (lf 123709890977997) (lf 123709890977997)) (lf 3326245)) (node (node (lf 104463940632718) (lf 9371864822732938641460) (lf 104463940632718) (lf 104463940632718)) (node (lf 855787295642878112) (lf 15235514556) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 827465) (lf 120958896783386) (lf 827465) (lf 827465)) (lf 3277145))) (node (node (node (lf 598021) (lf 95666437783598) (lf 598021) (lf 598021)) (node (lf 11745468587) (lf 17046683732) (lf 11745468587) (lf 11745468587)) (node (lf 112713566560397) (lf 882782499087351820) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023651) (lf 7674674288259443916838) (lf 2023651) (lf 2023651))) (node (node (lf 2214731791) (lf 94561624227868) (lf 2214731791) (lf 2214731791)) (node (lf 11879702701) (lf 1022407285298987028) (lf 11879702701) (lf 11879702701)) (node (lf 52232641372183) (lf 6493947549655459119124) (lf 52232641372183) (lf 52232641372183)) (lf 3227907)) (node (node (lf 3825475609) (lf 9298122878036193493036) (lf 3825475609) (lf 3825475609)) (node (lf 9224227824150620029098) (lf 1022421580024102948) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332690018385) (lf 7674593214670058078230) (lf 53332690018385) (lf 53332690018385)) (lf 3522869)) (node (node (lf 11208532131) (lf 963872580610506806) (lf 11208532131) (lf 11208532131)) (node (lf 125907840311491) (lf 124809335406672) (lf 125907840311491) (lf 125907840311491)) (node (lf 2056429) (lf 990882088712699936) (lf 2056429) (lf 2056429)) (lf 3514795))) (node (node (node (lf 1253521) (lf 125353251864630) (lf 1253521) (lf 1253521)) (node (lf 11068532857727317475340) (lf 9371981937213971415130) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14027415751) (lf 990873291411587086) (lf 14027415751) (lf 14027415751)) (node (lf 16980549861) (lf 882808892869345328) (lf 16980549861) (lf 16980549861))) (node (node (lf 11879587985) (lf 12482723868) (lf 11879587985) (lf 11879587985)) (node (lf 12550824099) (lf 1022418280549646358) (lf 12550824099) (lf 12550824099)) (node (lf 1777753) (lf 990879888884105236) (lf 1777753) (lf 1777753)) (lf 3326221)) (node (node (lf 50029725442059) (lf 981880382318624814) (lf 50029725442059) (lf 50029725442059)) (node (lf 1564735) (lf 124809335062566) (lf 1564735) (lf 1564735)) (node (lf 15101272225) (lf 972880883672088598) (lf 15101272225) (lf 15101272225)) (lf 3547567)) (node (node (lf 99517145063587) (lf 1144037459110920246) (lf 99517145063587) (lf 99517145063587)) (node (lf 127008023060679) (lf 5903624713299868942348) (lf 127008023060679) (lf 127008023060679)) (node (lf 892973) (lf 792721501656055840) (lf 892973) (lf 892973)) (lf 3375473))))) (node (node (node (node (node (lf 548869) (lf 3359091) (lf 548869) (lf 548869)) (node (lf 99517413531813) (lf 17046683702) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486466154191170060422) (lf 846758103201513484) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8389500973) (lf 7969822190140798730272) (lf 8389500973) (lf 8389500973))) (node (node (lf 1646761) (lf 963872583899070522) (lf 1646761) (lf 1646761)) (node (lf 103915460059277) (lf 138553498501216) (lf 103915460059277) (lf 103915460059277)) (node (lf 13624729743) (lf 6051252710184853962766) (lf 13624729743) (lf 13624729743)) (node (lf 8523800679) (lf 103365904941104) (lf 8523800679) (lf 8523800679))) (node (node (lf 1543675923) (lf 688156) (lf 1543675923) (lf 1543675923)) (node (lf 11363716797751741530148) (lf 1022431474689376278) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 103971162662587912732344344) (lf 990882087907393556) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3293455)) (node (node (lf 14698111123) (lf 1144009971319881774) (lf 14698111123) (lf 14698111123)) (node (lf 1432179320012849198) (lf 103365905178672) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 811075) (lf 855766398881218582) (lf 811075) (lf 811075)) (lf 3293509))) (node (node (node (lf 1597575) (lf 3383707) (lf 1597575) (lf 1597575)) (node (lf 783718705347707014) (lf 9371954898024021098554) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14564270277) (lf 6125039685380314759180) (lf 14564270277) (lf 14564270277)) (node (lf 17114718439) (lf 7674728328156437577760) (lf 17114718439) (lf 17114718439))) (node (node (lf 42332338626571) (lf 1008923970718318597) (lf 42332338626571) (lf 42332338626571)) (node (lf 8707709976289488437388) (lf 1022413881831981068) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15101206729) (lf 7305658328797149446158) (lf 15101206729) (lf 15101206729)) (node (lf 2056411) (lf 855785090578890808) (lf 2056411) (lf 2056411))) (node (node (lf 46732801187861) (lf 6641611587432091074604) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638441930791) (lf 1022431474957811738) (lf 34638441930791) (lf 34638441930791)) (node (lf 12765696389844703002698) (lf 120958896734228) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3178785)) (node (node (lf 12819112087) (lf 125356003328046) (lf 12819112087) (lf 12819112087)) (node (lf 1564833) (lf 124806918553656) (lf 1564833) (lf 1564833)) (node (lf 6912794663) (lf 7010510430214329516058) (lf 6912794663) (lf 6912794663)) (lf 3342673))) (node (node (node (lf 122887) (lf 94566925910060) (lf 122887) (lf 122887)) (node (lf 11342766245) (lf 139651667968076) (lf 11342766245) (lf 11342766245)) (node (lf 14698504331) (lf 990888684440387596) (lf 14698504331) (lf 14698504331)) (node (lf 974899) (lf 882808892064038948) (lf 974899) (lf 974899))) (node (node (lf 9961448974183116652550) (lf 15436128358) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 131403384938639) (lf 124807187382286) (lf 131403384938639) (lf 131403384938639)) (node (lf 48933972254741) (lf 990900779202691086) (lf 48933972254741) (lf 48933972254741)) (node (lf 14093884496544902398014) (lf 14765490270) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14429659287) (lf 1144008871808253996) (lf 14429659287) (lf 14429659287)) (node (lf 1531963) (lf 1022424878290599968) (lf 1531963) (lf 1531963)) (node (lf 138553499295962) (lf 846764700942467094) (lf 138553499295962) (lf 138553499295962)) (lf 3375405)) (node (node (lf 10625756950164750401552) (lf 117659824472116) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 13624729795) (lf 138003474792510) (lf 13624729795) (lf 13624729795)) (node (lf 893003) (lf 990900780007997466) (lf 893003) (lf 893003)) (lf 3440987))) (node (node (node (lf 598041) (lf 11678048302) (lf 598041) (lf 598041)) (node (lf 12550791339) (lf 8486529212276024311894) (lf 12550791339) (lf 12550791339)) (node (lf 130306155323533) (lf 990906276626694156) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859795) (lf 120958896881702) (lf 1859795) (lf 1859795))) (node (node (lf 5435957261) (lf 1144009971319816220) (lf 5435957261) (lf 5435957261)) (node (lf 797232803100295312) (lf 1022424877485293588) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 135804250415303) (lf 990876590349172756) (lf 135804250415303) (lf 135804250415303)) (lf 3547567)) (node (node (lf 12416393367) (lf 126455380754476) (lf 12416393367) (lf 12416393367)) (node (lf 12685107381) (lf 124809335046180) (lf 12685107381) (lf 12685107381)) (node (lf 1585320401457315872) (lf 792716004097916950) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3277113)) (node (node (lf 12013887651) (lf 13690830902) (lf 12013887651) (lf 12013887651)) (node (lf 1026932878448541828) (lf 5460875833932270125068) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1958091) (lf 7674593220167616217120) (lf 1958091) (lf 1958091)) (lf 3178857)))) (node (node (node (node (lf 155659) (lf 3252619) (lf 155659) (lf 155659)) (node (lf 8412490009117514285188) (lf 963872580610719802) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5973286983) (lf 990873291277369356) (lf 5973286983) (lf 5973286983)) (node (lf 15906676909) (lf 882808891795603488) (lf 15906676909) (lf 15906676909))) (node (node (lf 1812045835) (lf 1135009369739460666) (lf 1812045835) (lf 1812045835)) (node (lf 103915728511117) (lf 139653278580836) (lf 103915728511117) (lf 103915728511117)) (node (lf 1071971074081079438) (lf 846764700405596174) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 7986798647) (lf 7674737344151785357360) (lf 7986798647) (lf 7986798647))) (node (node (lf 10134659219) (lf 1035945568885194780) (lf 10134659219) (lf 10134659219)) (node (lf 99517816152213) (lf 124804636852246) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709622509769) (lf 846773496901402644) (lf 123709622509769) (lf 123709622509769)) (lf 3227925)) (node (node (lf 981886983751221386) (lf 112161863598126) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1564847) (lf 1022431476434206768) (lf 1564847) (lf 1564847)) (node (lf 1859779) (lf 7969930271034297679894) (lf 1859779) (lf 1859779)) (lf 3227975))) (node (node (node (lf 1335443) (lf 3506559) (lf 1335443) (lf 1335443)) (node (lf 1035923583015338118) (lf 138550948364346) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5167996995) (lf 7010483400919983849484) (lf 5167996995) (lf 5167996995)) (node (lf 17114718383) (lf 7674737335355692335136) (lf 17114718383) (lf 17114718383))) (node (node (lf 80999653353768227677749252) (lf 14362386518) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 34637904994319) (lf 1022421578413490188) (lf 34637904994319) (lf 34637904994319)) (node (lf 1728595) (lf 7674638246268285353998) (lf 1728595) (lf 1728595)) (node (lf 1711436586065756268) (lf 972878680890736696) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 810731505810817156) (lf 9371729710346070769708) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 65424767508503) (lf 138003474497562) (lf 65424767508503) (lf 65424767508503)) (node (lf 121510733439131) (lf 7969876226739257507860) (lf 121510733439131) (lf 121510733439131)) (lf 3293473)) (node (node (lf 12819062927) (lf 139649654702126) (lf 12819062927) (lf 12819062927)) (node (lf 12685025441) (lf 108864268427334) (lf 12685025441) (lf 12685025441)) (node (lf 1108016365720846534) (lf 990888685379911706) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3490133))) (node (node (node (lf 1171591) (lf 1144008872412823596) (lf 1171591) (lf 1171591)) (node (lf 12416524453) (lf 1135026961187029076) (lf 12416524453) (lf 12416524453)) (node (lf 12248998395249496195084) (lf 882808890453426188) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 111830139851395718072385586) (lf 103365099634724) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1187983) (lf 16912539772) (lf 1187983) (lf 1187983)) (node (lf 8781505959783715651726) (lf 1022435872199081998) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12544308436063486623764) (lf 6789077440436839301140) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 17114833121) (lf 990910679236673616) (lf 17114833121) (lf 17114833121))) (node (node (lf 1677910037) (lf 112161729380396) (lf 1677910037) (lf 1677910037)) (node (lf 11585104751532957843482) (lf 124809335013408) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 53332690034775) (lf 7674566193072293806102) (lf 53332690034775) (lf 53332690034775)) (lf 3457327)) (node (node (lf 1319057) (lf 9371927873127721943092) (lf 1319057) (lf 1319057)) (node (lf 46734412161093) (lf 124809335308356) (lf 46734412161093) (lf 46734412161093)) (node (lf 909355) (lf 6125057710773940551712) (lf 909355) (lf 909355)) (lf 3162463))) (node (node (node (lf 1253511) (lf 98964972666932) (lf 1253511) (lf 1253511)) (node (lf 6862972516324592599178) (lf 138552827412566) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130306960629901) (lf 6124985643284297842702) (lf 130306960629901) (lf 130306960629901)) (node (lf 2007157) (lf 990896382766727206) (lf 2007157) (lf 2007157))) (node (node (lf 9731956877) (lf 102258474139676) (lf 9731956877) (lf 9731956877)) (node (lf 3959873587) (lf 1022435872601735188) (lf 3959873587) (lf 3959873587)) (node (lf 135804116066455) (lf 6789122476433113088020) (lf 135804116066455) (lf 135804116066455)) (lf 3227913)) (node (node (lf 14563877013) (lf 810743594062610478) (lf 14563877013) (lf 14563877013)) (node (lf 139100906021045) (lf 103365233893414) (lf 139100906021045) (lf 139100906021045)) (node (lf 15101305049) (lf 7674674279463350894614) (lf 15101305049) (lf 15101305049)) (lf 3440955)) (node (node (lf 55528894341157) (lf 1035945568885194806) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027736542807803314182) (lf 6789041407241773760524) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 2056363) (lf 6789194540624220913696) (lf 2056363) (lf 2056363)) (lf 3309929)))) (node (node (node (node (lf 548899) (lf 3375485) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 8265105217603160948794) (lf 1368103) (lf 1368103)) (node (lf 598085) (lf 990874390789013516) (lf 598085) (lf 598085)) (node (lf 1135037413527748780) (lf 120958896832544) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 11476770955) (lf 13690830855) (lf 11476770955) (lf 11476770955)) (node (lf 130304812884133) (lf 16845865059) (lf 130304812884133) (lf 130304812884133)) (node (lf 1712209) (lf 990879888481452046) (lf 1712209) (lf 1712209)) (node (lf 16577781975) (lf 972874282844225584) (lf 16577781975) (lf 16577781975))) (node (node (lf 10403111059) (lf 14630469660) (lf 10403111059) (lf 10403111059)) (node (lf 103915996881045) (lf 1022408385213284378) (lf 103915996881045) (lf 103915996881045)) (node (lf 123159866687640) (lf 846777894947979284) (lf 123159866687640) (lf 123159866687640)) (lf 3162391)) (node (node (lf 18143888187405) (lf 8043744282121173909550) (lf 18143888187405) (lf 18143888187405)) (node (lf 140200551866543) (lf 124807187726392) (lf 140200551866543) (lf 140200551866543)) (node (lf 107598678076771388835266596) (lf 6493974574551758274586) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3375437))) (node (node (node (lf 106501) (lf 98959536390151) (lf 106501) (lf 106501)) (node (lf 3825541159) (lf 1144026463994544204) (lf 3825541159) (lf 3825541159)) (node (lf 1679563) (lf 6789140486433576091660) (lf 1679563) (lf 1679563)) (node (lf 663601) (lf 990910676015448096) (lf 663601) (lf 663601))) (node (node (lf 112711552835723) (lf 14630821978) (lf 112711552835723) (lf 112711552835723)) (node (lf 91277957943850287122169870) (lf 1022435872064864268) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5839151171) (lf 891816089842401294) (lf 5839151171) (lf 5839151171)) (node (lf 16980549821) (lf 120959031279678) (lf 16980549821) (lf 16980549821))) (node (node (lf 98966248267908) (lf 8264952087519248678956) (lf 98966248267908) (lf 98966248267908)) (node (lf 1515577) (lf 1022408385615937568) (lf 1515577) (lf 1515577)) (node (lf 1126020867820175514) (lf 990910675210141716) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3227941)) (node (node (lf 104464343318678) (lf 102266661453876) (lf 104464343318678) (lf 104464343318678)) (node (lf 1515697) (lf 118759873077336) (lf 1515697) (lf 1515697)) (node (lf 843877) (lf 855787293628678170) (lf 843877) (lf 843877)) (lf 3178841))) (node (node (node (lf 139271) (lf 95666571755566) (lf 139271) (lf 139271)) (node (lf 3154485291) (lf 15301640276) (lf 3154485291) (lf 3154485291)) (node (lf 121510062301387) (lf 103363489021964) (lf 121510062301387) (lf 121510062301387)) (node (lf 2007251) (lf 990888686185218086) (lf 2007251) (lf 2007251))) (node (node (lf 1433743) (lf 17046757502) (lf 1433743) (lf 1433743)) (node (lf 3288719405) (lf 1022401787740766228) (lf 3288719405) (lf 3288719405)) (node (lf 52232775721031) (lf 7969669061156398088212) (lf 52232775721031) (lf 52232775721031)) (lf 17047716064)) (node (node (lf 2214797333) (lf 1144008871808499756) (lf 2214797333) (lf 2214797333)) (node (lf 103916399648923) (lf 1022418281489170468) (lf 103916399648923) (lf 103916399648923)) (node (lf 1576312652513886294) (lf 7674584207470803320854) (lf 1576312652513886294) (lf 1576312652513886294)) (lf 3309873)) (node (node (lf 2617548835) (lf 126455917625396) (lf 2617548835) (lf 2617548835)) (node (lf 97926681115941660810297348) (lf 124809335324742) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 109412288176133264657432618) (lf 7010501426313609642016) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3375457))) (node (node (node (lf 1253509) (lf 112159112134710) (lf 1253509) (lf 1253509)) (node (lf 26941055082509) (lf 8486529214475047567450) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898132620) (lf 7010429358823966933006) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7852564565) (lf 7674674293757002055728) (lf 7852564565) (lf 7852564565))) (node (node (lf 10805715085) (lf 442396) (lf 10805715085) (lf 10805715085)) (node (lf 12550840499) (lf 1130491477466808342) (lf 12550840499) (lf 12550840499)) (node (lf 9076770979996205891734) (lf 7305631310497920057364) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3195149)) (node (node (lf 7969822190145161576596) (lf 98967723868206) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16980091053) (lf 1022425978204897318) (lf 16980091053) (lf 16980091053)) (node (lf 15101304993) (lf 882808891124514838) (lf 15101304993) (lf 15101304993)) (lf 3162431)) (node (node (lf 88255274414894044026257412) (lf 14630469686) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 118210990497987) (lf 7969633027961332547596) (lf 118210990497987) (lf 118210990497987)) (node (lf 893029) (lf 7674638256163890004000) (lf 893029) (lf 893029)) (lf 3506539)))) (node (node (node (node (lf 1335429) (lf 3473789) (lf 1335429) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 119859250413626) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490512069) (lf 846761401736445964) (lf 13490512069) (lf 13490512069)) (node (lf 909359) (lf 7674701306558673305632) (lf 909359) (lf 909359))) (node (node (lf 11476885643) (lf 1089620) (lf 11476885643) (lf 11476885643)) (node (lf 8707709976289488486564) (lf 1022401787203895308) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12396644407632368042000) (lf 7305649321597894688782) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1007707) (lf 120958897029176) (lf 1007707) (lf 1007707))) (node (node (lf 14161240211) (lf 15301640220) (lf 14161240211) (lf 14161240211)) (node (lf 9002839869819446395028) (lf 124807187480602) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1794139) (lf 855787293226024980) (lf 1794139) (lf 1794139)) (lf 3293463)) (node (node (lf 10805797015) (lf 119858445107246) (lf 10805797015) (lf 10805797015)) (node (lf 12819308721) (lf 1022431476971077688) (lf 12819308721) (lf 12819308721)) (node (lf 1062975421309026468) (lf 7674566195271317061658) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3178833))) (node (node (node (lf 1155205) (lf 229383) (lf 1155205) (lf 1155205)) (node (lf 335909) (lf 123158993305676) (lf 335909) (lf 335909)) (node (lf 1663171) (lf 6789194529629104635916) (lf 1663171) (lf 1663171)) (node (lf 958547) (lf 7674638258362913259556) (lf 958547) (lf 958547))) (node (node (lf 918828891447050372) (lf 15301640197) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105015240155303) (lf 1022405085873045518) (lf 105015240155303) (lf 105015240155303)) (node (lf 14698569923) (lf 103363623239694) (lf 14698569923) (lf 14698569923)) (node (lf 9335178535360133824700) (lf 120960239239248) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 84023517546404981246148614) (lf 963864884029079596) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1405154423310975000) (lf 103364831240224) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 139103322218715) (lf 990876590483390486) (lf 139103322218715) (lf 139103322218715)) (lf 3162407)) (node (node (lf 1318945) (lf 1026919677798547508) (lf 1318945) (lf 1318945)) (node (lf 4765294659) (lf 16846127292) (lf 4765294659) (lf 4765294659)) (node (lf 827433) (lf 103364428546074) (lf 827433) (lf 827433)) (lf 3293529))) (node (node (node (lf 204817) (lf 963865986829303854) (lf 204817) (lf 204817)) (node (lf 11611234467) (lf 119861129461846) (lf 11611234467) (lf 11611234467)) (node (lf 121509793849485) (lf 7674737324360576057356) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023635) (lf 990893084231794726) (lf 2023635) (lf 2023635))) (node (node (lf 3288473615) (lf 837764092583575580) (lf 3288473615) (lf 3288473615)) (node (lf 11879702697) (lf 1022408384810631188) (lf 11879702697) (lf 11879702697)) (node (lf 103367511432038939215151174) (lf 6789095454835348815892) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3326211)) (node (node (lf 5972959257) (lf 9371909854331165917228) (lf 5972959257) (lf 5972959257)) (node (lf 9224227824150620029082) (lf 1022424878559035428) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690018337) (lf 7969741119849947774998) (lf 53332690018337) (lf 53332690018337)) (lf 3424567)) (node (node (lf 11476967587) (lf 1008908577555300406) (lf 11476967587) (lf 11476967587)) (node (lf 125907840344261) (lf 124808529166416) (lf 125907840344261) (lf 125907840344261)) (node (lf 1941707) (lf 738678306127511584) (lf 1941707) (lf 1941707)) (lf 3424613))) (node (node (node (lf 1384593) (lf 1089590) (lf 1384593) (lf 1384593)) (node (lf 97318390292645) (lf 138553095848026) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027415695) (lf 5903633721598635327502) (lf 14027415695) (lf 14027415695)) (node (lf 16980549813) (lf 891816092124102704) (lf 16980549813) (lf 16980549813))) (node (node (lf 14027071633) (lf 1144016568389681180) (lf 14027071633) (lf 14027071633)) (node (lf 12550824083) (lf 103364160151574) (lf 12550824083) (lf 12550824083)) (node (lf 53332287348821) (lf 6493992585651732906004) (lf 53332287348821) (lf 53332287348821)) (lf 3162383)) (node (node (lf 50031738724379) (lf 1008901980485500974) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638576148527) (lf 124805710594086) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101206689) (lf 120958896750614) (lf 15101206689) (lf 15101206689)) (lf 3178821)) (node (node (lf 125905424130211) (lf 1035953265466703926) (lf 125905424130211) (lf 125905424130211)) (node (lf 14430036163) (lf 6051198665889813790732) (lf 14430036163) (lf 14430036163)) (node (lf 8389501029) (lf 846777895753285664) (lf 8389501029) (lf 8389501029)) (lf 3408241))))) (node (node (node (node (node (lf 90119) (lf 3391859) (lf 90119) (lf 90119)) (node (lf 125905692598437) (lf 1144052852273938486) (lf 125905692598437) (lf 125905692598437)) (node (lf 1646665) (lf 7010429357724455305228) (lf 1646665) (lf 1646665)) (node (lf 7315497005) (lf 990893083829141536) (lf 7315497005) (lf 7315497005))) (node (node (lf 7379454317793767374980) (lf 12482723845) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 103915728511141) (lf 139653010145376) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040648847) (lf 6125039686479826386958) (lf 16040648847) (lf 16040648847)) (node (lf 8523800663) (lf 7674701315354766327856) (lf 8523800663) (lf 8523800663))) (node (node (lf 1812111379) (lf 139646433132572) (lf 1812111379) (lf 1812111379)) (node (lf 11363716796102272647188) (lf 1022435872735952918) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12691760790363645214744) (lf 846767999343181844) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3326223)) (node (node (lf 12550627467) (lf 7896044228741662457902) (lf 12550627467) (lf 12550627467)) (node (lf 12819325103) (lf 138001327194160) (lf 12819325103) (lf 12819325103)) (node (lf 811043) (lf 7674728322658879438870) (lf 811043) (lf 811043)) (lf 3342661))) (node (node (node (lf 1204363) (lf 3408255) (lf 1204363) (lf 1204363)) (node (lf 8486285992611741450374) (lf 8486529196882861523002) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564335817) (lf 6493974566855176880140) (lf 14564335817) (lf 14564335817)) (node (lf 1958119) (lf 7969876233336327274528) (lf 1958119) (lf 1958119))) (node (node (lf 24740957921293) (lf 1035945570965700694) (lf 24740957921293) (lf 24740957921293)) (node (lf 1433647) (lf 1022418279878557708) (lf 1433647) (lf 1433647)) (node (lf 15101206673) (lf 7969741115451901263886) (lf 15101206673) (lf 15101206673)) (node (lf 2056379) (lf 7969930289725995352120) (lf 2056379) (lf 2056379))) (node (node (lf 83417800140907063963435012) (lf 783720896786710572) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 34638441930775) (lf 1130517866014703642) (lf 34638441930775) (lf 34638441930775)) (node (lf 12765696389844703002650) (lf 103364025892884) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3211553)) (node (node (lf 12819112079) (lf 126455514972206) (lf 12819112079) (lf 12819112079)) (node (lf 12685090993) (lf 104466221916222) (lf 12685090993) (lf 12685090993)) (node (lf 108203214782563297027211302) (lf 990883187821690906) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3375445))) (node (node (node (lf 188423) (lf 94566926155820) (lf 188423) (lf 188423)) (node (lf 11879653543) (lf 14362001492) (lf 11879653543) (lf 11879653543)) (node (lf 1679437) (lf 846777894411108364) (lf 1679437) (lf 1679437)) (node (lf 811091) (lf 936852087592583204) (lf 811091) (lf 811091))) (node (node (lf 1215997189231337478) (lf 15435874311) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 7010555477762724118670) (lf 1022424877082640398) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 64327403610133) (lf 936826794127523854) (lf 64327403610133) (lf 64327403610133)) (node (lf 14093884496544365527102) (lf 7674737355146901635140) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14429642899) (lf 7896044227642150830124) (lf 14429642899) (lf 14429642899)) (node (lf 34638576115755) (lf 1022425977802244128) (lf 34638576115755) (lf 34638576115755)) (node (lf 1135030266232520908) (lf 7010483406417541988374) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3440941)) (node (node (lf 1297089471455625232) (lf 9371909858729212428340) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14161600707) (lf 1022425980218163268) (lf 14161600707) (lf 14161600707)) (node (lf 892971) (lf 990906277566218266) (lf 892971) (lf 892971)) (lf 3473755))) (node (node (node (lf 598057) (lf 1135002772669693998) (lf 598057) (lf 598057)) (node (lf 11745452171) (lf 125358687682646) (lf 11745452171) (lf 11745452171)) (node (lf 130306960629957) (lf 990910674673270796) (lf 130306960629957) (lf 130306960629957)) (node (lf 1859763) (lf 103365233852454) (lf 1859763) (lf 1859763))) (node (node (lf 3288604689) (lf 1026919677798285340) (lf 3288604689) (lf 3288604689)) (node (lf 1466419) (lf 1022425976996937748) (lf 1466419) (lf 1466419)) (node (lf 119311441649815) (lf 6051252713483388846100) (lf 119311441649815) (lf 119311441649815)) (lf 3383707)) (node (node (lf 14563877015) (lf 9298194935630231552044) (lf 14563877015) (lf 14563877015)) (node (lf 12685107373) (lf 124805576376356) (lf 12685107373) (lf 12685107373)) (node (lf 1585320401457250336) (lf 846777895082197014) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3309881)) (node (node (lf 8338730055520019054755) (lf 688182) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026932878649892996) (lf 5903597691702104670220) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1958059) (lf 7969741125347505913888) (lf 1958059) (lf 1958059)) (lf 3211625)))) (node (node (node (node (lf 548875) (lf 3449251) (lf 548875) (lf 548875)) (node (lf 8412526037914533249156) (lf 12482936890) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 598087) (lf 6493929530858903093260) (lf 598087) (lf 598087)) (node (lf 16980484301) (lf 891816091050360864) (lf 16980484301) (lf 16980484301))) (node (node (lf 1812062219) (lf 1144016568994218042) (lf 1812062219) (lf 1812062219)) (node (lf 130304812916909) (lf 138553901154406) (lf 130304812916909) (lf 130304812916909)) (node (lf 130855844003982) (lf 7305631307199385174030) (lf 130855844003982) (lf 130855844003982)) (node (lf 7986667575) (lf 990906279042613296) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403094675) (lf 14362001436) (lf 10403094675) (lf 10403094675)) (node (lf 103916265447573) (lf 137998776385558) (lf 103916265447573) (lf 103916265447573)) (node (lf 123709622509721) (lf 7010555462912068419604) (lf 123709622509721) (lf 123709622509721)) (lf 3277077)) (node (node (lf 18143888236565) (lf 981880382318870574) (lf 18143888236565) (lf 18143888236565)) (node (lf 17114325167) (lf 1022435874480783408) (lf 17114325167) (lf 17114325167)) (node (lf 1859747) (lf 990906277297782806) (lf 1859747) (lf 1859747)) (lf 3260743))) (node (node (node (lf 1597587) (lf 3539327) (lf 1597587) (lf 1597587)) (node (lf 1384489) (lf 139650460008506) (lf 1384489) (lf 1384489)) (node (lf 6107537483) (lf 7674566187574735667212) (lf 6107537483) (lf 6107537483)) (node (lf 1958063) (lf 990900780410650656) (lf 1958063) (lf 1958063))) (node (node (lf 81000833945388945089052676) (lf 14362402902) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 34637770711055) (lf 1022424876948422668) (lf 34637770711055) (lf 34637770711055)) (node (lf 5839167571) (lf 7969786151448175050766) (lf 5839167571) (lf 5839167571)) (node (lf 208915598884972) (lf 882809993186279486) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 83572884127876) (lf 810742494550982700) (lf 83572884127876) (lf 83572884127876)) (node (lf 34638307581975) (lf 124804905287706) (lf 34638307581975) (lf 34638307581975)) (node (lf 121510733373595) (lf 7674737328758622568468) (lf 121510733373595) (lf 121510733373595)) (lf 3326241)) (node (node (lf 12819030159) (lf 9372080992216517935150) (lf 12819030159) (lf 12819030159)) (node (lf 1548465) (lf 124807858847814) (lf 1548465) (lf 1548465)) (node (lf 1108016365720846502) (lf 846777895350632474) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3539285))) (node (node (node (lf 1237127) (lf 810743599364210734) (lf 1237127) (lf 1237127)) (node (lf 12416589993) (lf 1026943867054456916) (lf 12416589993) (lf 12416589993)) (node (lf 12249124497688531386380) (lf 936852085981970444) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2023669) (lf 990906278237306916) (lf 2023669) (lf 2023669))) (node (node (lf 11745222795) (lf 17046683653) (lf 11745222795) (lf 11745222795)) (node (lf 8781505959783715618958) (lf 124809334865934) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12544308434414017740820) (lf 846759203250028564) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2089213) (lf 120960238469200) (lf 2089213) (lf 2089213))) (node (node (lf 2214797335) (lf 9298077842039919706156) (lf 2214797335) (lf 2214797335)) (node (lf 11585104749883086422042) (lf 138003474546720) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 69825498701915) (lf 7969714098252183502870) (lf 69825498701915) (lf 69825498701915)) (lf 3522863)) (node (node (lf 1843361) (lf 123157382692916) (lf 1843361) (lf 1843361)) (node (lf 55531042086981) (lf 124807723860036) (lf 55531042086981) (lf 55531042086981)) (node (lf 811083) (lf 6493992592248802672672) (lf 811083) (lf 811083)) (lf 3244383))) (node (node (node (lf 1384583) (lf 12080685108) (lf 1384583) (lf 1384583)) (node (lf 1417261) (lf 139652339056726) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132676) (lf 6493920524759159963662) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8389566565) (lf 855775194974240806) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805715087) (lf 5637586972) (lf 10805715087) (lf 10805715087)) (node (lf 3691405347) (lf 124809334915092) (lf 3691405347) (lf 3691405347)) (node (lf 1108004270019068102) (lf 846764700808249364) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3260681)) (node (node (lf 12416458905) (lf 6862999539014284247086) (lf 12416458905) (lf 12416458905)) (node (lf 139100906021037) (lf 124807187578918) (lf 139100906021037) (lf 139100906021037)) (node (lf 123709890961569) (lf 7969822184643240591382) (lf 123709890961569) (lf 123709890961569)) (lf 3473723)) (node (node (lf 88253503491431971867082756) (lf 14362001462) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217821732469624815622) (lf 846754804666581004) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1663147) (lf 846773497706709024) (lf 1663147) (lf 1663147)) (lf 3342697)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391869) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 30239724216359) (lf 117660227125306) (lf 30239724216359) (lf 30239724216359)) (node (lf 5973352521) (lf 6125012663782550487052) (lf 5973352521) (lf 5973352521)) (node (lf 1957999) (lf 103364831199264) (lf 1957999) (lf 1957999))) (node (node (lf 13624254603) (lf 117656804573268) (lf 13624254603) (lf 13624254603)) (node (lf 130303739076749) (lf 1022395190134030348) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510223437) (lf 720654012013346830) (lf 6510223437) (lf 6510223437)) (node (lf 139654554501334) (lf 855787295641944120) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 12013723795) (lf 1144034160575987740) (lf 12013723795) (lf 12013723795)) (node (lf 6936804533563976614036) (lf 1022413882771505178) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311374549144) (lf 7674674278363839266836) (lf 119311374549144) (lf 119311374549144)) (lf 3211543)) (node (node (lf 1279039888305635348) (lf 117659421818926) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 17114325179) (lf 1022421581366280248) (lf 17114325179) (lf 17114325179)) (node (lf 134705543946405) (lf 6789122479731647971354) (lf 134705543946405) (lf 134705543946405)) (lf 3440973))) (node (node (node (lf 172037) (lf 8925921308) (lf 172037) (lf 172037)) (node (lf 335911) (lf 8486466156383682871372) (lf 335911) (lf 335911)) (node (lf 13758980291) (lf 846766899294666764) (lf 13758980291) (lf 13758980291)) (node (lf 1657385143260282928) (lf 120957017243680) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 774698310208405636) (lf 15033475168) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 91277957943849737030778894) (lf 124809334849548) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14698602707) (lf 936852086116188174) (lf 14698602707) (lf 14698602707)) (node (lf 16980484317) (lf 104466221875262) (lf 16980484317) (lf 16980484317))) (node (node (lf 1237015) (lf 98967589650476) (lf 1237015) (lf 1237015)) (node (lf 11511025036863824265240) (lf 1022413883174158368) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9224362949183415074970) (lf 120956211937300) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3260709)) (node (node (lf 104464343318670) (lf 9371783757939645825076) (lf 104464343318670) (lf 104464343318670)) (node (lf 1515681) (lf 124809066807384) (lf 1515681) (lf 1515681)) (node (lf 843849) (lf 936852086921494554) (lf 843849) (lf 843849)) (lf 3211609))) (node (node (node (lf 598023) (lf 837765197128482862) (lf 598023) (lf 598023)) (node (lf 3959791659) (lf 15435874388) (lf 3959791659) (lf 3959791659)) (node (lf 114912724082829) (lf 7674701295563557027852) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007219) (lf 792724800190939174) (lf 2007219) (lf 2007219))) (node (node (lf 1187857) (lf 1144052852877934716) (lf 1187857) (lf 1187857)) (node (lf 3288719377) (lf 1022405086275698708) (lf 3288719377) (lf 3288719377)) (node (lf 52232775720983) (lf 990874391325884436) (lf 52232775720983) (lf 52232775720983)) (lf 3162371)) (node (node (lf 3825410069) (lf 8265105209906579554348) (lf 3825410069) (lf 3825410069)) (node (lf 103916399583387) (lf 103365099675684) (lf 103916399583387) (lf 103916399583387)) (node (lf 12913288357932669026390) (lf 846767999477399574) (lf 12913288357932669026390) (lf 12913288357932669026390)) (lf 3375413)) (node (node (lf 2885984291) (lf 138550545711156) (lf 2885984291) (lf 2885984291)) (node (lf 97926681115943860034904068) (lf 124807858077766) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1958125) (lf 7305649331493499338784) (lf 1958125) (lf 1958125)) (lf 3408225))) (node (node (node (lf 1384581) (lf 8926167094) (lf 1384581) (lf 1384581)) (node (lf 11068532859376786292772) (lf 125358956118106) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8707854107422429315212) (lf 7231790287708884205582) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7852564533) (lf 990893084902883376) (lf 7852564533) (lf 7852564533))) (node (node (lf 11879456909) (lf 138546787041308) (lf 11879456909) (lf 11879456909)) (node (lf 12148170915) (lf 1022408384944848918) (lf 12148170915) (lf 12148170915)) (node (lf 1108004270018969750) (lf 7674566191972782178324) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3244301)) (node (node (lf 1269787) (lf 9371756733043346669614) (lf 1269787) (lf 1269787)) (node (lf 139100905971885) (lf 1022431475763118118) (lf 139100905971885) (lf 139100905971885)) (node (lf 15101272273) (lf 891816090379272214) (lf 15101272273) (lf 15101272273)) (lf 3277119)) (node (node (lf 88255274414894044227608580) (lf 1144034160575987766) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 14430052551) (lf 990869992742436876) (lf 14430052551) (lf 14430052551)) (node (lf 1024109) (lf 7969786161343779700768) (lf 1024109) (lf 1024109)) (lf 3539307)))) (node (node (node (node (lf 1138823) (lf 3506557) (lf 1138823) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 9298140900131284402234) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14027399367) (lf 7010456379322219577356) (lf 14027399367) (lf 14027399367)) (node (lf 8523735143) (lf 7969849211738563002400) (lf 8523735143) (lf 8523735143))) (node (node (lf 13624369291) (lf 1106004) (lf 13624369291) (lf 13624369291)) (node (lf 8707655931444491223180) (lf 1022405085738827788) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027432137) (lf 6789149494732342476814) (lf 14027432137) (lf 14027432137)) (node (lf 1007675) (lf 103366441812024) (lf 1007675) (lf 1007675))) (node (node (lf 7748434236364146507923) (lf 15435874332) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857884217955877012) (lf 1022421579353014298) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232909905947) (lf 882808890990297108) (lf 52232909905947) (lf 52232909905947)) (lf 3326231)) (node (node (lf 10805797007) (lf 9371927869829187059758) (lf 10805797007) (lf 10805797007)) (node (lf 12819308705) (lf 1022435875017654328) (lf 12819308705) (lf 12819308705)) (node (lf 1099004218327990436) (lf 990879889286758426) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3211601))) (node (node (node (lf 1220741) (lf 1105948) (lf 1220741) (lf 1220741)) (node (lf 3825606697) (lf 125358016593996) (lf 3825606697) (lf 3825606697)) (node (lf 1794251) (lf 846773496364531724) (lf 1794251) (lf 1794251)) (node (lf 958515) (lf 990888686051000356) (lf 958515) (lf 958515))) (node (node (lf 918828891648401540) (lf 15301910628) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318524477583) (lf 1022407284896333838) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698569875) (lf 990896381156114446) (lf 14698569875) (lf 14698569875)) (node (lf 2089087) (lf 114361826525264) (lf 2089087) (lf 2089087))) (node (node (lf 10256777044238889312262) (lf 981879282806997036) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12416622761) (lf 124807187529760) (lf 12416622761) (lf 12416622761)) (node (lf 139103053766861) (lf 6125039690877872898070) (lf 139103053766861) (lf 139103053766861)) (lf 3227943)) (node (node (lf 53328528777241) (lf 12080283700) (lf 53328528777241) (lf 53328528777241)) (node (lf 13356277955) (lf 12617277534) (lf 13356277955) (lf 13356277955)) (node (lf 1621351947657871400) (lf 990896381961420826) (lf 1621351947657871400) (lf 1621351947657871400)) (lf 3342681))) (node (node (node (lf 335889) (lf 1026916381478387758) (lf 335889) (lf 335889)) (node (lf 12550774955) (lf 9371927891819419615318) (lf 12550774955) (lf 12550774955)) (node (lf 121510062301381) (lf 7969885229540465754124) (lf 121510062301381) (lf 121510062301381)) (node (lf 2023603) (lf 855787294433984550) (lf 2023603) (lf 2023603))) (node (node (lf 5435957263) (lf 11543085084) (lf 5435957263) (lf 5435957263)) (node (lf 11879702673) (lf 1022413882368851988) (lf 11879702673) (lf 11879702673)) (node (lf 103367511432038939215151126) (lf 846761402273316884) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3416479)) (node (node (lf 5973155865) (lf 119858310889516) (lf 5973155865) (lf 5973155865)) (node (lf 9224227824150619963546) (lf 1022425978070679588) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332689952801) (lf 990883187553255446) (lf 53332689952801) (lf 53332689952801)) (lf 3522871)) (node (node (lf 12013838499) (lf 12482723894) (lf 12013838499) (lf 12013838499)) (node (lf 918844288368394372) (lf 124809335472216) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1941675) (lf 6789149504627947126816) (lf 1941675) (lf 1941675)) (lf 3457381))) (node (node (node (lf 1646737) (lf 442375) (lf 1646737) (lf 1646737)) (node (lf 97318390292621) (lf 139652607492186) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040730823) (lf 6124994650483552600078) (lf 16040730823) (lf 16040730823)) (node (lf 16443547829) (lf 936852088397889584) (lf 16443547829) (lf 16443547829))) (node (node (lf 14027202705) (lf 13690830876) (lf 14027202705) (lf 14027202705)) (node (lf 837768498751226002) (lf 124807187447830) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 53332287348809) (lf 6789140490831622602772) (lf 53332287348809) (lf 53332287348809)) (lf 3211535)) (node (node (lf 50031738707987) (lf 1035923578652377134) (lf 50031738707987) (lf 50031738707987)) (node (lf 69823216705591) (lf 1022418282294476848) (lf 69823216705591) (lf 69823216705591)) (node (lf 1013430876934635680) (lf 103364160110614) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3195205)) (node (node (lf 99517413499043) (lf 15301640246) (lf 99517413499043) (lf 99517413499043)) (node (lf 15503777987) (lf 6124985642184786214924) (lf 15503777987) (lf 15503777987)) (node (lf 7315693645) (lf 7010591498306157215776) (lf 7315693645) (lf 7315693645)) (lf 3457393))))))
set_option maxRecDepth 524288 in
private def p31423 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9da710c05309e134ae342868714d526a6311861f1351316662c8d2b032a38827fec18f032a308a78fc435091d34de69b819518d1008e0378023041d3c6634c8f188ed33c7c16446ad8d321ab2373c6e70ed11ac634c86b09ff719bc2fe8f668eb31d643a4c8010e913bae0c98b109b2b36546758193184d364e12c8eea984b364c612819319d13d8625985530a4d1ab635686c39ec21b0a7fcc5931d5d3fde2a986c09feb3fd461581931b313fd60c7819518393c6678c876889c313843354fe58d3e09641be83488fbf1d343b740b380d23f9405946fd90021f7a061c04510221bf40614ff3808a030a7f8c1c70f461fe439546ed901a1bb40344fcf80d23f3c0f74fef82ca021a7f6c4e703713f5e0e38fd70a113fae3da871590221c52403c819100e19327eacfd50e313fa63db870b90261c2a7f3c4130a153f9637a86ea9fc71ca40e447058eaa1f4c3824fe1820a04ea3aec80f0eb93f7e33b8809901e202432647b9901a1ee27eec7251fb7204437e4fd9838a3f5e3dc8fd5901a1ca2503c37d140d1bd640986f49fa705c407d808693070dfc1c089829fa303f40434fcf8e661baa377c0690dde1eea7e6c04d05a11cd640687349f9703cc0434fc982e6021a355cedd0ce217143554fc785fa0bec7c64fc58ee61dec3e54fc38d3e0dfc3ec47b1901e1ec27e0c0ff010d3c5e34f817d1e2d3dce3bd87728fc720043f14f6d8d3e0dfc7b648239ee626d2361c8230ed21a6c361864506913efe78888149f7b12cc2a685249f771a1430f86c09f7310fc2f84f8b8f863e2a7dbc62f0be13ed621a846e9db3086415b47678d4e1d9c1b08ed905f60bf47c84fb38e563b5e37780688ecf1a9c2f7826904d63b5a3b1c80d0ec51d163e9876689bf12cc26f46e78dce1d127d8c61b0d811fce3f985d49f1f1a9c33482fb05fa3e3c29c48178ce226fa36fc6df102d3ebe0558c689f5b1a9c132838706bd3eae06a848e9f531a9c13283950c5a0d6c32f86ca8f8320943e04f8b8d3a14a429385cb1f151b1e34d86c69dfb1a9c77e47d98d121b123e1c6991046209c37386df102a1f0c7d446e38dc61f627adc0691eb60cf27d4c5290a4e171431e86aa9f4f186c34486c09caf0ebc72b45158d7e1b52288c511010614527c3c6a71f0d3e96353838b0d9513de353818b1dc513c627b865d09e13e8e311869b0d120e0c3614fa1843239b27cfc441087a00ca7cec69b0d561d3c7cdc69b0d0a187c36145a78b06169a2d9c58b0c4e100c34a85b29f3310d479e4f97848a166a7cac58b0b1e089a3e4c6e30f913e4e40c87c29f2311147c7c44300653e3621d843700653c2e78587c29f17190c3604f898b1a163c0194f8787120d8a3ccc8010f313e1640b88190ff93e0e76d87fa9e7b184c79e4f818c363dfe34d86c29efb162433d86090b353dee0f1822c9ef30354132839305993dde13282cc9eeb16243068f3c9ee70dfc4d8474f9ec2208a372c6e50e9d3dc612a82d505611fc63f885d49edf17543e388010fe53db617683489ed7096417683509ed317dc7b3c6990d553d962f085d71ec91b0634d86c09ecb19ec2cd47958a4a113c3e088250f293d8e3e08f61904a20523a6c8010e993d7e112862904513d7602882250c523c827adc7650ddf1fe43774321808209140ed820e862f0c5c32b8320857b014412382bd044902de01e828d016d3d6638588130e4d3d5e25b85329eab03840e14111822604443354f5385ea0d6a7a8c65f0cd213ba7a7c241048637b27a6c41b083238c27a5c03f02d6021a7a4c1db04193d1e123824505393d167a2840b081238927a2ce2d0822388a7a1c40f082a388a7a0c41d083e11ba79fc241047a37b41448dd09e7b1a9c12f85f09e77189c79cc4350be1373611b823d1b993cde01e829708ca02ea797c0511e5d3cd60288249010d04b6087812c9e6708fc19b4f31821e05ac0964f2f845200c42024f2d8b161a8c348866a9e570a4c7924f299e4a02e4309829c9e4f0e841da8df09e4b00f405b473390261cca78fc0511e3d3c861228f209e470e7c1d983a91cf13c8602881db04513c7e114801d010d3c76028824704553c6e0078007000201a41f586e90f1320443c44f198dce1ac640a86b09e2f0d3c325852a8dc307b43704ef39de61ac440a86e70ed220141a485d10c993bce2e185c70c9a0d24404880f0ed93bb60c587dd87123c123cbc10d02651d1e3528ef28dc30f3c33a80ab0b0216543ee86e10e8e1e5c77685d308a13c5631784929e2706140c480329e2320943b44f0f8d360bb434483511dde1b0a786cef90ac53c2e36f88268a6b1a9429a4ed59daa14e2784c3fd00653c1e7578c4b08923ac2782c6a704be0d9c1af4eed8c0e3bb2781c61106ea0a82774c5810cee18047744f0185ea0c7a77fc0a303d20a8a2ccc5890b313bf61ae835f0cae177c35e45378d42183c21c86bd0caa14da77dc1ed024a340277ccedb0fa93bde1ed80329deb1a9425b8ef3887e14c2772c6a51dc93bc633986050d593bbe413876b90321daa776c0ab04f53bae17583489dd307b42ca4ee78d361f043e186e70dbe205441386ab0b821b023cec6fd10221e72772c43f1dc712dc29c47f190321fc2770c2ed069d3b7e17d82289dbb1a7425885249db720944114ed98a6e19a41b04ed78a6e3b5625e84bf00653b4e12c82571255) (ReplayFast.packedGroup 6 0xad2412c41d104942ee12e85f0a17307540f750b78512083285ac6b30cf60f8c23750b38b32406c41250b18d8e3be677c8566a15f181435750ad82da04d2855c25f06bd42a63a786aea14f0bf41b050a589fa049425784cca14703d405f50a18e161c5a84fc6270be1427631186c8a01f1b8c2b245ff8ce2403a2cac5ff0b29426e37c870e88a310bc22850999dae1eec28350978c061aba84ac6430b961492849c07b025d4246313908f8d2a100c2d6508d86ce40fa845c6711ed1422612d82cca10f096c2f850858962149a2cac3cf0b29420e104831ea00b0bd48028f52a02319fc80850819ece1d3c362507f8d2a19aa83ec4a1206b10d43139034a0f719fc2cc50798b9e149283bc62b0d9541d60488032a09b18b48265069870e41a2839c6731ecd09de3028276a0e308242cd506f8d2a16ba836c5830d1a2022835c26b06bd41a61329032a0cf19cc7b450658de620527d9cfb30385418e3768700a0c3021482fc0810a3541762f782a0a0b703d42395059849208aa82bc2191cbd41561ff8032a0a701ec255505185ea0c6a827c3a30d9541361c786caa0970824824c60d0b41411e03d851aa08b17147b3504384ae0bac1a750418d0e13f43628ef90ac940fe12f835aa07b0bd4335503b84be40ca81cc0951e4940de0ff829c8d5712c43554ef388723bca81ac403091140ce1b28f52a0630f0c1ef4ee79dce14942e285cb205140be33c88088d5719c43558ee70a4a209c2e586c0a05b00a417f502b8f92149a814c6c1204f1d3c7b350258c5216b2811c1df0415185630a85f08f671ecc32640cb84ce032c16650219f26149280fc6711e5140761e8877900d1406e30583dd0b31406613282d0a02f1f243264f718c123dc280ac2cd059e098c11447558eaa1baa809c26506b540461048318a01f18147b346ab9f261b7c355500d879e13f425786750991402e36c86fe9fc304f47dec7150db93dc633d85989ed7128421a848885bf0b7c16e80869ec310bc3fb4f3f85d60d42794c6031ecd3c9e12c8f671e2f3efc1a64f0f885e1492779c53b0a613b8617182e1010d3b763c387c49dab12dc2984d9384b20d42245c5e5091520961df8404903310bc76e40b3806a02ca3cac69d0f29204e34c8ef2902310bc78b46ab8d321aaa407c6a51da9203601e8f289017090c79f480586fe3c3a400c69f1b251ffe0238fe08ff31a6c7b047f78d3a3ef23fac61d1ee11fce1be8f6a8fb31a6c3ec47eb876e3c9a1a6c69f0699049e01b812683eb00e40fa41f1807207c20f9c03903e507be01c81ee87a700ec1e943d180760f421eac03b07a902c601a80b0815b00d405640af806a02ba09ec047027904ee023813a8283011c0a0413f808e04fa09cc047027104ae01b812a818b011406240c9808a0322063c045018d0876024821c843f012410f421b8092086a1ebc03b07ad07de01c81f6825300dc09447e98d3e3b821f6c04b07d90fbe02583ee87d7012c1f543f380960fca1f8c04b07e11b1634d86c48e43206439046f3904a1bca3c1c7f90f051d063fc87408e6f1fe439b46f98ff21be23edc7f90fd51d4e3fc87528e071fe438147a38ff21e8a3c7c7f90f1d1b6e40686da8f1b20343f44781901a1e0239fc80d0e7d1c6640687188e1b2034386477b901a1e323afc77b0ebd1d6e3bd875a8e971dec3a547b38fb61eca3d6c7db0f591e6e3ed879a8e471f6c39147ef90021fca3d4c8010ffd1e1e40787a88ef31de43c347ed8ef21fba3dfc7790f7d1e963bc87a48f271de43c947d38fa61fb23aac7d30ea91d0e3e987428e731f4c39c46d990261b623bfc8130efd1b5e40886d68f9b20443e6477590221dd239ec8110e791936405864c8de7201432645d58fee1752378c7f50ba901a637980688dd71bc403446e98dd601a236ec6e900d1005e36e80168db71b6c00b46d98db2005a804c3cf0bfe19d422880a3054607a42ca47738ee61dec41786c886931a7c1a443518d3e0d421a5c69f06950d3e34f834e8d5f1a6435746c98d361b22294c69d0a51149634e85248a4f1a74293452b8d3a14aa2cac5810b291b8630386e09ef701447bd4f5d848a3d727afc0511ebd02de07b80b69f2f16247cb4f798c5e3de2771c6a51dc53d5e3528f569ea71a9c7a94f49848a3d22798c03f1e6104b601f812c9e6f03e479b422580a20892113c051044d08a60288228845b0144116440580a61012365c6a30d9508ae028822a841b01041064edf80a23b7a299c6a50a650d8e35383628a731a9429c45318d4a14c229bc53f0a6d02f601e80bc817300f405c41e78b1e079a1e4c58d079104ce01f8132825f00fc0974797807e1e5a0a4c04f029102ee01e80ba817f00f405f4131807e04c209ac03f0269166e2c4859a8b3f16242cf45b18b1616c22d7c58b0b5d16b62c585ac8417010410542138082084a107c041041d0846020821087c3010c1f043df80860f7a1f2c04307c90f8e02183e287cf010c1f3435b8d4e0d6a1aec6a706b90d7e353835e86c31a9c1b04ef18d323bc22cec5890b3916862c485a08d7b1a8435e4a1f8d32287a011c04100453e560288f948daf1b5c00b409b813617c21e3c4050b1a0f1c33550078cd6047c80050058bd609ac134866b200712e425d8032a00317ac2f480a11f113ffe7298e730656358a50fc69d0d3e287a300c60103da)) (q (ReplayFast.packedGroup 6 0x491c5db922317562dc6262920e95f718442f58375054203d414e922b0ca61af42c5858f2492494c908914f0602009c08182290172118c5b48afb16e22f6431a8b8e95f717ac2f082c916fe2dac5cb8afb05520cbc4c04b7182be0cf43b0871515fe04e4193832b16e144962c4858b224a299a92ac375167d494e0b0810d025d494659a858b0b122ce4579832b13fe493e2da8a00a49b16d44ea524b95c60c0c5ac52498102081409a52478ae244c2922c4630171490e11e823716a5431e86381f6a48300ec01c8b5ca47f106420a8bc89f9f07547e7523d95c6063c58e523b81c203a455951058e16441291bc46907c948ae308865306ea1af4332922b0ae248dc23180f921ee43942a15239806e00ec57252378bd60ed4150522b876a48aa91acaab032a2b8a919c01f00d602e2918c5e10bd21222917c311240d48b67a38228a4570dd490e5229976615845db522788322eca5b4c241046e2da25eecbdd16962d442ad8b4897bb489c5ec855d17b9489e2b0855f17c14896576856115d1488e57492218c6a2b7a90fcb490c6a2cda90ecbb30c6a2e0a90dc1730842146a90cc71b0275485e5a2818f16412b4e57384d915a5485631a8b90a4272414525817d141d48460b48134a41f16242c5920d94aa16d452b520b821e04ca904c0d91dad481e2c4858f23a148167888756a407009c05c52018b262d128ffc14f027547f60258047160547ee32d866509e547e6066848ea3ef162c2c78228a3eb174c29551f382fa47c62a684b30a4d20ce2c4858d07c520c64188833010d47be22f842307c147b6259906ca3d70cac57951cb807e472a8f4c5890b16479e48e85b5123d47960b58134a3c716242c591e191d216d447351df884603e423084aaa3bb2adc0ca8aeea3b72d3455b819503222bbc8d08b2aa26303e489851d98dda46ca3aac75505b1475e0c481851f1147562f091d38bd201340298492a3a3093410751cf96722cc41818ad6a39b2f5c5f084d91619472e08780931f110d2e3e58f730695472633d86bca0e319fc8384a158aa6153c50a4a1b9426154450d46ef8dde14128e3c5d70bbe0b328e2c40d077a13141f785070f1e1eea8e1c1e305fd470619091ad237f18342cc510382ce440a8dec16709ce108428b48c18b2623028ddc3bf07c546e621f848ea36f13ac276866aa36b1c9c3858126a3671ca40e351b1849208a28d7c10d02c205228d6c1db041546ae1578e5292e719cc3378972a3530c842d751a785f609a41ad4da19b4230dc0c98d00a34b182c1ed85a0a347184c15151a182da04b28cfcc551c9a09d4742505b81fa416a8cec04f009a06ea8cdc18b1f1e465a8ccc4390a7614d28cbc18b232a0d8a7c7c6691f1d46562f7826904d6203a8c9c6891efd401634a9004a32300b4107518f8c563e928c6c02d04493e3e29c84451f1d462e201869509dd3fde3438ff69fc71bb47f151898c1a0a8227bc4f7031617bc1b1518781260d7a8c2c18b06b93cee2c58f3aa3073dcc4178f7ea303062c872517f9efe17341a444c1823a13028bed03107be0efc277517b85d21bca8bcc7c922ef207c357517584ae0d2246cc25711b145ce14e82a305c602e27dac4a11f6945c632f8318a2df0bd4780831902d604ba8b6c2090c1a0a728b5c5f70d5d200e3a58802a2d30a9415081ff04c200ca838c60d20e140163539004a2cf19c47b34143805a009c0a190c0a2cb04448a75163855e086a8b0c30303dd457e0a48119022e19aa894c4350c5e44a28aec3eb0e0f1e4c383515ba2821b728acc4c522af041409551558bae1794239447988f21774238515388da11742f8515185f609a41b0514f82d204ba8a6c413060612440f7914b8e721e128a4c5a50439451e3d0849ca28b05941248342a2870cbc2d2821e9e730f8c1ef860b1e71450638a8138a27f00d407286dca27b177c2f78474a27706540945139820e063c0945137862204c289ac7930e3d124626283bd07a1122e24584909b17012c0238d8a8c4b18943655111a2221cc2899c0ff095544c623184aaa25f04e4008821a9e3f18ac78f512d8bae179423a512b92a613f44ac51298c26421a893c7790e2544962da8a68a2471c543ff5121881e1bb288fc5dd0bde0a7288ec33f0775446e30884658cfa1af222bc45708ca17c288cc159020a136409e511780ba017c19c51158aee12aa889c11b01260d540c651118e7a0872887c11b0cd544360828128a14304a485087fea217077c10751098ad6144a883c24504494416093800d0159440e2738148a20315dc28d50ff821e04ba87ec481037143ee0838193025143e638187d0a1ef024c05c50f58e721c42879c32b03aa087a878c08b1fe602bc37a86fea137426c05750ef824e428409d50ed81160312875cf7f21d33bbc1a450e7812a03e405c50e5887e14e2784d003218213bc0a38f08a1c7092c107509f9f3e427a870c24d0419437e0a790cd02161c0438c813a80273b5c034871b0f2604f400983eaa1bb12dc27950db950213f452a50d98cea19dc4df50d79d863aec2af8e1294e315442a98a70a1ab17047bf50d38d3a1a6c53f50d1821604e2867c0dd01b637d2866c08f1fe5432e07480df1911432601b803b0072340a63bc037007631da863c7390dd5431658284d717b9430e4ec867914b5430680184f2a17f047c01950bd84b2) (ReplayFast.packedGroup 6 0x4b8c960823d1c760c4468683011cfa358c033806300be040c017808300f605cc0b783df1d0237bc22384d925ce30fc0ca81270e121c3c3c486f925260fba973c0271e494b8e117802d005e2e0c5c392e3047a08dc71d8e530416083c96982251ebe183412d8343054217c4041845b07bd4b963c9871f24d54b8e90d802d0c9e4b7e11782371ca608a47af85aca36b46d40e2521ba586486c740806300be4b840e387250e2a4b7a970c55d1d094b7e9608d6302063a1426b91fea5bb0894729521ba582358c031805f045e040c010801b02e6108490d80870a2e15640e884d31bde47fc7ea81c6a5b70ef41f552d988d230fc96bc19325654b561e98447089243dc61f52d3841646fc10752d1832630fc967c0f5259b11a405c52c9a59230fa960c22f048639cc0b292c0a597008400d84231fa14b2622392c781ea02e2960d2c106854a7e94f8caaa58b03d479252c18602043468681151b52040c1218e7325824b0e1db8deea583018c02f818f15c7049c3858ae2a57f02e461f52bd8452394a95dc4c507be39ea95cc3bf083a0f7a95bc4250a254ad60728449015d4ace04680aea5631a4c83b52af876e39ca956c40b07d54aae0a8824302720cec954c7450e394a9e73f92a5890232aa951c5dd09254a8604580d91fe54a7e1618e78a53b04540a4529b812203b405c5299890239f41de929789b60faa94ac4270af21462949c00f015d4a46049880ca51f043c930512180964482946c01b0042021a945c1df05fd4a2600c801f010d4a1e088812ea50b102c24e51058dea4412941c07b00fe146a940c0471f651f8640387e10b4d49fe23483dea4fb012c1de901c86130c24107527b82620c2c189866aa4f3189c2d7513982aa44e2798c30f1e61025e04a80970be149de01b81c90e4e1ca438586ed001204a293ac2af018946b612291ac844f00dc1135273877a16941f640b181161124058527181da3c92937c03d01ea021a23ec47d090617c288ac427222949b620483bd07d60f443bf878aa2370ddc88d42c1890a121c2f842bb85760b042f84491880e01fc3be8491088e02e2935c4d9027549a60838303024d499e13a80b09e8f08d47a352658dd61d1419b52638e86087a930c16d025d497e11881d503e54976126859aa4b71e3c76b800507d5476607391d89eb307147ac8128a4b300ec2098ed6a4af108c92ac45f07bd492e04780c4a4930c4c8f252478cfa19ec107523981323e2286fc0db21bd48ae59485611649489e2b08b9e972b492c5ca522181b62b2a90ecad702b22d2a86dc78907d9431e0a6810502713d1e1928336963b16244e9454182ba055457642279dae1c3c09441f7a18e15040fb822695c71c9c0e142278c220dd432986bd248e48720fbc5410cce17ac1ba822706c216342c486110ca61af486383e303ee48ac2f48289063247a491e90ad163a2d645d58bb70b2628a40be8a770a7a3b8c86d8a668a83089c0fb837523d20a8e58e81911555089e1ba85eb0c22089c2a082a304960a822a0c6110bd60dd41138f47045e020403e806f0b1a162432986bd218e0f8c0fb90f72396111c2a084632472146c571824b17662dbc913922901d20124910815515ff1bb48a34ae3810201bc2f591e31dc20a72113d1d50b1218443298375245617ac333858f2492089c03d80f724a9089e3088375245649242c685890ca61af486383e303ee06f42f591e3010e052c113809321ee472c7c48541022a05d428884d321ee118c144924123962e545718bab15fe2ecc1218415008e03a4928d1230db9089e0a5861106ea48ac2c685890ca6431c1f181f70bd6478c333858b0b1e0a8c10783010636043c0b0816d1f12022404c8b9517562aac5db8ac515fe106c121803b01c2011436e8ed71fb61d940628339054e0cac1138b6ea3c7010401e82a2a18f07dc91586110ca60dd435e85eb0cce16242c7807100f201fc0418085080e494492490c723c64956151820f21fe0c6a8f1c2892396199c3298319172a492c8f150c7a49209bc5ca824302b64954144809321ee472c5ac8f8908d2118c91c924b022a2eac5d98aff0b2603a402390c6a4ab43fc91a52498bd6199c2c4858f0ca60a8414e91cb249149460fb86110ca60dd435e85eb23d248f492882a100fe2e0c92a80b908c618d45d952558106009c097525186ea07dc8f4923d010648ac3298667163a06445558289063204d2911c0e11017023405641f786ea202c0fb4afb8b12163c87141f78b12184432983750d7a2bec2b681f7239e199c915831b0bd6163c14e905f041d473e0b6851a83ef1624308865306ea48ac2f586670b1e01fc041808503ee202c150829d0172083c013914b825e0c6a405c3b9167d07de57d84270842101c042858d0b1218443298375172e48ac2f485eb0cce163c223847324460c6c107829d07722d145a391cf16620ef4137880b0b2607dc8a583d2a447184432983750d7a2bec2b685110842494c32d866509f1483e07580dd15952e5e21283e295f716342c48afb07c602142c5858f045218441ba86530d7a48ac57d8b970bd6199c2c4858f241e0a8c911824b24930c6c1075223a4a60ee4928520f86ea184432986bd15f616242c69236972f17ac2c4858d246e0a8257dd25507720e9433385eb06ea184414e82a10b1248ac32986bd0b1e2bec18d820f010a))) (q (q (ReplayFast.packedGroup 6 0x18643f04fe982523fa428342c3854a358c02380c31d02106c9618d0d00ce040c013802f21da0b0c88c87170e2a1c2c0948e83259a30fc89f8e7f0846117c95d42c39a1a4b0c0618e811ac6011c15290ed083600dc033802d24aa4af461f82c319563ffc73f80df25b947163c980689fff009c98742c39ac63ffc68692c301863a046b18047054a43b41f48027005a3d7c1148225058616b473c865f0cba0c9c08f8e73238a3c9295ec02d24aa358c0618e812586343495e822525c6039406c8e7f19564b2c161816f1cf24c461938e72a5c7011c20d803700ce4b7636e878907e14af66b18fff9ca63ffc1978f22a4ab168c2d292bca1db106c01b8067020600bc03f80d701ea03bc8908227187e32ac37b87b7a576022c377c447015d0a966b1804701863a0420d92c31a1a00dc033802d24aa39f426c82a51bde1edc73d86ef01ae03d407791210dba30fc65587010f1243b41f882a70b4a4b723dbc0c31d02136420d92c31a1a13141de92e31c76164c1ea877f0f6e141a377c6ef1cfe108c741857308be12aa987c46101711bbe0618e8125861bbc686530d987e448e9668e828ddf011c20d8067004e3a0c9668c3f224644fa152ce810836009c0ca930b054a30fc741842900fe4b321ebc3d7060216442c9820f1c750a9601b8067004e00bc0c78195261636a461f8e831cfe0a9497a85610ddd49566b19255008e030c740841b2586343401b8067004e1c6c38f8ed70f7e035c74284d7261a39fc2408cab01b230fc96f80b8a61b106c983c55b0a114c0673f80df195549566b180c31d024b0c08191b58276137626b8e8481874b0c686803700ce040c01680c31bde46d473e842124aa39fc074841909ba4bcc6b180470dba3f6c38a813b0272134c9808225054e031c06a8caaa6033ffc0b9851689bb495473f8419018637bc07491b51cfa108427d92c31a1a00dc03384dd1ac604540b38da9251a033494fccab008a1ece83190cc89bb03a401b806702062e145c080470dba3b5c11387150e1e049c33c929f027604e4257868f09ba0ba43d9529f81d2157c0238fe2a4ab46d473e8481018646d473e92c324a943c61ef844708c243c461f52559bde32ac06d8045005e009c686930b0842019c741929f082a495473d529f806e3eca8dad2c31a1a00dc03393071cfe109c8da8d63022a059c6d4928d01ae03cc8909301195546d60138d0d018637bc9838e7f2616109c96181030042006c0168b83170e46d406b80e1253e036c0438c3f027232ac0b987171ce61c2c0938301060638ec79b820b050611f28dac0c31bde4c1c73f80271a1a46d4985c195187e3a0c984c0f924894c1e03392c31a1a00dc0618def01d2448439493071ac604540a38da9031e07142ac8510a60f012c2078d0d006e4b0c03380c31bde03a436e87150ffe136c74251b58096019c20792c31a1a00dc0618fb31bdd030e74293071cfa46d46b192ed1cfe10640b892c31a1a136c06184251cf60ef41f587930e3e1ffa061c4db008e019c010801b24de021c61f80d701de44fc78d80c319554c1e8da8d63008e4bb473f841902e24b0c0338021003610849378087187e035c077913f19563f6c982c08b1fe546d60b893051cfa108427391b50a314c169768e7f25863434981c1151b5200dc03381a31956037c89093018e024332976c42725d94b0e68681571ce6055496152ff8e2a1c940e285590a354bf62408e7ca5f71c443a2833ca5f315bc0b8851aa5ef03e423190e710194bd626292bb08d239ea152c0d701d243dc2318e7e85370a6c2ef82a4a5e7008408a8da9031e064c6f78c3f02c649ba978c0e9031e055408184c50ac23d62977c08b079b065403086f50e1602bc1e6913aa5db05c407e928ca54f039406c92a6a5d701ec1a152e981b64a9a973c0e51cfd4b8e26c814d005a0ef426292e722b20c04107859107aa4b8c3be52e789b21c24971c78907d54a7e09b8021003600b406b808702e605c47398fff1bde0c9c11280db253d4b7e2318e82a5ab1c6c3c783eaa58304f4949d13507dd019e03382431ce5486e1f787930e3e04ea84dc17124dd0f7614191530171019e971921b1cfa4b046b1822f005a00bc96f823d046e38ec7298311045234342d1869507ba08340338e8125aa184c84d9292a5ab486c73e92e3060200b496f823d1c7608bc11b8e53044a3d7c1888d0d0452168c34a83dd041a019c740825b05424b046b18063020600bc5c18b8724d61c5c741870b22a64564949c3e51cf547161cf819f2111019e033806300be05cc28b8511084a156473d83bd21b6071c0e78deea1b7436c3925105832a07248828726a36b15bc74143dd805a486c96f822f046e394c11486950b464b8c17c92c10cba08f471d8311023e34343278e7d1ac6019c02f80270b2208241ee8e7b0b320ef4305909b1d0205cc28b8511084e01fc2ac8e7f01764b5461f877f08921e7c942509b80c613648e243dd847a38ec9718209062234341808103004e426c03f8423084a0f7473f8e81017630fc961806300be15840ca91b4a13700b490d92df045e08dc7298229047a38ec971820925261a542d183111a1a0c0473e92c11ac6019c031805f020600bc28b83df1d02111c1db8def21364b9661f84691d05426e26c92e5032a0fbc093800f21354a4e016921b045e08dc72982290b46) (ReplayFast.packedGroup 6 0x1c6c86f8cab00ce0a9473d803b1dae102497e416f808e053c08191ff0e3605bc38b86f5000a0214033802f01d23a0c1918e7b24fe30fc37c83de864700ec2088ed682df001403e8067004e064461f8e83224602e473d8463007639fc07480c388323b5a002c16f1bde030c0878da9000a3a040b683d7064632ac0868d6321be134c28b400582de37bc1918cab01b6001473f80c3021a358c0a7810f1b52011c033802f1d06495c73d803b08261eca1ebc16f1bde0c8c65580db000a39fc061810d1ac6053c02380670206107c21384231cfa3a0473d926b24b21c6a191c0051cfe03cc1918c3f25be4a6a191c0c3000a39fc1eb8e81021a358c0b78def029e043c6d480e103220c8c97081c487af008400d816d084e021a191c3231cf600ec061810d1ac605bc6f7814f008e019c394872b0dda49642038e8102da4a32191c0051cfe0a9601792571d0500160b78def018604346b1810f1b52019c0138419044e30fc152803b1cf600140769122800b0a9400280c3083205bc6f780e9021e36a40168cab064639f486687010ef649541f64323854a00ec73d802f083a0f7c152803b1cf6019c061810f1b5204346b1816f1bde106411392e4854b030c20c816f1bde03a40868d63029e043c6d4804700ce1b747ed82a5219a32aa152c0c3021a358c0b78def029e011c20c80e900ce1b741528e7d021e36a41138c3f0042006c07683231d0205b41e8c421010d0c8e0818067018604346b1816f1bde10640a7804701d21b7438a91b4854b030c0868d63020605bc6f7814f021e36a438a8fdb0f12019c20c8227187e03a4010801b005a49ac92a8e8102da433465580ed010e109473d83bd07d9089e0c8803501d2053c940416f818600840b4816f1cfe089c946926f187e10640878da9021a358c0778cab011a00d406b804700ce3fcc3808e830dda054c740856f239d089e1138e81084239f4061810d1ac600b492a82a502a24aba152c2271d02108473e84251cf60ef420380c3021a358c0818e8509b6486a113c40702de39fc061810d1ac613740868d6302a6040c09d871f0f7e4c1c742416f818605a40868d630206008400d802d25da03f49658e81010e39ec0a98407083e39f426c83bd24d61c6c3c791188187019c08180270042006c68680372586030c740841b02de04546d482a50646058c1e88e7f01fa4b2c0438e7b083e131473e804b24fa089c2238193257d0f460b7832302c6030c7408d0d07a2131473d83d70096011473e8cab083a03bc94643d7804e34340b781151b520c8c0618e8107a2131473d8e8325a20a9420d92c3006e019c01786e90dea0f5c03f80f5257630fc37cc44725650f5e686802702de04546d4832301863a041e884c51cf63a0c961841b00ce0a9401b86dd1fb64b3461f808d1fe61f821e8c323054a05bc08a8da901863a0420d92c31a1a00dc0338103004e00b41e892f3032601fc61f8e83258e068c9668447195639ec0228ed70dd21c3c3bf83d702550f460b7832302c60a940618e8108364b0c68680670206009c010801b044e04a40258045000e002c3878e7d19561be43c180ef010e107473d92b525920f42191c2a502de04546d480c31d02106c9618d0d00ce37bc0c783231cfe158437d8e7b098a49da37dc561022a36a40c781031eb2158408a8da9031e106c01b80670df6107473e804b1fc51bee7418561022a36a40c7841b005e4aec97a8447187e023405786ef8df61e9424e43239a1a05bc08a8da91bde063c15280c31d02106c961803700ce040c0178323187e02347ff84231fce1ba411386f50dde4aea7ffc2a501863a0420d92c31a1a019c0818ffe864734340b781151b5237bc0c782a501863a0420d92c300ce040c1918fff9cf613141138fe780960114248d2a51cf90c8e07c8ffe854b05bc0618e811a1a00bc15284c51cf63a0c1918def01d2038473f8c3f08464bd2191c0d7004e058c96592cd06450a961528e7d02de030c740841b25863434081849125e63f9c7f4449182de2e141528e7d02de04546d480c31d02106c9618d0d004e00b42118e7b077a428461f84910f1243ec88cd25507dd43ee0618e81054a43b67f38e7ca14343ec384878907d63f9e26a8e84970b39fc07480df1bde1f860d18caa854b030c7408d0d005e0a943dbc4c51cf63a0c20e92b925ea117c191d2e7187d0a960b781151b524b0c6868103054a04a489c92f31bde068c20f9300854b035c0b780c31d02106c961802100361c4c3df82a51cf6107404381631bde4b8428542a582de04546d480c31d0234341528def25e24ba2152c7130f7e05bc74280d701863a049618163251a107c73f855b1fcd05be0618e81258634340818d63054a05bc73d84c509ba42820b7c2a51ac6030c74092c31a1a040c26e816f1bde428420d832309ba011c3db4323808e00dc03384231cfe03a419147b79d06106c01b8067005e4aec97a845f187e39fc0708561098f3b5c261c7bb0a110c8e2b08fe28587111c24e416f804e05bc61f80f5224505be1618e7d083a0a946b1804701863a0420d92c31a1a00dc0338103005e0c8c739816f251a035c07786e9044e32ac37a87b6864739f420e841b006e019c081802f170a2e047f484c709864aec1f18591064639fc196c45f1d050c8e02380e5227e1bac38a87d3027a16fc191832b065a)) (q (ReplayFast.packedGroup 6 0x101c28d4fe78ad635f27e8c5d70bce0a72396c7390e593e163a9872a8fc31f842078d769eb312047f98c80970f027c04e85f081fb03f425547e18fc22e1a791c0f9261d39f67cb8228970f10646bc4b8585ee00ca3f0d2b908be35f23dbc1db220d1ece0c881951a72333c6be928f1af6104c20684171aea35dc6bc878f877e495a3c1c1631fa11c36353903c8df73e1431b46efa0e60ba483242cf81b646ca163c2cf0bce0b1a15ac61d0569168e30491c88a17195c35e45079ea619f426ec5df0d79124612d82db238e0a82242c3b10635030e061846e88e311c423a860b23750f76327865f06350f5e07a832d81263c92189c0b502df0984050411784b22012061c6131e4a11e2033c14d221900562458825257210d4313848e800b00140428081002a134c24880150186358c0868d0d022a36a40028085005e045c033832d257613f473f84471d064bd461f80e50dde4b5a08bc40d0a0e39f2033c01521da05bc0618d63021a343401b81151b52019c08b929f02de030c6b1810d1a1a040c2408e7f1d0a156c18981290e261efc28543138186358c0868d0d022a36a40c781a31bdd045e0618d63170a00bc0028085002a134c9538c3f0186358c20285a30c4e05bc0868d0d022e019c0818027005a2e0c5c3847b090232ac1eb824d048a0f7479b8313025217c4327870f05060c6c3ed82110b2216fa1ebc0c31ac6036c6f7800502de04346868067020638ec1eb82491ce60c0c24243d7800a0edc1284015802a39f4283816f0186358c0868d0d006e04546d48005010a019c081802f09ba3a0437d8e7b0f060f5c1228e5300923fa43db92bb0dd2111c74186f525b10f5e37d8e7b0f06137474080151cfa141c0b780c31ac604346868037022a36a4002808500ce00bc71d83d70f6e4aec2238e8308d230fc96b86f70e1a1bb493480491ce6092472943d78df639ec3c184dd1d02005473e850702de030c6b1810d1a1a00140428103005e04a438987bf0a0a3a142ad83d71cfd1e0e0618d63021a343408a8da9000a01f4013819326191bee0618d63028e137474080c31ac6043468684c5148d137600a84dd1cf9141e0618d63083646f474044dd818646f46b14015881e05bc0618d63021a343408a8da9000a009c00a8e53048a13740c781931bde3a0c61f92f7260639fa26ec0c31ac60434686816f000a005472982451c76092473981151b5249a40618d63021a3434033816f0e221d1400280151ca6092473982451c760326181833c802b012c00a80c919550f760618d63021a343408a8da903261bec61f40c982de030c6b1810d1a1a00dc08a8da9000a02040428067028e068c7428def031e3a0c0648ed70e5607142ac855d0a263a02064cdef000a01f401380e901c20f7473f40158186358c08a8da9011e141c06d8def034a39e415784dd019200548ae45078186358c08a8da9009605bc0868d0d006e019c3d944dd89ba16941f844dd8186358c08a8da9011e012c0b7810d1a1a00dc002807d00ce040c013878b0f121b6436e83bd01be036473d8e7f261e30fa0b7c0c31ac604346868005010202140ac8e81028e145a061c0c3000a0214269808102de124628b8e80890b4bec0954313a4f2101208ec11d221d05be26e80c28283022c18940c382de37bc06181411ce5030e2428e8102a6040c09d84851d02054c06185071a1a043c2488da88a0f1c7c3df832d0836141a248c71d0e8a1214740815302de37bc09b8067092232ac0d38782892305dc06084908f0739e4193833a865b0014042802f098a4aec1968e7a89230e940dd448582de37bc061857920c200121eed245187d0c4e06c80ae82833c8c00282491ca6093471d81d50186019c19781410e3a1d0c8a19163092105060818140818705bc6f78005020639fc061814d02a2343473982491ca60c4c791832f02810c4e002824d1c7609247298085005e1c7439c83131cf6164c92f830124210c4e90883df07c60c4c152c60b0b35030e15280c31a1a10640878da9008e001403e80670206009c5c18b8707ba39ec09d871b0e2a1c0c76b925b227e433401c8e7d187e3c9405c8cab1c76121c242846b0df30a0c2f843dd854a011c033810306464862152c419000a01f40338103004e039406f8c3f19563c9494d826f088e04ec38e87170e721dfc1528e53048a38ec74192cd1cf6164c1e9801503e10a960818b8701be32ac0728c3f1706030c686813b0e361e3c38e8739000a01f40138f2504de02040338e83259a39ec1528e7d090e0f7471d90b9060204d2152c3bd2559030e01b804700ce1be406180df1956039461f80610df21cdc3c7816f1bde001403e8103004e04ec38e8745034e39e474192cd1cf61e0c729824926220a923c1c00500fa009c792826f17062e1c3c18e3b07ba121c9398e7c8f07019c0ea859303e11bee002807d004e2e0c5c38f2507ba3a0a152c005049209147398e3b0606445a0b7c04700ce053c0b78da9021e343401b82a51cfe03a420c92508df31c6c3ff42a582de36a40878d0d020647fc0a7802726161c6c3c78037008e0014040808500ce00bc1528cab01b643c476b8e7b08264bfc74042a5890239f41528e7b08121be21ebc32d07bd05be08191ff0e361e3c86f8cab02de39fc1eb80610df20a9473d46f9a5323a121ebc16f1cfe011c0a7810323fe) (ReplayFast.packedGroup 6 0x4d4e25b86a509e606ac9a98ee2a6fb063c691537b808200fc18f53798156312a9bbc65f0d951cc63e0817725cd0bce06a82c685e30bcc17886d70e6207ba40cc7c910314dd629f86bca0f320247c99078a6e7154c35553718c463dfa9b7c61b0bee409a9b6c0d503714dae8838800a6d3109428d53678caa13e2235c397031611aa9b2c6931f494d8e21a847287cf108c1f34fbd9f7a04ea988cb8726214b2e96585aca6c30dbc81f50878c2207dc843535f884a0f9a9aec49509154136349904ca6b7010c02085a0a08f445421390469c1b30ac70884491c194d663cc844aa6af1d6c4105355812e02f29a9c53326a317a4335481385da19c4409534f8836131a9a6c18b23314d2e250857ea5f74bec1a7453385ee14ca9a4c17d0a554d1e5c2866aa68b19c434c84af2609204e2578812a4ff088c93f5343832630c29a0c18b06bd4cfe317848ea67b106424e52df89424b7a99dc3932531204e34788128e831d04395434d9e221f04258817d06994ce625b8ef50ada462a99bc5ef053d1cb639681f2a66b206c7b45333885e113a998d07114514cbe10c87f4a65b18342ce532b8932038431b85cb089d4ca67ee81c4a64f182c2cc5325806e00ec26753058b064c12088c111026514d621f8534a64710fc7d54631879e160421785f90f321fbc318844aa62710e49895321899219363d6864ca63f12dc335531d87b616621a6c52b0ba60d327dcc62f1f714c6e002818f032a36a461f93198126063298bc17d25cd4c5670681951a3d4c4e250862f0911200e4018636a62304740c6530fa33212f4789530d8f8214aa985c18f1b654c1e6d9920b1a354aee12d92bf25763d7414e53058d162022981c74d056208542d7527785ee49da980c42507bd49de12e9276a5db10d497652ff808200f414d52fd886a11d2841c67f21054bee32487eea5ef46d40db52f58156181c13c40bb81ee02ea979cd2518a6065470a52f182d643fa977c25f05ea0dac1b052ed8942123a974c26506bd46568ca8f8f06c1166e33f859a88d70d8c2f385ef0d96197429c445b88b611ac2f852e789624b8a972c6fd0f324022971c42f0a554b8604b80b8a5bf10d47d54ef781ee02fa26ec4dd06c1166e30585991dee166a96ed2dd1bdd4a9e2cc92a707bd0f061e083dea5bb30fc0c88da8a5b3105c57f52d19bf2344c0c78daca597014c2008032a593179429c4f6f9ede14aa961c0f906594afe150929b058d4af6258852aa5770a8494d9088a56b013c02681b8a55f4ae42cc4f65a35a3d92953c0850416166a952c5fb04f14a7e34e84b1100d4a6606a81b69def080c77b4fab8c5e3eaa94ac26507260d8a2eac42f0baa1fbc7b987c7102140867fb84b30aa640844135281812602f28a5c2f52296043c78090e10635452e17a916f041a0204126914aa2e3193c8b8503784ba40da93fc6290b5d49f61328f52a4f717347bf52798d12279a7c8c4390a6914ce33482f91f2214e225fc5330a6a12fc2228032897b12f42218530a4ef07fc0f3527384be0a72938c2550c0149be25b8ef2a1c7184c8d190e3054149ae34d862304b20e043f7876f0f8e0d44325852aa4d300a412e9172a30f02ac61b4095817a02548c3474b84aa0b5477886010e962082813d0271efd41ce8398fbf100145d61759174a29b08ec8a6509f8b16427a009c0470025445e2fb9116a4cf0554977525b82d649ea92ac04b24b542d630790b4a083154482043c780a60f1a3cac42f0f29448e3449122a21b19fc8864d7780f643fa50dc41b1aed285650a8a1a828701d40a150b38c1642ca88cc2ed2231464e30d9192a07b103481e4783809e1e0a928c15724d1492606f90cca48b038c933522381be3fca90dc41524e548660a9926a8163037c058513b82aa44ea8acc15322b1452611b9148a2c308ec8b050b982ce42e2283c36d0a0d47260b89294862710ec1894309849a0c228ddc191244544de0b59136a16f092c85b50cf81be433a865c0eb21951ffe0a687fe8fe71a7c3f951b5812249c28d9c16921fd460e20e91baa2c7109441946258d221892825c67f20953d760ed8f5c9e9301047a451438c5e0354168512386fe460c7b6511984ae0dfc1a44b8585f22e1288bd0272325443e0ca8d14a21b082482584692345441e7b988211ed143ee0be8528a1e33c2c36445c18b82171c8754fc9849e3f22876c24b041542e62748148a0f705ac83d42a587be0a941f150a181f202fa83dd249250d40f626a83ea8027004c92d80030e3604f27ffc20b20f60832162c267058a026a7f4c5dd091d3f9e317848c9aef090c6bac15f0dd934e60978135004e4a341028f248fc303dc196479d8f3a12723d9c5e70bde124a1e6c7e11aea104c6bd84111af215dc1e68c110f661f846ba84131af60194203851b02e235147aa87251fb61f846ba84091aee10446bc806109024c1464043cd8fc235d42088d79079a3f9c69c47b3879a34e43f08d75082635ec2088d791fd205c46a287b318223f9e6be8f5981f2118c87b43cd8fc235d47ac83cd199e104c6bd8407239d3d663f08d75082635ec2088fe71af10f363f08d75082635ec2088d791fce1f846ba84111af2101c6be83cd226230421e6c7e11aea3ffc6a2810700ca10246bb84111af2018404683cd0dfe3d627ffc7e11aea104c6bd81711fd31f846ba84131af6)))) (q (q (q (ReplayFast.packedGroup 6 0x10d425092df10ca262c4318365206650bc77391a70bce09ac0c18553091200cc1fe89968c6318c44c58731141518c6834942f1ec62632291d3d12876148633683010cfa41149e8851f0cae280c516861b0d1241a44d583830a42290c21a84a106ca232c4668389206650bc8d385e704d605dc0c18033091243c41fe8a6c8a430d9428e84470712152475a451f8d361604290851f14b2280c258861b0d120dfc176880910521b242a9909114d91486318851f8bfa160429089e724f20dfc17685230a3e264496f8a328a43186c2fe85590b0212c47fd881d102a1f0476d8f111fee14840eb925d13ca4b7c4c046318b6a2a3a290c381234a3dfc36386450a4247d2228c61b0d8d0ad616a82b484e741a450741d790361e1c40e87990dfa12c42fe8699079e18c42ca8451099e13240eb85bd0b7609cc0ac81ef0e7614229e8c67d0c9e4f44a0b8a92a7a3193ca0b93d095c7055457153d1a7a229fc52d942b145e12c450290451ff6206c34c866d05da4f04836868f286f2a448488a6ea857235446890450cae193c1b2838906b6469c1ae85e704d6060c01985b515220ffc2d653d1a86e19f433686550daa3da440a8f1121ca4b9c0bb818b135a28bc3f98a04a08b19fc4ff867f208a28a4176942b0cda50dc546868927a1411633f865706ca41148c28a76a08b19fc83489a506ca2954a15866d0cae193c1c4903306ba179c0bb9045104e3e8c3658a8ca87719b49d3543987064e9aa1bc64f282d50d61b291849ec705dc7b152e7a64615c43a34f63a5ce3d8c80f46c38c4609641c086c3211550ce01b803b09a146161c49184a8630ff427c542f86ca0d72398d01f102a1cc49ec542d8bee3e72a15c67f0cfa2a2a878c55321e21fe2a14c2ed1405509e2da8a8aa84b125c78653e78c5612223ebc42108091f563eb87d51f263b6c9f386430d89508e21f93f48f2b181c0558794a6bb0fa49ae54218aa21a1c7d8541f81aa3eac78a84a5080950763438ee6a837098c7dc46ab8a9e1aaa403c2e90cf2201aa0cc171010e1084213848aa82f0e4483b5415805200b40c64fcf81aa10fc78983fd1e290ae612381e105720892118c2311f9d44be38c873f225d0a3614687e08a5b19ac08e852d0319504e14391aca8231094021804d01e23f22096c1690259503e272848aa81b02f4940826b06c1502e2ad8e989f6f09947db5409885e1fba888c2312221501e1cb919aa63b182c98e414380da050a8b6c37122d941fe352907e8b2b19d42ca50878d42421a184c1df0611456e024915a8ddf19cc3774d379a6e38da46cc25911b150163e287cb10123dcc2e8834e84c30dc4130540383c208b2a00cf9704554ffe16992f4a657039c99553fd8a961d1a9fdc54d02fa42129fcc53f08cb183c232535b8c124d6a9fbcfbf0fd14fd606a8f1488cb0dcc23253f39f7e3f924bbc37d12ed4fc61c88624a7df0f2c7b853ed87224ac27f2c2ed1fc943be08290eea7d709641a453e18d2a4f829eec0cd02013c3e3238f0ea79b152c29a53b7892e17e431b494f8bf2253a93dc5590da93ee63528fb8a4bb0dfc9d3508185da43aa291c2ed0d3e4edc08b882b0a4620a22e1d25d0685148e40485232349147e30190811e52170c28f88151db63c4493d51a58d3e188c12c87eea21b07fc934473b8f7e1cea130d10d04124f3413091a5076a4f727e1c2ed0d3e153c2588fc2a79f1a849e753e981aa0e3416d862f21114f660e793d8a7cf153c787511183aa44440f953e581aa0b2a9f1c6470a554b8e0be92e2a7c3100c27c53d385da4f461bf85c11ece4f449e953df988e37f40c88daea5d701f4975428b8d2a0fec277427d84fa0a2c2f8527ba4f60d42990c581079e4c829eecb852021045e3118116a7b70fa49ae863685df161c17786f2a7b30e3494c518984be46229ebd25309e5100625b86a50d2a41fc20084eea7ab095416a92f4a7a7170481353d1902a17347888f6ca79f18bc843507f8b1641fa9e6c209209611a414d50d5904e1b7c7fd4f199e320d222e1d0d50b86172481353cb828a146a9e3d3c721194f260928d24a78f197c83b4f4b849e3d2a9e2c07b05c945be17a831f021e45ba94fcf93096214ac2e7929ea787062c2a153c18b0241947fd53bf87fa0f229dec04f009a06c29ddc51b09e94ee635382651f714ede1c19370a2db0b6c8b653b58c224aea200c2f70a661004789507f896e41fa9d9c4390a7e4dd432a8530a7634a0477252bb85b64aea9d7c2570c36448a9d6c25722454eae1118f12a11f18a484753a98ee60d429c4d3891ed14e9e30d9116a2db096c8b651f5a3ea0d429d2c17710093f0e7e19079105217244044f8fa41604cc17e835c824702ac97a819b0332039c09181c689ef062c7c784f6a1ab1a644038809104e206c86a4f0b8ff23c2c7fb53a3970e063283cc69d0d8220a483c8826a743100c27852fb84ae17ec97d539f8a7e3bd2963c093258d4e761088efaa6eb183c9ba520585d6095c0f6834f240a0c1a9cdc211273307b468050eb8702188c12c90eaa72f1e8c24e539590121f14292539381aa18bc7d593918bde0b329c7c725038d4e362f382a0a1ab43547b3538b87b60f229c4c8151db63c448bf50459f261b7c82292bc9e2f3c5c7b4538784b20d3a9c2c5f50fdd4e0e12382e4a70317bc221844523c600ca9bfc6bb18cd) (ReplayFast.packedGroup 6 0x463c3488a83045a08643578e53103a0ed43a4831903d209da30fc61f0cbe40a48c78a86a053187c4fc8721150a19cc19889610c0a0dec45c88b70d120e0c4d0826522863de41238edf2122186c8148a630aa6466c539501188860f2230fc37b117222dc30f919714e5187e30f89f8947b12cc2a9941c8c3f1c84542833112c23bc440e87a90fc618141bd8a3d0c8612cc5319011150e0e0c4d08265212203548a18f7915060854169861f27b6169a808c4b327da298a51ec2e90e422a1419889611de2206c339869920da2a0c51e868927e22a1a51ec69906622584778881b0ce60ba48368a83102a1f04302837b0dde173c312852b150e05dc1c1929513411c863678a870e4226841c189f88e430dec1b491a70662258445c88b704ca49f48098fad0cae0bf40c3818b123200cc3908a3d012a02ac2a18c528e4324644e7833112c24c7452890a7273a2a02198d07b150a0cc44fc86cf150e0e0c8414331866205dc3ee4331a0f62a141b79011150227e4306825f0d4e22e445b833105c20e8c8d3835b05fa427c54182db044a415c4d04331a0f62a141b783310d9e2a1c4fc86891f02209c39083351232097c78180a3033206f43aec38907750cc683d8a8506de097c1c4835f02ee0d6c17e82e713f2469c8088a810cf6183482a89cf0d4e22e445b86cf150e1a247c08829104e1d7419890d52576268410c909f150543569ba8a5114e619e494f50a78266482c853507b93f241ec5439055139e19cc7b488151db63e8c841d3e9134141ee82a89cf05d219cc34c88b9116e501c5398f691036463c349869114c647b4541501186ce40445439055139e19dc12f89f905d21a24776838914e60d7c0bb93e913423e8c413929f14a140461c593c686d70dac97782f521064bc48085055871240ea822c09300651dce34489f88d631a9498f468b8c96190c1c087731b2512b6345858305da1ac425684b314e610fc29c81771f3b3e747b346b185da1a6437986b0a00b2a1c27e8a6e9ff306d404c81b89fef0424020803f06393f0e25191f89f7f042417a937b20093e86084831920f60c7a101c2031e9216ba7cecfbf069d3a4e74086bb1d253e2e1cd92b0846301241184ef3a5921b2a773c1dd04d939ee21c853b08dd38ae40d901e98b70ed418b4a418c4e100c9f081a90925278698a8c4c919b45043b08f32918f4b7c4f0488b8706409a43fc3831f4109e63f7856701ce038413c47ef81d6039413c467f885e408233ec3fd09111946309846e8c6305f42a78f8a8c2b095c3f4452184ea39ea264c9a11f4627e2216c98106fe262a178c8e31f4623d2139c4b1079e133a0ebcff91c8504269e881090c36075c93c90450cfa296486a8f7e83af4f4408489e707060dfc1398990821304240eb93d105e226742168431870627d2216c1d7021214844fa943b27a10bc60eb81090a424f4433682f1274e27d2178c1d920d228720ecc37f13e904269e8861b208a148432a810908723fec40a8edb0a723bcc0ec82f10d0e3dfc0c58a23068f0dfc4fc42f183b2411432a81091de6298c84885b51505076631893d10aa241142908655021210e47fd88151e2214e432986510316076450b86c3132e44a44ac911913dd076632a8109087214e40c593d10c364114290866d212216d41a391171401042608493d10d7e19f493d41098cfa19549fe93d10212186c26990450a4217f433693391ff6207440d88150f321e1c76d81d91efe3e743218a41118e230c48f83cf0992133c2de85bb02b2131c24c80a908a50766822852102124ce421f93d106f6076431782f10b6a0d1e515837f14010bc633f867d0ca61944132903b0c2907668228ffb102a3b6c2da89a71f462802084c52127a2411432a864f119a407c40a8edb0b6a042445788ad14d210fc31385af0b5a14e41ff81232756265a091cfa313dd0426290901f102a3b6c9e881231f460422091d04527a2148430d901f102a1a1c21f8edb1efe16d4084837f0caa193c29c81850312062c51588891116262c9fa927f20a904269e890450c3616f432a90e5208a148480f881d0dfa21fc9e886870cda1a6c25793c110361e1c1e784cf0212205476d8f7f0b2a207c39185fd0b020c040bb818b13be23d43a4869b068e1fbc218842d03b200e436b82f10e4a048a466c52127a21a6c822866d0caa28e434384af087e14e40c593c114160bb44f245218c62075c9e8867d14fa316c542867d0caa1a6c82285810cda10fc29c88cd105214845368687095e20240c594291459233630d88cb119a148453686871efe0dec8cd8a2d07024b9c4d54c5ba08a19f49e885510a4229b2432c1a909151cee27e8a6c8e630e044cb4631a7a21afc33e86d50cfa075c3188a7d27a2186c82290d503ae4f4436086458d1227d2318d3d10c36411433f867d0cda195432786311052209c3c386df0e8e3bcc7fd8a4312420f3c2da8521151e29b431384af0b5a133c8c185750ae238ac8dc81952536316a318c6c10d121a1c318933913dd18c67dd8a0083af4f440eb867d0a29148e3448fc28a4316d48488a8e8a3f1a1c9b941d7a7a2411433e83010cda147c29081d704e6279ca1c899083af4114290866d06024f442ac85230c363fec40a8edb1fee075c4f789e520fa493a291c521096219b4180867d208a4f4428f86570d12148c1bd83830c62)) (q (ReplayFast.packedGroup 6 0x427c5b986670b16194c19a80cf0ec208645ae831d060623a2067c0cf02b62142067c0cf23ea2c02067c04f043600fc0868f89247249d411a80492482033c1688ac701b621461dc8b4485a302440d18aaf01c22d12067c04f007e04347c48089046a012416891a50122033c0d18b21155e21445a281911f650b465e18215009217842f58ac705a247b44289062a483013c2c4858f035e06940d58ac720022d1459080db216e490291cd275043600fc11a80490bd217ac2c4858f06560c945808bc3009e04347c49239035e06ac0508b45158e2c8485b815b24d24906925924120c549d611a90e916020cac8748b0100ca018491f840f178e1204563912f818e44bc380526981b606bc563421b866a1d8410d832507462f0a874c40721d2103c57dd057178d1d863338653050e0c6c57d421b95ca055c11a8b5d03aa0c0c10d873d0ec20cda91cc32b064a2c040d28bc2a4030a4c8da51f5a3ea0cac11a833a816f024405b51f586561d8438a873d23ea004409c4f319e622e628fcc3c7178d3cc67988baaa3eb08d4195821aa3df0b4484f82cca3db162c2c780c524ea0a9c1168b72a3d7036c0738ac0a13f162c2c7824704513f3684f80511f9945fe8bf8b389f9b17842f583931f9a427e333909ea34b00fc2c7858d0132043c01951978bc217ac9f24b19962a2bc41958b18a2ff47ac59a51778bd6199c1d183af06b545b65488a05043226b288bd11717a1441e8838b46a2a3106c20c8bd8a28316242c691eea22f16945bb51078b4a2cd2874c41508362f2a86ac58b0b1e46c25b1cbc70b262d7a56dcb63098a2b6a84fcadf25293bae946812e95bf060c0c38f88936f2b7c5c7497792ee26da56aceeb032a064456a4fa98b12163c7d45083953e2cdc13a8b309dd73bac56b507b88c20f8282bc58b0b1a139c202504796a6164c5b9502fa4022cc2814c30316c5402e068848e95bf2b7c2628b889f97162c7e58fe98b6a2a427e5c58915190a1e2c4858f050e3ea6125820c96cb2d942c98bcc9edb045491c4e4b8606392a796c92313b2049452d4ef381c205540ca81c29ca7109c7e54ddb9bb637e413a8c309b57175c7f44a878bae4a8a542c62b086a124a541cfab068e4fd225fc4bd1e2612fa540d06726ae0c1a539c2f528691836306820124d1298e027805309f129468058ff29483494c94784f09447411c278446b831611ac32f86691de50f4602983d093f34bac1dd49cf85ea50ba4d0c36926ea195c1ad49618c221af2401c6752641188625b843f1481080e17484b3260907fe0ff82028563188415845cd8c4618e22e3c25727fd14561d78fa8899306546254349886a4cfa198c5f90c3a0b5440192f484ef13244b08349150e186c28a85c714e60cc4542861103ee09dc511825304b23ee44d0451586922a1c13b85cd144513261a48a870c3609dc51182570b990d2619884c8868f107c202433184ee288c1a389f905da14544b0860504ae1abc40a8f1106620d2228ad08304ee288c2fb86af102a3c4428a491982121a942f48445268d18fe35293510a71171e13b8a230b8e096412b89a127d225822e3c2771446171c31f4773896240ba354c5812709171e22984c98d9e2a12229c27714461dcc22989cf0ce60bac48c817d220e13243e4827714460d3c2e385d304b21aa429589a1150e12cc8268a6291732054357477392c224644fc8277144605f430282570d5a1fa2354c4c90f9209dc511852b0c8e49ac8414453868e09dc51183710d5214741c88453150245b42a289f913420df475a44538cde0e4413b8a230d3e4fb483b8a6313f21a0c25982ed2781113622985c5089918fe543861b0b9b448c4fc4347868e18144b0908304ee288c54386c314a10d1e543827714460d1c5438277144618fc2e689f91eda1ab67b988210d5d18fe54386af102a3b6c3b98f7e8c731ab431c863f21d118e67bf86390d591f7e1bf91928a2b3f944fc44c989922a142fb917689931b3c543827714460d1c3678a87105a1dcc7c044ad8d1245fa198c37b04ee288c31289f906fa26849f4896104ae17ec1bd92b114c609dc5118a8313f21b3c54284ad0ce22942158c37d1fca08643ef82b084ef0cc41c4851509923eb44d089f9150608648a8822d04ee397a45bc1090f6e0894124831886630e2445b8a810a2a132413b833112c20d741af865f05ea179c8d489cf03da390a45bc515099222e445b838922a20d741af86570cbe0bf42ef85e704d616642d683bf00651c8617d826906c513261b289cf06d22a1419889611de2205476d872107160e1c2648a868e430d944e78369150a0cc44b08ef1103a1d2448c851504ee1f644d083af0762095416a92a50e4236aa3ecc3af1ef11c860c88df08c3f083418c45158a2a062c53945158a2a2a1c28e833112c21a9c1c586cf150a181430f835506ca273c390918f0c9e197434e866b1e5a1a0c3498a8314c627e42c184b30ddd187e367838b04ee151475a45158a3a187c2a98a630a2a1f642a18435116e22e40c1818706d20e248d3803320060ff452083c915060f6c2da8a808fb3145413b838906d23ad2390c9cf04ee0cc44b0858f0b12084454081ed16b5187e13b861f104e3e4c0bb908514a1187e3ec89f884ef187c4e7906913420cc44b082d506f640cc134825306ca0bd40848721150a18144fc8383150e) (ReplayFast.packedGroup 6 0x194c1d886bc814f2f34056800915ca0ce40538bcf179615743a940a7979e02b41cc8bcb068e0024572865b0cca199c32980a70a3a18fc7ac8aaf073e0b44563439f809a46921a3c4d309aa07ac5e342d1979e4a8487c855483d7162c2c68346814f0e645e580ad179e0024572865b0cca16242c792530a8a04f458091f509e607dc557804705a2054c28488a5121629844ab87bb014e3b5c11781eb041a2d721ccc0ad00122b9419cc427239d04f62318542815b02b45e48bcf00122b9432d86650cce194c2af855b168a2f2c947813c815b002457280ad168a0ce48d98b2086730024572865b0cca199c3298177027b18fc09e421b82160b4409d41ef821a00fc0278f890bc217a4048848e827b17a42ec914f0a8a150c01381f708e6416c79240ad80122b9405680cf829e494c58040ad979e2f24074800915ca071c39287290e2a1ee40568bcb24c200245728103021a2c0416891fe815b2f245e7800915ca105c28482d1015a043458040ad979e0024572803f0bc217a41688b01009e402c7c4402381d20024572810f251e2f2c0ae81c70e521d8c056830100463cc2056c00902662b92011c15d0b16163c19e822f046a08a45b94009827a2e640ab8023001202b45c481ef155e00f4067821b168a485c0738093179a3d645e48bcf0abe0ce45e181c723aa1ca47c48763022a0cdc1938b00867302b45c4821b168a039c09e8b990046002490b81570356071c5808bcf0e4a0414168871523fd086e1d281ef155e00f405681210bc219942f586670b16163c2c6821b00a2059411682cd0122068c85f421b815a2e2409e8b99074a2f0c0f78aaf019e0484333865316e6465c1548325090a25b20f7c023001206543a941658bc217ac2c5858f0342067c166822c819315d45a240ad804600240568aaf032a2142056c3b9004600240b29216804704f45cc8121047e08ec5c4876116b90026011813d1732055c0048b01020a02b455780cf024e23a406440cf827a2e642c4858f06020c0c5ae8bab05260842056c009160204140118bc9027a2e640ab812101ca03240938303015a2d72064c047027a2e640ab80370e1e48fc76b400980462f2409e8b9902ae048401b804f01920e643b2870f073e002456380450dd21ccc10d8b5d060649440938b21020600440f7880b155e09d45c480cf0671202e2c7858d007a411210dc023179204f409080ad8ec218d45c4400980462f241cf83990e1e0324027813d1732055c01b85890b1e202c5c4800916ba01047b68b21020e049c180832104222eac5b9826f0526086c55786f5015900261cc870f10162e240118bc9073e0324027813d1732055c01b830324a2049c590800900223db4374803d0e662abc13a81ee901704f45cc81210ec22d7492881a916410e6601188e907311c4612382bf1f290e6601b80231792032409e8b9902ae3b5c0248b73027a2e642c4839906422d74181883487330484333858b0ca63c8418e40c9880e105c2058afb1795008e0648b21020e04f45cc815700460c0409387110e8a04843338653063a0c6c2c58f2116e63d1c5e1880b07322d12405c0c91642041c09e8b9900460c0409086670ca60c740ab81270e161c9c3b091ed1711008e0648b21020e04f45cc81570046049c3888745048604f45cc8157067902b604680e30159008e0648b21027a2e641218157024200dc32d86650cce19842c4858f0ca60c0c5ae8bab00821d84011821106420a4c5c4826f16e62abc071804910161bdc376912121d22f1c2409006819303243a9cb4507622eaa064c13d1732055c09080c901ce038406d8b89155e2b1c3b0803d051a01347b68b95179e2c0416890ee819304f45cc8157038604f45cc87290e561d4c0648b5d23f20c0487051f9827a2e640908761171208fc0ab80370b12163c108832104de2dcc89082d9178e0aac2408ac6a1c304f45cc812101922d743b08b89047e1ca4393870b02ae00dc0938009020a1bb48748b0081931ca43b181570476032209ed23917120edc5a28155027a47b48708728a3db039c0e150e1a4722e2412083b7168a039c0aa9269006e1c6437690e923f104f609e91ed032a2abc7ac8bcc82cb0a345d5413da4822d1409e86f516420594557819321c20ecc5c450e181c64384405524196420594557813d0dea46ec870927517550596590810724d204f43859241168a485c0aa81270602481c5ae9279047a059293cd1ed00c243a420791f9178e1c6c3818481219a2b1a934c04924d105965d5816524eb0e9c5c44165968a0554590803701ce1bb43808165158e492c1559269a1aa2dca0b2c037168a055407386ed0e52485c01e91ed02421994333858f0b1a01340488033023e05945e781c50ab215745e584270a3547b691c91ed171149061d48baaa1c316242c7826f04ea43845ae5239874e2eaa474cbc9073f03ac06f80e517122b1c55780b7175504f686a8b7311d22c040a68237006e012438b91f90dd204f41688bce827b04140a6813d065e2f0c1ce839f171147e6580858b0b1a101c2078bc7080a134c3ff51f5880e196c33386610b16194c5e5840d23f647e21cfc0e7073e2d128f6c635179123a65b983b5171208cc024803721d247b437480e711d147b60aa88e9876e2d12168c4d30b16163426b84db17961f5c5e3421b809208dc37440cf95ca))) (q (q (ReplayFast.packedGroup 6 0x1c4402a8009007617ac2c4858b16fa2d9c5978b0d17ae07541de85930b4a486c53a878b035e1b641b18181144d0506048804d007a3e240819309015d02ce96a813a815f04dc02e8061001212044748bd502760ef496a400f81ce03a48f58b21171a02449848b90801b103c76b40098012458c059800d001e08dc86a8b78801f0034059800f015d03262c4858f16d242dc92140af801a08dc05780b3001211d48a080c903922ddc2b0814083934354059414180c6017c11785890b1e435456e8aa32486481c106830104de4412007c00f0b12163c85b90d516d102be00680b3245e003e86a9242801b02cc00484752282454406485890b1a00345ec800f246e05ac55a90ff1652089c9298b06801f00345578bd3001e0324004847522822f6407485890b1a1504576803722421ca41f2846903922ad2007c00908ea450405980c9075648a2006c00908ea4504064848d01920504059800908ea45048a88aaf09ea05742c4858d0c3e00dc37480690dea1c2c3c983e5001211d48a08aaf019215845e8844708d22acc0ca80af001a003c89d84fd07d5187e06481410ac202cc00484752282454455784f502ba0cd42c4858d244a48dc0b583e514c2187c55984470dd21bd43814141801216242c68b4508ea00248a0915101662abc0a041c9819206540e4414189ea03240ae83350012450402185890b1a20cc1f28071010611a491d861f0dd201a437a87a5093a2f44559870314c22c940ca80af02823c6c56584d91eda2c12381c1912565187e01b8039006a2a9c54c44f5a1aa2c42246c0d7043648ec04892cc8167002423a848d0166032430f914122a216242c683e52306111c2348ab1156a2acc025856101d213d49298a99006e2bfa27acab100962ad432d866509ea2a6c26c88ab098d12362f585890bb2162c2c7822f0482090c11e823716fe2d545b5820d050e48b2059c0b30192187c00484752282454438180c901c200d40048589091a06448c191410b12163441983e50106111c5308aff009647f49298ae694c32ba487f8b24891b123406447038166032407080350c3e002423a914122a20654246c83d1fc502ce064861f001211d48a091510b121c0c912848d173e02cc8c18bd28167090c064819501c200d4004804b22421bdc01a86e90e1616242c7858d10660f940428447015e02cc006826f024e0834814448d8192002423a91410e0648940ca80e1006a196c30f9151008619942c58561173a090c5308aaf17a2012c89086e90dee1c2c24684fd15ca20cc5658071010a3db48fb84f5222e29a2246c5e10bd2019c582804f1eda1232557caaf001129860648195001211d48a080e1245629845578bd094c3023401a85890b1a448437b8b45015d1c0e06480e1006a187c0048475228216242c6883307ca460c041844721fe48ac0468191015e1bdc381912117a615845e8470396ba090c91344758012298400485890b1a176438185e908ea0f92553caa1245e2a9a5aec243047a2e749178b608733013c1cc470380121c0c5ed8bbb075e4852598cf8505b12c8607380e115492c660ae814f160d2c46025804916e92c0e4b68bd48c3f0574298c15b173d086e07492208193002410d80c90c3e458c1d8865b0bd219942c58531034e068c0cf84f3104a229433385eb06b6243c52e8a1702fa2caa57dc90f14ba27bc50b817d1631187e10d80c900120ec41db83b90ca6010c2f586670b1217642c7858d15f648dc41992110542021430f4afb8cce194c18d8ac515af2e545814ac58bd616242ec858f04222c7415040c9843603241d88ac4843700240648abd0436487c5a485890b1a2b5c0728a9f246e2d3256bcb210e222b5c59a804916921064598823d00722bec3758743076a2ce459a823d0b12460c929910721e62bca57dd1631696054c9298af295af2d2420c8ad715f62a7c072921f1622055c0ac8b3928222d2a588cb2116621c4459a8049047a00e402185890b1a1ba437a8b5d16222d1496b4b5d8e222cd4026858f0b1a02647b6803315e6040c8ad832f035a2d025a2c44707c90a363328667023e0a3459f4afb95f64a6a590c21b243e0a1c59f4b1d8b1e163402680910066199433381a3033e047a581c58b249a2c72580c37f1f952bee2348b4c95cb16242c683e517b6111c234814115652b1e2068d7492db2f7c26c8b0890a312bc26740c981920024428896c955f16248c1496d818217a42f0896d091a2986211883292db17ac2f480a10086196c2c5858f00a620948b18f0890a3030400485e10bd2123c381c5890b1a108c83d40c9818200242f085e90192214438180931e46123a4abc3a50d9523a65f18bd509b62c22381c0c1001217842f4858b11d20674249882509a62bbc55b8b090ffe022c06c871b0e063fca474c0c1001217842f49141091d22968e688a509aa135c58148a597a6136c5834851818200242f085e90436123a405c04f022a202a10dd14116990326004810f0191033e2f0848e819320cc041812e814f08a45bd40238842415a004cbcd014e032405380090ae22f22004c0091642029c2ac8022801300245729253179e033c05385591602086c38a87250ae22f2407481c6819f00240678ae4906b196c332804f00a613d23a9c04d20e912160b684270a310e660868f88868f118c85042d181ea3c94013914e815b) (ReplayFast.packedGroup 6 0xdcc444831706fe00f402080431c8a3abc626839d0a411c3e43786e110751c264658399873222fa310c1251075187e0238fe08a4f188477245158c863ec2289c43508ed13d62c08fde891b07b48c343a786ce0e9a23acdd90b2638921a5c34b0a4d0fae67d93431b3d0ae61ba82b887cb05f4902438f871e23421d9cc0519de064466f43ad82b634621cac69321b90e3e1ca889d11121a7c43e82ed071e1b3c82688cb115a19c484584af10364c1431288c4872b2344316839504ca01d4039807700f2189428a876887533b5c3bb43a785b64bfa1ccc67b26b50ae612d861123c50a3e078938283ab01146418d8b090207546c8428d9662071a0eac1d50c6a3592143c18305fa4a520eac0491ac201146418b0d161e362c0ea82b9058107560248d61008a320c15f824701e20b941478d7e830300d40229208816f3d7c8448224816742b40849286815b09fc81c40618bb202b2008c061016615f400880b303aa428423191b5016e0602113c32b2555075603081d502e202cc21382270cb6199428983b90302086e24084f883ab089c10d80b300c2004433385890b1e194c8fd81eb050e2f7c5ea896d051a42dc18c921103aa291a146c061044e0a1c10d80b30022035c0c085d90bd60a7401e86670ca60a3418d8ac4851b4a6c0b4849f1a710a1e1d88060844f07dc05980110cca3d6423190e50a8d086e1db806083032e4406e8ace816702cc05bc3b900c102ce0598061002200f458e80b682830f1c24440b3802201840598141021e035c0138f2503ee17642f48009079602e423785750cb6199433386530c7e15120a0c1690cce16242c7865300aa04c405b90b7075a0c62059c061002202cc02a83b3016f483c56080df171902ce91780610022035c2f5802707520ecc40640618022003c030800f016e0044059801100aa06ca05bc00f0022050405b8b488283004400780df01d62af459b8055073e0a3205bcf59169902ce0139309169901865a480df01d62af459b80b7167d015601e858f0b1a1d4a008c0b301c605040c091fb03d600445c58af901c62e3c26c8009077a03645608061073e015458b406181c600241e589b7120202a49364011830205048fd81eb016603640078009079616242c5821b0022427c1d98af3157a2d2c59a9107168e0cbc26c8b4114ca40bc0d6922f15aa2432008c21b0166036400780110e220ecc55e4011843606040a091fb03d6003c02e806100be002411383b316962cd48838b47077a13641f792c10f22004493142278436003c1d98af2843706040a091fb03d6003c84f821b0772162c8838a008437427c1dc917e83ab00242c48adb098a2b4c2c98a66830306040594141816605040c0c0e5001e2d2407183b9171905060ea80b301c603645608481030205c421381410cb6199427c851283ab0ee40c0c0b301c603640078abd166e12040078711220e2d1c0268af3084e035c00483cb0cb619942c4858b16a213e426d8a65114e40bc7e4824b0ec205b472941418166003c0a081810af215ac5a6418181ca003c2bd8b488283196c33284f30166003c0a081810436089c0ea8af30ae62c22113cb4b0ae62f7a10dc009079617a42ec857108ed07562ac80e301b2003c02e8061001216242c5857d157a2cdc5a38711077a136488383ef146e29943c483cf0f6a14120c0d231028302cc072800f03d6073c5a440b381662ac40078a9f0282060454b4141801e2a7c24081d481672a6c0a08a99020a2ae426d8009077a02ca0c0c0dd0301050654d821b0281075655980eb03030ee4552414183020fa40a0418180120ef454d839f153a015608580b2801f018400480e101b6003c02a923b152e1c44551848115620ef42d281811536075454e810b044e0fbc89a91fe844f1204558821b89b62ae20eac00909022ac41de839f15322ae426d81c9a5261ffa0c0c0e100aa003c91d80db152e1c445518481156216940e4804d1eda06020e4c0090b12162c02088bb0b262a820c0c0e100aa003c06d8a970e222a8c91d848115621694004865b0bc217ac33385890b162aac1438aa10b2606bc556836314561b2c58089fc80ab03a40078055043602dc5d940af80c2017c3e985be80ab015405781418bc217a424940b380ba018405940af81b6015432d866503d6107c56780af09e615ac89840af81b6003c02a80090b1e162485b8abf0b26107c5678ad120ae2b342ae8acd001202bc2629253157502be2c48571149d015602a8f59009a202c01e80911f12040c0578b0880ab163c0078589216e050424080550e22002432d85e10bd6199c2c58b1516262bc4591921b03aa06bc2d287910d960d8c58f8a2b0e863f2c1c0914880ab02440a08181035e01520c0d3091611015606a858f001e162485b8091009a00f47c48103028212040e486670ca6196c332863f0e2206f400483cb0bc217ac36581b506c63f2c1cc805515ce2dd45af8b63031e089c39b870f24a20602113d25f060606065d783a717350156026803d01223e24081800f0e22163c2c490b700aa018400483cb077a060456e9047031e089c384878907d61354538857716f1089e388858f0b1242dc5a9925116d60e9c5b7418180120ef42c585a5243628ac3c5818116b60e041bf897e8303002401d85890b1607542c986d9030229d20e4c6670ca6196c332863f001e)) (q (ReplayFast.packedGroup 6 0x134c73d88250da24c4c467934d10c21b0c4434851913619c442887871c55214601d803710a12a762da88c2949f12c49924759860e1d6413d445b8c261a9421c853b2176293a1f0c03103ba116c1f048cd82a20c9c46640198032394a54dc0191f992a6600c8ade9233006448c43d180320f4225fc019097d2a5e00c8fce95030064a0c4a7580324b2a200c019080129c600c919484c300641304a6580323c4a27bc01909ed298600c93528b3700642cd4a4f80324c3a51bc019233514ce00c85328f0700643c14a2780322e124fec0191f9126f600c91d6936f00648b4497f80323c224b9c019218125b600c900285bf006416f490d80324002480c0191dc123a600c8fd291a300647e3476780321d9a465c0191f3d231600c8f8c917f00647c4480f8032203a45dc0191e6900ce00c8032810f006404348998c462262216c42d07060e044ef48b58032109c7e048ad82a204e2453c5f926551dce34e8772913b012c5634231807208c23eac54f0fa9226634390f091271a9c7db468b8c461a2a444c4351f8509ce33a8272824f0534093488388124b6a069c44101a50a3e15f828e88d70e5c235487d89724efa43dc10920a11c36084870c8633042418c431f82120c7a18dc10906351a06084868083ab011c0ea48798d3e4bea43bc25b257d21d6084914a8ddf1a64377483390663ce2439c10922dd21be339936a90db17749c0486ba446157c9944863862a504a093c105024d217e14487e08e071124381485b93b23cb44b59399151921663078f3a90af19e4852485380da014c02780710c9e19549dd4295986238cc2248e2885030a5414082c0863b042418e484f831e4942424cfd90a11211e4238c63081a3172423c40b082e317a422c593098a26f2421c24d0622464489b483b882200ec074815b0dd120de01a80d90db920c60b693688727035431783932031205e3428a788eef19c452547698ce6205a3a9d19925351d3e21391328e070384381474b806e00d45fd40b382da02ca3a1c23506560cee19d8737a55204fa387c2ad055639b2384ccb119520aa465f46ab85b642241638f5d1fa11a462ba85428cdf00ac017818c8cdb006432f866914c64efc019462182120be418f44d182a604ea069c26701a60282265c4d10c7a132a2fec7711ee61f24410852b0b8a1aba1f2c61105360a840ee820e874f0e8484640738032013c7f7401d81be031a00dc327218d006600e801905ce006c7fb4019874e01cc1f2866f0bfa0064431887d04b20df478c43a7874e22221f2c01d02120f9445f43a7874e0072300cbeb032a31ba2ffc25525ea1b9c7f245d59b9e164c6f940438bde11ca020c2d524e1007600e88d100e618ac43785f700820064431887d07322222020c04100863e943278691118a167c2da88be88a717dc1ccc37d20e501ce03988ca85630c0c6e74077832a063c60c407584b20ac2039c6cf003a234201fc69d0ba900f66878c41032a37c200ec621003a00f41ba861123c6097c44483810bce094c97f82d300ea21bc31182b910021a0c342876f2606231201ec8490c420b5403a886f109200741cc8073003201dc172804103da38ec020803d186600fc67e83b1107606546e74075803a0e9c03a86210c46212443e93ad1111007600e88ca87cb0104021859e86ef0c0c623436382123c0215cc2eb21d501e6297818c80eb00fc020837718b64bfa00ec075003a0ae433686710cde0d8c44c4075803a114c1d3807907ca182c03a40798bee186c00c8843108a211c34483830ce2409a03ac01900ea01cc03b80790bfe216c4298973109e20c442f82e9024a07b454045ff8c0217fc40a8edb1f4621ac3a5887a8c0321b43a5889887cb00641f2885b108e21b4339860087cb00643388f69102a3b6c1f288630c033da440a8edb103a1d2402080431f46095416a886b0c02167443d43e580320f944214453807a010412f83672345007622986210d560dec1c1887710ea00744228eed1e0a3d8c43c401da03e20743a483a700391aae43e93a70ce22272310c01910c5114e00c862110b2216c42b901f102a3b6c22946218b9a220c4398671287117362fb83868a4319c49d3438787020e1a229c7df10a50f967d18844870f09642e6401d8032214c12a8077003a089401f803d106e0e1c05592f505522ffa1d3c03f008204241b28f00873b0ba427a438f9f621d3c7b44387906e049443543638082010c30585a0803704241d5937a803300641c7889d0ce2006c42483a7057322247b488151db61f7c43e401b80322274338838f0082010c43e868927a62224834886f0036195c33482b9116a062c29c883b0bba10e42d088930dc222fa15cc87d00322274338838f0d124f4c444906910de0ba43028f67102a1f0440d869b0d56114c258880927b2173c0bb92bc803721f400c889d0ce20e3c34493d3111241a443782e9070e09943028f67103e1c8c1b1817710760494540819b03da02ac45f88930b12182c9dc88b50d564b7c22940198032232c15c88488033232c1ce8399007e010444e88930cea006443781ed00360da441d8889024a0f9445a853f1a09006e00c886f113a00fc02086211a0100661c7803f00360064020837320d24fe441d83171112063445a887d07420dfc0be8db4873b0e3c01f80411196227438483cf0572212443e870f20d2) (q (ReplayFast.packedGroup 6 0x6c586d2a9066d221e835803288b3467c895402586d2168c012867b0c121164029804d0b32117c245445987120da42d18025160a19ec30486f30b124c742cc8459110e00cc2f3818706bd00961b485a30da600947768542804b0e240124b0789622062538cee50a8500961b486090cf6469c58386d3254e00942d1854306d229c2583c3690b461b4c9e14b058712469a1d9cff5076508ce15582328e8705443a14b018fbe23d2484c54f12111726258854f0b9241e257cc14502e92bc630886d495db05240d84ae9a5360a6a54dc18d202200ca449ca9b1125112e2fc879927de112a573c8c51e7918e612b8638895b3c4476d82ed06fe12b23fec629210d1fc634e8497085e18dc3fe8f931e1e1fc200cc04d00312b96211913295bf102c94b4add8216105c2684adb82b205740af8cec95ab492438383ec95a7026404e82cc95a311a487b4acf81024f120f3c1e700652b2e34788f8958f13f4a1085511e19277627e94210aa25092473c62f13b919e633a867911cd28966708d9b032a307a3d7c02914491eae3d587ae83c7078c1144a2186fa23e24f6cc911bca0aac6fa4913810a12aa485c90b0aa6244a4a5c6890d0a1a1c4f647af8f5e252a03ac2d500e9286650c854d14412ace0c9819119e105d60e5817481e303c40434a539ff20632512c02705fd18ce3e387cb0f321d247b9844f25ea18cc43c49fb85d21a2483c49dd81aa4052294c7991f261b8c29449d19e1a11424e4c11d0cd640b40c644a5894e129404349c39386153c2a889c0938727242a989c2939b153c2a88389071a284c4ca811713d5268e4e889cd0a9a271a2ffc2d50bfd13262648e0a93130e0c47146e78dce1fa24becc551a4e065470b492f8b26258a492c92f070624924a2c07f010a0b9249dce4704ea313a496c27518a124a664d827517dd249e06a91c68f5f24a41c1893a8f571eac3d74919923228944fd837d1345246648c89890706277248cc38106fe25f2483c17d1e1523562c98e1890e305f440c4841a5124a340c6403f84ae181c01f47af928a0df449647ab87020dfc49344dd82120bd41b684dc8f4f125c77c47678ce649723adce431d2e0c0c68e44c989923472294c42f0bf2125c55985288eaf0bdc10644cf83ca17c2182c443123109ce7d0810901020934943831a824b1b4c3ab844707120494367827320d2273c81d817712d629fc2678305135909ce13986cf13b11d5e13986cf13b20da41c486f3234e1b3c7a989cf207609ac52288d50b3621d2379c2fd03060d72346c49704c909ce1c48272899f09dc24b8a448653349c1818e4c860b10bc132427386d209cc33d86090602049436790c31f1e29fc8698a5b1e5a12c418283b5140a0ba42cc83cb099e34745708d150f4e0ca437943058d9e04941b4827314fe296c25883011e5a19ec8698f8f0b461b4c2a190c30c121a341828a048d1b0da433d868d0b450c16174859912d60f2c23484cf1a3a2b846868c050f4e1ebc37982750eb60ca4182468d8c12097c78184690b310c1e0c3803284e71b3c54683070c22097c18086cf0d4209cc2da8f3b152109ce3678a450d9e049453f842f0c22097c1b48a5b25ca1eac7968272860f04943678a7f0d9e2a345638841060e1d9a33bc79b08950c1e25881ed0cee1604174869d06021b3c79683070eae1bcc347868d286d21368488a9090831b3c52d47678d9e281229ec69d1edd09962fd869d04aa187416a86370ffa3e4c9f187f0824b3bb43678a5b0d9e0da41328871024a213429bc18b0ecd049618081250a6e482c9e48922824b291449181250156349444d8c5284cb14f436788410a7e1adc7768a53146a125c4838fcb12aa09941988fb913250cc612a833084cb094c13283311325210629f86cf148a2b2c3678a8d10e214f4420812506021b3c1b486a10cf6182413b8497159e429c7e5843f112617c4313916d2802341a567c25304be09944b58331135921060c586cf06d221045384acb95962b3636789229597164429f887106021b3c7e583690d4204945658eed12a2461432b865f05f604449cd4acb9dda21c43708ac78d9e25aa438c6cf14e621c402d4ac58c1e184456290a10d6e3af2562c6b718a52b0604190528c2b05dc30a46038c0645e47b04abfa1b2274c33c8a5492ef09d48dd496f92ee0dfc1c1896e957b093c126829a95770c6417b8224957311841ef4ab5864e071c7ea88ac89a3054c2848feb09a12ace2b38191266517262e585c927292066551854f20551b1e551854f10311b162a78aa30d8a1b1c3e49094956300dc0aa80e70db908ce119912e955f05b495b4aad864e04fa553c10b09ae04ea552c3812139201e12583188d931a2455187c90a9e1a6c25885250b96173c3648807104d2a8e2a7882d08a12a86176817d06a12a7646f88eb22ea23ea527c17d1e2d23260e681cb010d22ce34e9408915710dc1e4489b817a02fc0139092910f182c35385f104d64c740194861806a00e401d80371a0a2ff42348d028c9b215c33c864c90a317dc85494208c9b12bc3264059918621443688059119d016e1c48a3680b3226c36988c90ce2218433888ab0ab2016402d8a4f116649bc4488f29286620542848edb0f6a3eec3e6855490a3226c36988c910a222cc3388a4f10c31e1c99a48518da6232454e88bd10a22244250860b1136) (ReplayFast.packedGroup 6 0xe6c92981b499ff494c0d946938daa1a4c67f48bf876222fa632d031257213e245fc47907d6362c026839b036a13a4271814701a24ac484888bf0daa3194350837506e619ac8f38f711efa109482f90229b1711e4630c39b036d20ce32793668e0b0ab4241451382e2146c03880851501120e06e80c705b31c1416c447998c206b49588c6518c24a3c36a86a10d720da41ba83731dea46d404c819f0cde06340168483236a258c23c9091254e479a241d283084e144c06a848304da20ca630c3b118c1357e24580cf09c13186630839b19bb3fb424540cf8bd2033a5d5cbab19b931861cd8427279606e261cc00323fd176e19383251abd11e697e912d0bb611e25d7c2ab1871030e21a80c2973b18bc9c88fe696772ebc6e7823b1bd92cce6a08ded19d637c457ac2b1161d2b662168ad9145e0df45024ad9885a26b248dcad915ea2cec5a18c131665245e6308d30841b0a4c795807d0419175e1cd879703690b262eb85df059104a60aa812892172e7470149099212246c48b89109213242c48b89089b03349470a818f1b7535d674286351d7d35b63db822d05ee0c626b3d28b05fe079414e4d658fc24bca632c6b50da9258e600863518ca321a2fac5f50bf6258a3abc7570425338e01481e11019320e782903906bd30f6087818c986b480c8a74b5b96b6258a60dc19518692d4e0ca8c3c81b32d4c06c4c03983606440c78c029843320c6718c211b39320e6418c210322302a641cc8319ed34ce513831e9a33061c17d803298af315c70e4b6f83c2089203bc0771b292d4e0738b5296cf2dbc5b34c1386062c3a08fc65f023d303611f8fb28e1f393c6098d3287d730341f547098e1e1c2468c8e889a5338cc632cd33032a319262bcc57032a34a2689cdef1a2634326b0c2751bb111e623c913d086a109441983bf091135660a882329a27065461f40438bbe010a21dd16308dd028621d80a099b70bd4a064c7b9c2a314c0c88dba9803344c6fc407799b601dc0c88c009843063c0ca8c2097ef2fdc63d4d13988a0654689446f8bb217a42374d558bb217a423b47578eae0c6a443d1a70de6221a3abc757062d23364668e829a7717ac8f74d19855e39525e3c6670cca2f1a687ca270635078e79081e30631341688f848e9a07469c0194233865608ca67fc39b0d9533f6368851099cb01fc03d85169887310c0ca8d10984f022c6134cdd8486090411e8e38981b3ff467281911819336e03b8cda9837306c0ca8cdc99c330540ca8cd6990f37e431a8e328e1f1c3c38447518dda1d4416c82a9055a321a630c19518c133565878e1c999b056c7ad4cbf872206d2658c5d90bd60a82656c0c3017132a6690818f1b6d32966f78c9b8c6a3842648c5dd20b931fe2eb938c96ff38cc63f8dc696eb2dd45bf4c83832630ba63fc18f1a652fde0ca8bf698df4a740dc4c6383ba084262fce3b1ce60c0c6864c5d9ace3a5c1978e588df30a5c37c4c5b8bba4cda620c1551f6530ce20a840f1d8d309e06282ab055a39a25c7cb8f19dd307e74c8d210606391a60cc1672539304e1818ea897e72fcc67b42b199d60ac46f64c099a2239d41818e3c929f17dc2fd894e97fb509c5474bfb92ea0b5449b4bf39c060c0c6ec4bef809601240228ca497a300dc01d803518112de65bc8bd097d708fc11c8cfe96ff2dfc664815119d92f5e117822b163d2f4e02480471a7d2de60738b7897a32de407580e3185d2f3e01b8039006a2ff2544d02f2106258a2ddc24d068516de2dd85b715112f365e68ea11b020cac7344bcd979a35b41928d5a979b0c9c1978e5a97970c9c1978e5c97930c9c1978dde978f047c45f4b99808e2e625e1c48b087a10125cdc04717352dbe0738b6e8c5b18943169014973f2e7c67b4bb3864a34fa5b3cb6716dd2dd60aa8b74975f08e411f8dd096cf03ac5b342278216089a5d5c22f23822c7a5cfc63519d52e7631a8dec9737012c0248d58973301240228c7e91ab23546ea4b9180a2091c0434b8f9bfa0c0c6e94b8d848608f467f4b8b87220eea5c4c55f0ac23a5212dc5df04c6096c7ff4b8584862d1a1d6cadb07592dfe0ab8155029a350a2dcc5bd0b722a22078c04d01e10816102833f062d2df6125824f062d2de65bc80e101d2310a5bccc2701ca37d2440c8cb1e2903664408c8901b2309a5bbcb7716f2039406f8be696f330bc06c8c9096ef038407480db17e507ee0fd831c801b00347464b7582b6053c6664b73809a03b40434b6fa19e432c656488181c2036c5f5486790ce220408b88d68a27144c2554b69834a13e25a8c15516a1026e133809b05952d9e06e8c9096c7014c20e808696c3078c790831e96bf1a547904977982635544bb8d3a96bb05540e14b5b8b6a25925aac27512c524be13a892e96a703740718be696a305640a68d4e9693053c0ae8cd4801b012c0064b4788363d6a5a2c2a9055a31b25a0c0f90955233608588cc93870c9c4fb49178aa2153448b49a39386268a59ac1670a312cc68cf87aa965f111c95c4b2986fe0e044bd4b258bb217a4239430d82120c3433540bb851202ea591c049008a321a590cb211cee08e47204b21847608fc71f4b1f8482090c11b8e50857b076c15e4b1d87a240921f8c4d9243244d41f84b17857e2c561238224962703b48da825d1019271e4d989c7070225c2587c14d064e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x46bc62c45c7875e15c497945c194da2a4c4d58a7d16d205f444c419984ee1b440cc8277145e17044f98a49211620547888fe513364fa49ec861512b917062e092df27d24f640bb8a050ba2171a324c2570dce4bd22e8c68f05da425c40a8f110fd2174412b8e6712a9171e51a89512116095c9fb45c1940a45ac40a8f111fca264c56c8812895b04540c6419984ee12b40cc85c113b6283450985210706261c96f93d91ec628222e0c649147a28720ccc277039e14742e089db141a1a2433885211ed20dec1c1881d102a207c4c387990f523b6c39192df27d24f649b68fb11412251c0bb929d0aaa02ac0cc814b0f9a229c9c745c18c921a1c0e7861b0bee3da49b7881d06f61ea495a85c101aa4c8c69d84950c6e0b4c49385711d8d170632488c6895b09dc30d85f7070e17042568907131e18bc3bb85c68b8309dc2e0893d948e19c492e89ee8b83073c30d85f70d0e17049b78f69118e24f41bd881d27b24c8c9b687a9092a4a7431b808105a6239a2e0c6710b82279a49ec58b0d0e073c30d85f726de3da41bd881d256a1ea446393d928464c8c0c2818907fe1254019863728360b4c49348c78d0e2b649b748118cfe282a256c5f7070e45ac40a87c11e2212b44bc89eb118e4fa440882571279171e30d89070d0e073c7b4936f24ba20741bd8b290e924db494c92df27d204540c689e3127e171c5694ee18d0e285a324c671141d14ae32386410c923abc295498f965225ec409898e9d9f030409b81ba954b3e0445cc8270dbe45aa2e0c2ed095a0dfc2e088b89013275c55289aa8ddf49747f289928a7b12cc217853c896b161425a88088b9f19cc7b386ef102a173c9864ecd83164f32634cc690d7631523cec0df0f3a4332764c673147928de0c5919d146d222e339888a9d8f506c25f4eaf8d3e501274fc4b325c53a1610a82f29ccf1a6433884af20ca422a614ca6521c9300e6018c2898df06d40db91af18dd39761c483691df936761c6936c9b2f0e244e74b2b969a36745954d7fa47a2cfa552c381154a2002616c3eb0d760eca603c65f22bd2ace7b9882122d50ca61948e9e944b28945598c2d031e301a676c53f1f2126f6332865b137930a66768c290326365a69bcd370d7625f2637d1b507652ebe63781b6968b2d140ca8bae937b199c4de863e997b32f474f8d7f1d0a399c6acc0dd1ab1115e72e845728060942065cf5f01953aa606a89189d43088416341d783ae39e26d7cdb51a3a064c62542279b6a3a5c6b982271cbd34566238d15032636ba721d3e90c5e40e416644398d4a17742f2843925c12d265a48b5119f10c861208320964b00241e58b248e771cec52c4931926239e2658ccb1061a0a6a602c037006a3012498cc4b1d2e3c1c68e89311c853a56126820a86ef30141bb8c369aab26fc27e89c496ab00241e58d5483af075c7218b5518950f0621183c0817702ec144802921d9323e0258045191d22b619388ac8a6714cc18d4e919fba071a747c093187931d663a82769d1b494c18d4e7ba4aa1caa73bc3bb157a0d0a73ac223228539c633982eb1f3939a627e890e9bcf054c6f34e5d8df2396e07c8e5b2141379e0af8d4281b7036c6fb8c931c0a353c6ac8de69adf056c0a78d6e818f0ab4063492d9c9224b47404ca7855a0aa46534e5ba072115a50cca15143130c66348c670aba30c246ec62f0599236e46e837f11b53966343868911e1395607c90f6995f252c36040db9caa039c06d8cae9cab37dc06e8c92970b057c5c24e5382a2353a71bc99109fa265a489cac125d6244c1a143c98846107c1e44e158be2025c77342cb84460b2a6c8c37f1285342e51689ab022e280a684c61b1e15200e257880299c340145248cc789fa296a63acec11c2a15747624c3b98ea30ec2ae855f1d9931d671a8e370ab638ca61dcecf0ac23b4241bcfdb106d07ee19f81fa96d326ac1c08a2c94632da43654a078bd6199c54c8f86935f26bc5038a3083f70bdc0fd4bf799c23542119ccc71d223aac73882331b212fc65fb8c9497d330ec68581951bd12ebe5d782a9055a2fa25d7cbaf17e12d165a28d09055631d2498c30304ea24c26afd40f1abd39461c481b49c9b181412b8f9c9c8f102c2088ec8988b31146fc80e31861311607380e11889391620a80089c8317a44de8ee29c7f0134029848a8ee7160c174877286a706e41a981b2954b3bbc5524e3d886a0aec1a44e3b87fa00ca56ac5f70df645aa23cc3af08f1072620581c88d27102c56a44798d2611e2435c08f10d538e61de840907dd31f663e82ab1a7d38ae2af81c49c33063c68b4df1a36a0cb40dd46938d761a4a190c23d04862c7c1908e389bcb1c9c7794d61886a4f9a4c2c97b0a9e2612617cc2f1ac237d26efc0db038921ae074886a952f2a5c7724d6da0b235b268cc1831a310eb60aa83ac80f3027c03c4aa782ba2a9a556c14f155920de02288369bab05348ab4c3581ea30d269dc5e11a7530ce20c8c32840b0dc41024b4982aa2d2255cc423157110de21b938a8e9f15dc3a7487d887a21f26e8c0db1fe529d634a8a7484c304241304a6182122982200c109080136760c88ab69b2b06e495a8115006533166f6815719d522fe0258045198911e623c86938d2618ac36a4479917e0ec423c8d949b37039c0748e8e9b2b0e6c6c5c37525ed22fe1d88479117e) (ReplayFast.packedGroup 6 0x9ea020c4350c1e224c52a89530082264213cc50109fe5084414878710ae20b4371882b0e921bf42fa861b0aa214ac1b7867f204222444a68895147e174c2198ee90b7a09e480e436f92be29dc2468a3a8573156428885510572355476186bb1da10ae62e886a10aa21b04a10862f28464c8c413882d03d6125472d876b0dc62b1c2b38c69141e254c0c8904283d307fc1c789d9024a07a41c98a7f145e12d44b5428789660bac0be845a83d30e4c2ac81e90a22331c93d93b30a7e33b490583b118764b0c71a8d35032a30c20f4c3930ab20a1c2888cc703d224e44dd80ab05720dbc62841e98ba207a21b7d0a32142435a15cc2b925024dfa15cc6bb0a6907a68618a45145e296c4b58f2d0156095c17586e10c0e1d6454681e91ef90a1e1c985d106f21564288854b198e3b020ffc50b03fe10d41c9836f050e4f3c2e685cf057215644d189c1136625c44e3817d0d16206215cca5d0572190c770873110e10ae650b82b9132d173e0fb86a10c26097c7cc87dd1e76185c0bb8a5d0a9e32bc4138f93210a291a2e6c435279e173430d86c10db516be3c385ae8b9b15440fb86a10c26097c7cc87dd1e76185c0bb8caf1052209c3c38f930ff216be525885713950a1e1b7850b07260a1c9f485cd2842209c7c985af0aa21a1c4da863b0c62272a2d7d421104e1b7c2a8868720ce18ea143c36f0a1607fc1c982870fba05dc30d85cf1a12272a285c39306de185453789d9145e29fc52d93fb1dba215a1b7c1ff071e0dd49d941ff872618cc2d7836f27d2142c3738a5d1472265c2fc81fe8dcf156450a8ee1142628242948fb08a17186c28586db936a241c4e5450b8c361a1c28582b9120e2672285c81114390dbe2ac927b0c220dbc1c485430a1642322d7c6330726156421f85af071e4f3c36d89c5087e4f3c2ac85af142e265c10482b88db71b044df89dd13711b06343942110521e1c42b8a0f057226422e6ca1714da17344cb463b901228b22d7c5af1d9918ce1c783930ab214446708375148a156424b8ebb158204d47968d228c2b04941c7d27b07250a1e1c9855927d2184c353825f06ce0e243ee8f3b06b605dc4a58f7b050e15141c745cf8d0e154436088270dbe20a43c3885720ce3c2c526452ba502428c29544838556120a294c82b104e14a441645c1875e3a22143c559050e268c4e087c31f610e3e4f88a6b10fe2662143c67320ce0e3c40a854f1db60a1a2d7c25f031646041b7866906c112d6175825702fa0d3c7e291f088b73abc8f84441874606b40d5839b074232ec6be8e9d1d0635647324431933e29ec10c89f6878b381c9858d1a8787346c703819518910e4e13b86d302f50bbe623910f1bf909ce0da8797185905ee13b86d102f309dc08881790712073c95a83650de640cc1358269006617ac2f385df05ea42346cb90690d4e22dc0bd86970e1a09cc1e18fff10e505ee1ff85b082f3044413b817902f62a4c0e78389146e0e4c4d482ef0fba05dc53e8f0b14d90e4e1e282ef93560e2453e896914da154c17783af159e1bcc63781310fc225f2177c2d50aa63a2c1c18a0282f705ec11142098d0e08220bcc11102f2088c1778393086216bc4e244318ce6419c51e88151db6048c4cb43938222088c1778389146e272c4ce8673102e27d41c1936e84470e247bc8393075e0b7411142ef82220e2451b8a7f13b229bc2599067103619cc34c82ef260a2a42177c2e91409088e76f901282f309dc088817b02f2088a143ca5f0b822652111ca6f132e271483388151db6048a0bdc389039e4ad414380d507264cec11181871b2a0ffc440417984ee073c08883c50bee1a6421884b3088218742d789d9119e234c22d8a0512d6419c34782e904aa0b5456a881d1036205417785cf096a1d240bd817908324f543f786db228d16be3b48a3c888326b47648974878b0e2495a86270b163e643ee908d0882197c17d83c51a3110c61c48a370bee29fc4ce89cb0c3619cc21885ae8ba30e2451b45c19f4627aa2d7c687204d14ae05e80bf236a009c03d8aec898318a416644ad85c627e222dc9d90ce62a4a1e2c3670b5a0f147ba91a905360b8411285ae88834a6c87b807b175d10f69b684ad253106662fd825702fa3a7c21780ab0c6500fe2178199007d0fe633784c085970354317838d1b2a34ec5c3411184ee1b4c08842098d1227ba0ffc17d085e49ac0ccc63b0a5504460cc8a2d04ee1b440cc82770222073c54981ff0c364b7c5218a5901aa08242a48a7d02fa4c5c21793e9071a1f1c3e590a11ee6174443c8d90841307fc21f8209283e15c425e426384c60b2a104d42307fe014c1c693d914ca098c73a41ff81aa3eac991843d0882073c1c693d9282a3652088c277033204442e08a930ae2082429a41118332170413b8199039e2a4c0888d2b13561ddc15c89d703fe4664104c1771a1507fe0848d2b1f0220ac3a686fd0c46096452c8a4303fe030494d90bd056e0b4c16a83f906e20a6c0f482090b2a2a2a1fcc9670432250a0ffcdab09164abc5fe41118c4e46e471f843f0b16122406683f903fe0ffc5498777022107fe29d919908b60cb42384111887e034430a86270b161a9494d8d0b02ee439437386550cd219741cd83b3022207fc7d048139cf218d47584777930626ba373c1b7036a494c3a98a248c2b299440745d18372)) (q (ReplayFast.packedGroup 6 0x640ce86b707620e940e580410a86010c9b4918309e1010e021847306b6234432f866914c509d643e803283af00640ce819f025a133c2ba86d50d661adc35083b1074a0ee41db804104ea150c22f834b09e247ec0eb840308fe124414d8f212746001456c86cc8697109c97c41d7a82a166410884f10806075c189c633065209dc42d854f14f216d453b4275874a09d41dc939284eb133c2ba86d50d6e072c13a936926c6150a0b2d41502ca08b434a89c884eb0064a0a819d033e133c2ba86d50d661adc35083b107720edc02084f1032709dc08e816f8a0232f42ad85cd1d25047611686950b52047200cc4cf0aea1b541d883a507720edc020919d0032051c2a1816f004a2c143ee8fad06be221c1ae88d118c6179c13584b914ea3dec12888c907b20f24021416f8aea00640d183a5233a07340b79061150105be0208019099e15d42a181a30f2e1b5435986b707620e941dc83b70326115422f816f0eee0a9c16391ad17a234541b7834b1b4208fc189869d125224b413a804501ba057c60e8c4d2496104c8314313847e10cc1bb830302be038c66f8d1f18e6492c209883682df46740a3890d0d423c0c189825d1ace05bc4b691b711551dde00c84cf074a1e5c1d88ad91b5d064e00c87970aea09dc1d881928ee7064c48c8dae803315d40e583a52422150c0dd84cf0daa1adc1d8877320c200649b493628ee7010413b81bb09e212040c947599af239843a18e988e8f09b4160473b81261b6a398c24305dd1c36702815702b633e2345cbf50d16324a385c7b71eba3dda373c7ff181e06546a046e18b9a3a02285c50b1c251b6ea0a8973028e0632366c5bd1d2d1b06023804519011a7649c89350a9e24ca34cce0b1b6a063c68e468b832a31e227fc2e70ac2435a0b7c1bb028e05bc019419389fe0dbc2ad8db918a2064c691467f8ab232343ce8d9882b319fc67781591c251a1e0248045194119fe0ae81551a4519366548e108c774df46dc452d87764bac296832c8c67208c4ec46319766350a30aceb112761eaa303d0f7095a4a02151c2a3167d140674c8d791cfe140465b452d8a5a42322e7cccf032a30422e6ce9b1af632e46ac8e628b93064462845bd996635cc6ac8e5e8b5f0ab465044ff9b6e34840c98c4e85b3348427f82d88b2733dc6a68e250ffe38c438b870b22b1159e6278db703220b622a5c1db19c514b61849272873307dc1cc452b971e0ddc0ca82751a01142e691819518a114066ac8e6089ff065462744cfa7da010225ace651d6a0abc65d44b38d7a4bcc32b809306b6063208ec58b170e04742968a7500f2133a246c049008a327a0a1c135026642b40a1445b8aba156c70844339a460c0c724439984be184463f8c910be10e3e8d58caa86df36f4693819318a902b607b80ad22a50d3e0c98d248697343461f81931b510b9e16c849518761aec70b855b1c250b6671986bb1c210ae6a058e9a850f107c07e427b8aa21e9ca10427985b20312101cd351c6a065463341ed9d7e158470b41e985aa2b520bdc5930b7d010602086cf03d227140f4804103da275c1c8817b0c4a41dc34189b113aa26d42c182ed1cce26fa0bdc3910c4a05ec2e88223136225d44ea8937139645ac30e82d504aa0864301881d15aa26e43a684950566030478f41ed87224fa483b865f211a275c4d8897503da26d20f4c041040609ec53683910c4a41dc13d868305720a1c1bc862520ee193c32e817b0ab210fc872874702ee09e4541854b241600c498e821103d2256215cc3910c4a41dc13d86830ba20a1e833881b13de29a452e8773148d09ee1c8817b05720de413d82870ab214442a2873b1d810a1e13d90770cba193c312817b0ab210fc3a380751506152c98e8bfc80eb28b44b489ab140601d4547427ba0ee1a0c312817b0d3219cc833881b102a1e1c42b828702f6419c40d878710ae41dc341865d0c9e18942ac843f0e8e09ec9fa88250a964c9c906427b8bee419c40d878710ae09ec4c8839913cd0ae615c83910c4a174483b868302f629f45018a8f0d3a0ba42c1864d14b10ae61c886250ba241dc341817b0d3219cc833881b102a1e1c42b82879496295c4f384b30b0645ea101c04107224fa483b865f0cba42341018a6d142e09e40bb817d21ca27ac229899484f3419c40a8f11142e0bac9c3899684074fa41c8862520ee197c846868302f609e410182eb050e29f44d58a03096615340be837d0695080e50f8a2b145a19cc833881b143a080c4ef42878ce6419c14388151e2226747f289f484f30e4483b865f211a196c341865d0c4a05ec31586a3087e43940bb82790c2617c4129827b05d60d3c3b68f730f0e208442b906714b109ee5158583145a283c4ef869905d2193213cc39120ee19740bd855927f907fe3db8f1d20b20a6c96383ba82f709dc366817a83db2acc7f2404183fe01041c789c514de25640f68a17275e27ba0f6c02507120da45828f8f042207a65338efb148d0106020839303fe07a41c782b903da1a1c34d861b1a121b6c0bb802507120da41ae89d305ce43642e489be83db50842d7882880830e4c0ff81e9071e0ae4020942110521e1c42b8a4b24263422020c2b9004a0e241b48b050422154430d94210bea20ac414882d0e921e1c3718857008214ac13c836f0aca342433f90210322253451f85d303da) (ReplayFast.packedGroup 6 0x51c0a28165263201541d180f705b60a2413f8901036e024494d907d07ee4b3478e8f5110fa079a02ac041000a051c0b293190f2e051402780b5099e1b542b6801905fe015414983bb035e152414983ad0ab2111c08f443395fe00dc01d8cf2823f2d9c65281c719521cac20c939680ab02d426780190daa15b4002804f0082051c0a2879702ca4c6417f8055073606bc08f43d98dda0f4c0248045194501560db83bb01da024494d828505324b3443093d900a90f5e1eb8e31082638921ebc4170822389a1e4c47517e6274a02ac1b72536111c02a8091075a1564020907d10fa00cc1e482c107ae0f640748ff126790f66593818f15d50f5e56c8b428793074c137804109a64cb45eb83c908660f5c1ec80e71d0e3024319443381d603a46fb8ceb1b9e0ac44228df287930eb41e483d707b2071c39584330b6e4952219cdc3031e34ba1ecce311c5a38946ec914d19ed0f5e6d88e191c050f2620c8aff093a012c3d2872f038e375c4608e2285ff0e841d592eb068606dc126809116264b3413a4165800a01040a380b5003205941d78227035250540c6807905fe0f5c2458549164a0f2424743d7813a36ac14f43cd97da31c40ca8c8a851b2d1414643ad875a2b6c38643c98bc645548db85972305089e3cb80770c6a30820fcc1f9010d0596002804f016a01040a280190f2e0ecc0d58e7712020fdc00c80050f2e21941d94005816a133c36a856d00320104278805302ca4e84113800507360a1414c81b91ff206d436d86590cb60b021bbcbf30b250a9607580e91665089e1d182e11ff230f40da40058032089c1dd838d02ca010426786d50ada0014a0a81ad263208b4081810f16ea2d9c5cc855909a61b842808b1f082e0a942238548854b0ddc57f81c7006e33ba08fcfd11a09001600c822702ca010426786d50ada13c402980b50ab2134c0d983fd07ee4a6c223811f026a04cc0a58103000a0a941bb81c719490dde392872b0e2a1e8c09d83cd093a35e208fc0d1019a05d4043811f03f22c4a08fc96d12fe047c01942278082006426786d50ada0e840da941509e2014c7fc86db0d2a46c40c691e5076a02d4137855909a600144098241044e0a9607580e71c21089e0ac8ca5038e0a3439282a90e2a355c3ff8d0682cb010400c84cf0daa15b405a8165075e0e6c0da8ff909e2014c36d865b0cb206e414081b509e2014c7fc86db0c9e152430981b50cde316c239841d0549059605a8165074631fc6488227035a123a113c16507420e8c1c68019099e1b542b680b50ab20ecc02082b906de0a6c3db8b7909a604cc0818005163e089c0e387250e2a04ec31a8d7882cb010400c84cf0daa15b42788053016a15647fc81b50db650540c68695021e0b841dd8abd0686052c0b2850a85c306e427883b505c205d41fb80f082cb3014264826f07762de468991b108360904652828d23b20aa40238d56816b133c36a856d0ab20064020837902ca051c3cb8159016a46d498c81b70c9a0e8c8658377082e1524223867f038e4e5c39543778c76384a05ac01906f205943cb84cf0daa15b40ac8041028a051c0278559076606ac0d49415031a2ddc044850b180a0ddc1dd82ef21da0f2415382df05ba101c2a48447016a0fec1eb823b1a02374c0ca8c3687af0f5c0e387250e523f6c44e80c519690f5e7088c8f15fd02d61bc83bb21da0bbc60284cf0daa15b42858b7702b2156402084d304521a1c05a43c980320de40b28797076606ac2678ad909910dde3cb84c9076a451474a8d13058e1eac31a893a82cb0de426786d50ada156400c804109e2014c0b2838d07460e841bb91b503662d9c940832d282a1cec223846908da01f46bb864f0cb21a54993811d0eae2dd45cc86e10a022f5c43092d886ef05941d083a3071a133c36a856d0082156400c8549088e41f41bb40b5816a2e121bbcb7906f20ddca0a81ad241608b43608d1316ea142c60282ef0a0208fc96c437796f2010426983b3057204d4099836f010200b40818005041608a41208227038e1c94393872b0e2a1bd43d1813b12ee0f3424e436f82ba379a15cce130b9236e2113cc2b17a63d3401a84c682cb133c36a856d008213c4029801903723fe40da91b50db650540c686590cb61a54087854902ca4b7c3a3416586f2132426786d50ada156402084d30c16084431981590a1602d41da91b11a260b2431a8614816b106c1bb8c1f171e03947eb4019899e15d41dc83b10daa1adc3598019016a118c5a090e7261242848ef8085053a00a496940b5803215d41d883a5039a01042a1846908ba02d45828c830de6024c1eb866d211902d600c85750082133c1d886d50d6e1acc1dc80b5028e068c0b241d7983e0ca42ad843305710596350816503ee359c0eb4165a58a1ebc24580cf236d02d602084cf0aea1b543508019074a07346f886b3044e0ec42a180b5031a0edc1dc84bb033e1aac0b2811b04ee357c0b742278aea01042a19035044d0a0e4df89d9136a272c55f85231361089e26783a5076215d41419061076e06ec06a822b15b2089a141c3a50376133c02085750daa1adc00c81cb039a0edc6f881f70d420ee42788251858203541fb8283280609445b941d7a36e122a00cc5750762010400c819d03ae2c140c1818706de150c1a5845f09e2014c13a436f899e15d436a81d7004a))) (q (q (ReplayFast.packedGroup 6 0x6400186bb001a1b4c905813083271aec098c0c705b1003600186d30d661adc35d8019099e010400683b5074603dc098800b236a024414492cd0b42082c0da879704ee19340fe81928417000c35986b7001a03dc02080190746133c35d81310016024496691b5051216841da86d31d1e09dc0c981fd183e0a0a0fec55f06520a0a0c9cb8f050504c695a80f7160a1bcc641809315a209d2006c0030da60034098817582e641841a14131801a42b400c80030d761b4c098864d04ee32942af8d748263006400186bb077606b402086b7000a003498c811b0d661a846af411f81264a0c792400d8082006400186bb0d6e001436986a109a600341c683a1026207dc08f84f1274205d474781b30582500c13b84ff0eb105d6020801900061adc08f93a109e204c40fb800d07421a840ba819304a206ca0c9c019001a0e84020811f09e2000c35d86b7000a0e3436986b30d4250540d6819282cb354c6fd8e091bd6356464b4131801a0e841c680410032000c35d86b7000a1b4c35986a1236a047c27881b3282a064a08fc00d0032000c3cb81ab0d76193436980c789fe09da006c0410032000c35d86b7000a1b4c26992b50776002c076809125364b3481a91e5001a06d47b89415263246c413b810300ee4744430811f0262031c0e082e6826306fc5a88b4902a6332208fc2411b9a2e2498d8d10818f13fc0638049008e356a063ced70e3604ec6bc400d828e05140d482fe801706e40db81472631001601283890a5a0eec9758c828007006426780410daa15b40028389256a000c0638147028a002c1d780f7160a320c1968093211a240401983f51ea1002e36a856d018e1564005800c818f0e2495a81b91ff246d41b3908d160a197c4b9400b8712134c0a2879700160d9c84682970776195c2e18308801746b48da8b67036e0cb4940807d25d6111c2348213075a164403b800b006e00ec6968fd719e5002e03b8b1f16ce002c0e38b2303ce18d49a78e3080ef106420d84151d95002e393877f0e521bb400583d8801b0e2436a856d00ae0eec1b391b503721e5c006405787564bac641832d04be4a42006c389256a281c353855907760eb41b391b516ce06dc8899281088e11a423688610b3a1a0419091b7001a30cc3768729038e10cc1e4400d8096011464e88c11985000e002801907124ad426786d50ada010402b8003075e092c582820b1e0a42340c380c68007001400c80030f2e482c7284003800a015c03b84cf0daa15b400c800d000501de1d5824d160a083c8c4820a80070e24020855916f20d1426983bb075a0d9c8d68b1f00061d2c5e98f4d00d21b743d287150eea01dc08f85590586152208fcc571bea05947014003875a071c3928715000602d420c8bcd027e0e1205ac1c70e5202d43764003806e00d4001813b17f102d602480471fae357203bcd3f0ffe33a2006c057000a0e240208019028a00341dd8b051cee3a52006c0050712010402b8019099e1b542ac856d00ee06a4385818716f24ad450386a709a60eac1b38355075a02d45f78b1f001a1d2c098400d963e2fbc1d68b79038e1c94394872b1fb6047c3768419108e003461383cc823f00dc01a800117ca488c60540b5875a01040a28b79256a134c27691b7163e25fc08f8bd1016a2c8c098cf4d00d21b740f387bf1fb614243458e1f1c62329c00e40b5823e2f4458f83ad0169047e2cb8680816b2de40e38101016a1c9c3bf8729010a101c10986ed0b22002c2a4844707b102d604381fd0d0101de5bc8389068a1f743908077144a3a548d6820b075a300c11780b50e963d3461280490752059202bc0050712010402b83af0de6047c0a181310cbe020403d9013207e0b9208fc0050712015c1d786f3160a006495a84cf0daa15b402083b3030e00cc1a9801900ae0ebc1d981a90916006402b83af0766010400283890de62c1495a81871c75015e08f920b000a047c0c3818300320e2495a8041099e1b542b6805707562c14019822706a70ff42784227800a047c00c8389099e1b542b68057075606a4113835b0bce17bc2474227899e006436a856d000a047c02b83ab00820e240c392b5160a031e32f897e80af061c0c18389256a281c02086a707760d5c1b3805709e20d4c063854908ce0b02063c55909a6031c7a78377173e242c31a803d15ea350202ac7b90dda011c6a78cc900aa3522063c3ad179e2de40e387250e521c5423a80c7044e1b9c5c640c796f21bb406380470dce332a23ac41918ae0e1455687ff1a2d0e1620d8d8c818f1ee437680470c6a363466980551b0d015e1d68bcf16f2156402084d3028a06a402b8b3b070a3d340f38549088e031a0f3cc891bee011426340c7a56a15642458b3b02022f3c5bc83bf16c600cc75080c718ae30bc5f989251271031e24e8aff0f3e011400386f517ce491464240578082156402b8243171a089c5a9405783520eb45bc81c70e522f3c02b8601008a1bb420c8c4280af06a41d68b79038e1c947ed8729179e134c0f380570832315c06383cd8d16286c1e643858a9206a48aa92ec844f08e45f5823f1835079e1d691d9008a3f5c345411f8032047c00240b5838e02d4392877502cb0aa41928384823f0e2411381b4816b02d45ff819119b102d60ca818f182d01562628504800b133c36a856d0032010405a8005009e) (ReplayFast.packedGroup 6 0xc60083c3047e19bca0a84cf0daa010c69b8277018e036409e92a70422080c09a855d1bb504f65aa827718b2300433794150d42365404f8b8708ee108c1f18f65058e1eac16a8985064a2fa2099c39b008601042bb81330f2e084a099c39b0082010c2bb84cf023e0eac1d7800318020f0c11f813304de0d9ca0a866f188a04d4063c1a9018d04d662c8d9517e2022415682788267010400180430aee04cc267811f075e30041d583c3047e0eb41cd92b50da60de43538355153204d427881a901b2010427881a90ab2134c10188bf08364d3c7eb874a826b01048db90fc82670ebc02084cf0086047c32a85770c9e13cc0d480d909de107c0018c0107560f0c11f83ad0ab24d2c269917d17a2080c5f88045269d047e72a92c306ea128436a40438006047c09980431b021e5c1d181b4808704cc001813523424bcc08f80f721ee3594148827f01260e8c02184cf0daa168c259802f172e030a09ac133000604d490592f2826b047c3f0829101ee43dc04981330086000c26780410daa168c35e864f0caa13bc8c180c2823f000c08f813325e6482c63d41338086010423c8043000630ec13b411f8086000c2678005023e360436a8133026a00bc01680270106020403d80b91e4a168c4b0820f0325047e002839b1b16010c02bc4cf0da9001604980430006133c36a813d0b46001402b866f282a047c4b0928320c22e5c6569247223d015e1c483bb02e6015a002c0030086133c36a813d008209b43088961000a193c429873a84db000c02184cf0daa04f40209281065a183c03580050d7a193c39d413d8086133c36a804107360dd41b491b50015010e001857f215a010c97983af0da6010c5bc8041000615fc8568c0107d64bcc286855907560e6c1e18c59047e09b4137836704e63fe45ba818d04ea040c08d813d156a2fda09ec57f215a0fac3378c01047e2de48ed8d290a1a15643a58b4f05060a141ef829502790a163a58285180109ce1f581a90e0a2fc2136c0410afe42b460083c3047e31645bc91db1a520fac979850d0ab2134c1bc86a706aa09cc0d48b7504ea0a0c144826d122d0a26020857f23b642b497983790d4e0fac1aa85590a1a0f0c62c827303522dd413a8283180208fc5bc8d2909a638bc5fb840b064e004a142c23f16f234a42ac844702790a0e27284e084eb300411f8b791a52134c327883304ea31945fb8047064e04fc38d871506461c940e38e2884eb10d4238427399ba0102136c1c7081639ea021c041000615fc856804304da0ebc6c0426d8afe143428787e104a30e8c95a890080871b4c0214227808e1c94394871518721bb20c9d11f2169010e02080030afe42b42ac80431b022dfc96883ab073603ac1e281b5036e051c88191b525360a4c223819302b6071c39587a3250a34c40c78dc48327111c96883c5047e2dfc0758559032604f667d8e2f02ae012c11340438082000c2bf90ad0ab2134c021813d07120e840d581ad26322dd45b38103190e071c392871523fe35f20bacc951bd235447038d591bf104f60218041000615fc28790ad0ab2134c1dd80572632002c08181472536111c6438d9b027a4cf475e413d8f421e9438c872f23fe071c0aa8cd680af16ec02b40438082000c2bf850f0a1a42b42ac84d307560e6c0219319282a0de40058103028e0a1414c829325362dcc5ba8447087608bc83e92df045a04f40ba82c11736111c5ba88611b36071c3928715027636241288d8e82eb2e8c5e28d9b156a2c2a09ec91b17a60b040ba8193027a09465ba82a5044f102c57f4193806e00e4673413d827a35320bacd4b1c3633d47008c131bad04f667b8bf319aa380a021c0410afe0d9c8da8cdc8033432445f8b21001a071c39387290e661bb4723870f03e6393a006c15b02aa4c1a001c0410032000c26785710daa04f40ba8043001a0e8c35d920b0992064c213851b028a4db456c41938006006426785710daa010409e817500860e8c0c98213818e06e20c9c041000615c426786d5027a1aec00c817500860e8c90584c90a86117c1da800d282a051c0c6809d1ee2438c8769091062505d60208c2d02631e5c856811d8366031e24084f0808701040018571099e1b5409e80190d76482c689854308be0034a0a8043071a0e84063906121223dc41f2820f17f614ac5ad40c7803201040018571099e1b54359813d0d761adc006920b1a6e010c0d680d9074206ac5ba838d04ee150c22f8bd11a261154a0a86a109a613c48fd811d1732100c23f8f7127462e1c2f88bab0b6e040c13686dd04de1c543aa813b18fa15742854043a41601041dd8043037212040ba84f080870eec264914503520b1c56c400d8082000c2b884cf0daa04f435d801907122c1437992b504e6061c019854308be21f2001c00d00061b4c2a18b250262006406383a300861aec85684c90d6e1a842678e3d15b1010e0018019001a04c435d80c7074609cc95a86d30d6e01040128b050de645dc0c3896d0066010c9af887c80871bcc95a86a1008623149b483bf028a13e40dc865f05764d8456741318006006400680c7074609cc35d81930262082e3cb81fd821e294a098c6d30261064e0018019001a031c1d186d30d763e3c0c940c7801a000c36986bb003207f46168567215a031a0fec00d0032000c35d81fd215a0b6431a8d1283fb)) (q (ReplayFast.packedGroup 6 0x64020939f018e018c3a782d90016418494183a3256a390426483b51a6e1acc35b852f0312061413b855f01b24ed42938cdd03fe06a406d84e50082134c398841916ea0bbc6158e0f1bc2351407283250025036e25b86a50d6213e409a81e5058103667d582e480c7003400180572416006406383a3099201049cf818b0016133c13b806322660fdca118ad8818f031c00680190006015c9058d1300824e7c0059283222a18d416c40c78006010402b800d241634dc35986b7273e0064297800b096e1a9413b80631226031c1dd8527035613c48fd805325720ff423f92af185217c412e81dd03c203642ae892d16b503665cc8bd101b237f45c78b8501b5018e27f82d880af002c02b40198016133c35d86d4801b000c020800d01ea006402acee30bd210e200cc00d0006002c26792c70a7e1b52006c00b0082000c26786d5273e48cc7208019250643dc00640198006010477280030016133c36a80410ba209dc9cf93b125361acc35b86bb030a3d6487b860700fa0b8c97581ab071a359c83f822b02dd003621c8ee280170104001926f0d4a073c2e886d300aa3b547ab85dd0bca17a4905813300160034286850f0aee09444b181cf0082000c352926f0ba21b4c02a8ed50bba17942f48f57241604cc005800d0a1e143412884bd260215dc0c285ef0ab2134c94d923303722d9c25f839b07420a743068d6716ea076c3408283175630cc0ba8d7d044e071a006c57f08f613c2005c0030d4a010493781cf0ba21b4c02a8ed50bba17942f48f57241604cc0c284bd009e05140d481ab097e074c098850d0aee440c98090b91202002c62d810103f1002e0208ed50bca1a9493781cf0ba217742f48f57241604cc137818502ee156421c860725d60a4c00c85910d021ac45d585ad238600342c890c916ce018c0e385b70015018e5b38f4511aa080c2ea401984de01047ab920b02ee0064006c00d00c633140ea8c6b0e0a33c20eac1571c0d00660208f57241643245b3826f02ee1474269801916ce3d146478b3b1dae1ba43e8873303e215546ee413386f24d5497941318006010402a804f097e3d5c0d581a924163b542f485e50bde1b4c2e881cf24de1564352857f0782395497985c718b22f441d583791802036416683c3075a09bc62d87b7047e077c100828d0d02080c8db8f4280ab000c020805524163b9202ac04109a6000c2ac926f039e15b42b881d5096e13cc34a84f125720154098813303ce0e8c17041e78ab2073c2b6857102620754020800324de13c495c84d3096e13cc34a805503cd04ce5e8804109a6056428589e10826079c1da83a305de06e4264828f048604cc6a28d7901d202d20f3cd1316f2142c4f0841302b2090464d81c7044e173a02ac51d253606cc0dc920b21ee0e341d183a100fa035c1d6822b17ae01dc02a80b5038e00dc01d822719a101565cc83ad02ca036c2aa87cf0fa2015492c803719e507560988003008215b42b886d3039e49bc2ac86a5009e051c3cb8e4103aa3b8c32683b30bba17bc2f28443088a1d4c21c935522e600cc03f80d705c64bac10081db03be0f841d68681163e329403b91b7038e2fbc39287291fb61bb4000922318ed07560e785710082000c93781310356181c3cb84c90ba2133c9918ad88263000c020856d0ae21b4c2e881cf24de1564352851d09a60ebc1d5839b06f24ad472081e7036a06e409884f124164a6c95c83ad16f22f441409049064201dc10581c70e4a1ca43e686ed0aaa0752105c07717a22de41d6837700aa1f3c31a85551bf5079e0e7804100060e6c95a86d30ba20de41d583af0ada15c49378559099e134c0a381450f2e4c8c772843f0a4e06240d4848f091636ac05085e725720fdc0e981e7020207e414f41e796ce0eb4137829321ee432403e822b17ae01dc00581c70416079c31a8e1c841743245b383ad07ae2c8c10186eb056237b43a2896f066d080e591875080171c9c39487330dda0124022848d193245846364003800648440054193a33a221c1af83fd0f6504d6019896d2861028671f8e3b0915000e001800b0086133c36a81cd076202841d283b90396010428d906100e2424454088e7033e397409e40a18082000c02184cf0daa002c1d885a3074a0ee40c9804f033a068c09a918309162a1c3d983e708c2108c35e80a107c6193c018897e8327073402084f102620fdc35e89610c1e249c05f80fd1b56067c72e8772826b01040018043099e1b5400583b1074a0ee41db81a30326080c07e841f150e04d2101c1a300c21a840e6860f086a127c35e84770f06193c32a8e4309de462c23f84568327010c26786d50006002c0ce8e5d07620e941dc9393027b2b6475a41358d7a193c32a84ee8263193c32a84f2823f314c1a78dba8087073c005c0410086002c09880030016047c267813507d636048da83750da904d6001800b18c2360208fc00b0086000c0208577023e36043cb811c823f002c2eb800300160fac021839b036e128494d400ba416010c08f800325e64b0c02084cf026a04f49f48e5508c221f40058389282a4244116844080174b0c95a81932632002c0a384bb0435064e68c908c827b193c4b086d4826b128472a4133864e0cea08fc39b099e04cc36a8369041604cc02084790756133c021811f02661b541b483750d721ad41cd83af0082) (ReplayFast.packedGroup 6 0x3da43388904817b4a6c05e80bf058e00a406541538dde27a20a1c20b23c9050611e817a81c71564670401181060042067c56b067103263148262814f17e43f8406182ba2122021cd95036d008e16488768023021458e400f881a0fc2004c6050c7100160118009001e05c4002865b0bc2199494190610a220f440308a310da900260028bdf001e002401d80432422494c18080111612011c5c283b71741008e0028009079617640118fb50012003c00280a7156e033c0648005001e484400483cb0b122eec18a8b65147d033e0028bdf001e002457784c514660326224857d17b5029e0078c350085008e2bd800f801e01b403880230a360322007c005169a003c06780230a224a0c83084d3014e021c2138023000a09fc13b40a78012001420a803b0b16163c0a5816d02e6059c5778ba116120414121861f0656029a067c005004609dc5a68bdf0aba2f8a064c83500a6014402780050b162dec5ea8b030435008e0648577000a00241e5846f019215642c5858d169a2f6c00792310fae008c2698b09019e053c07181c525362cac94781da81c7053c0048411001e16242c585b9044d0326021865b0cca032407193d703d5038e0028be317be196c33284ef17aa135489240c9800a15fa021c00500122f7c5b88aee800b17848e98005077207bc0ee80050086196c333814103ee3ea410683b504f20c645e0814303d6427c1428e4505262cfc007800900761bb439481c70aba2eda002c043000a00241e585890bb2163c0a081f701c605a40ee80c902a60edc503820f1ffe3d2404291b324a607e40f588a515f5083e0a081ef01c6010c0fb82d1041d054e0a081f70086038c168816901922c9434840e382821aec0fb820d068e038c0ee8043000a00241e585890bb2163c367827704ea48bc7ff82111e9209e40428081045e0c04064925321fe07e413982a31212054a13ac009079616241448a88841b07740028bdd04ed077602180050cb6199428891cf0842494c27c40c9808617a433280c882a7002401d8ba5168e2f820a0c005041a1512021c0430282054c0fb86670b12163c1db831b04222b5a0a9c043000a196c2f089570da905061d8804382a605040ee80430cce16242c582750ec20c6c1434275876a010a0a9c0430b12163c85b81410cce0c7c2c581530fc235fc1464153800a010c0fb865b0bc2413c36a4141875e010e2f585d903de05041508043041d05060f7814102a6010c0fb800517161b520a9c1410cce07bc13a414183de001432d85e10282010c0fb86d507421b2a0a0c1ef0cce0c7c0a0809302a50a4610c88f4850303fc140428d876a0a1e5ca91e08503109c4fe420f851a2e0a021c6670b12163c021821083df1aec002839b0cb641dc36a40058ae20012064d0ff0a7100162b6800480870a1c18d40058da615d4064800500862c9432d86650cce194c31f8548800b032400281dd23d1032606481ef000a03248f485eb0cca196c279866723960d842ac811081930014064880b028335fc8f440c9800a199c2c4858f019242dc18f83b515ad0326332865b000a13cc2f085e90cce19842c4858b0b1e194c064831b0502083c04281408503199c13ac31b15ad0326008828122a21564004803b0b16163c8d8827301921bb439481c7243d083632989bc82a717ac90392eb1019010e1cf80ce800b00145928653137a1522002c00503de0a4414b84470cca196c27981530ab2178433386610b16194c7b583c7010a47dc13a4005875e196c33286670ca60eac002880b0c7e0834900831d008647a2106c39b101606da002c3ab052a0a5c29d85890b1e024c1068667063a00148f44297a536033a14acbc707363fe2149c243046e2daa148c5890b1e0a4c18a8210851f040c0a44285850a1c44588428d80121624555892f16b10a265db855d1781038e0078b3701c62a7a143c009079617642c7824d1ffd054e58c815284f309e42988b4a850b012c0228ac88503150490e427f97c62f6c2af8b4c82571314095427982be057459c4275a48609cc13a41539696054c5794275802200241e5923f00762bfc5ec90c5269d09ce024804715ed09b6038806b0955097637c8e1484a3128c24f884084570084036812e84371694454420b82d60cfc7754203a5e20eea100c9290f5507e6929851b23f507b616385ab1739079e0848c0683cb1cdc79941e186e2000a0efc41124c9046e331811b2745077691a8b3e83b747745a6403d8c6a00f20ebcdff0656378a0eacdef1a1a063c6d441d386de35bc7298e0483430c1c443401980320e3a0bac1c1037e3ef20b7c25f2071036606c8c5d1ae60cac72f41339a42313c0ca8e1082630fdc214412d92be0b544ce40ad81ee02b206dcd030319036662e8327064a355a056c0ad25c1031e5e585db1ae102de1d583b725e5018e12480b680af0e6c63d40419c82506c54b4019855216ba009ce970b7a39e2006d0d708b607b2001c00300823bd402080031dca004c1dc8013033e002c0e581cd001a0d2c83083d109150036001805700160104009819d273e0ec40cf800d09e20a1c00c8c7f2371006600580130006010402b939f033a13c414383b70d664ae425b84f30d2a2eac0d082770762067c096800d02de3c840eb89311aea24dc00c892d0ab624ea00ccd6318be34345878e728027003400180572416)))) (q (q (q (ReplayFast.packedGroup 6 0x4fb41c8862500ee26ac4c58997130205bc4d340cd80ee03344c089ab072218944d393ed1316265c0b7c2ed22d6206c9a28990819b03341c886251282493c4ff9071000623d20a9c2ed06fa0964372875f056e3b3c19940cda7da33f41c8862500ee033448f88df11f6248410c845306fa0a941b88d6d1cd603667348904819b0e4483b865d0c4a01dc00180cd21ca05dc06c85f702a628ac4a485b52661054e35687f281b325a48388bfc819b000c1c8862527da01dc0668a2d12d229f45478a6d06fa0dc42a682191ada39ba066c39100064fb467e90770cbe189403b85f701b235b4066800d076e09a418d40d986e21abc9f98948819b000c1c890770cbe18949f686d100ee1a8c6b6816f019a46bc06c83b703fa32fa066c00306360c7c1db8341067e4ad45d780d1019a054c0438f37093e151c05b416f872218940018d6d20ee197c9f6862b0da201dc35185df0bde05bc18d831f076e0d0419f81f925e60ecc128854682df0e4435191af01b20edc65f810f034101de315839708d6463c9b286250cbe197434186d1044642340b7827704ca222403b85f7211a238c48a890f11ea247c46f861d0a9a086412a82d504f205dc8f887c70e9a1f8c3d482b30b4e18dc060935c84f31c841ae822d1cad01de03b800284d346bc06c42658c564d948c7865f072e1b4413b846b02de423431282230a8e09948198365139e094c0bb82690bee0b0424b82c3023609e44b242c38c062672160ca3b0a9a3b1213cc6190b06125c08d853d12bd09a651c8a5d132e2564217868c84cb000c48a890f0c0623fa0b7c62b26ca0e5c368918f0cbe09dc84686250446248400182650c5622249b283970da2463c32f908d0c4a197403bd03306ca273c2ef826902de1bcc2a28365086a11dc4128493009a01dc21b887484cb151c52189cf02ee125c53e842f04f22664132895a84f3153413c42bb8a9e1f1c41585150a490ac631e85fc854b000c47542a388d230d2150cf73104242ba099c10d0266052214fc31123590a668ae90cc852f0cac0a790d0852b000c471429389ae156c56e428d8e6e0cda144c301000504ce27484e302650a1e0aa818f10d50a162b08eac8507157c2ae8ea68197189c2d980cb1f2e2dba13fc17d10e22a8c321864b0f9243ec2e985cb275109f61bf89e484f3290c49082f506ca423466d8faf12d1086e123821a84eb16d45144273884e4402131c04f1c4109761b58024844f12dc1828ee2842308440bc4019801615fa009c0510026036442a401380320edc009421b8f6e2aea10ace5915962442108c00309ba0442107c62525621012106c56d0015082e0bd88e5144223f2019c8cb0cfa00ca0f4d1af0635046e30e81e880171b4c2b8800a800b001408d41e7800a079a102c005050507fe002830c83f70014a0d41f9800a09720fbc0050df10776002931083b70014573409b800a026a0d0c0052745066e002827c816700140594197800a2e1a0c1c0052251056600282c4812f001404b4153800a11f2099c00524b504c600291b6824300148b240cb800a17c205ac0050cd5008e19f83410949002e36880231242008c00589050ce2248c96f88f513124e9a02dc98911e9008e368800b0a76008c53e802300b6002c05a92df1356280c516817d022d008e00581dd00b614ec05a88b920fa008a05ac00b016a077202dc05b152502d605a8002817f0ef41f7405b801614ec53f800b03ba000c02d8f69102a3c4405a80bf145e4b7c56c834c817f284496f8152816b0bd41b28b051b2e0e240c1908d013e21d41ed887c80b719c452d400b8da2002c2a492b9016a002c05f854900b6248c95c89210196205476d8e59087e4c8c244861702f63dfa02dc05b0a91036e34488f4817f1b4400585490ab205e495c80b5896e13c443290e4807f05f401f40a98fb6130a04fd1a7034101de1c48d9706ca061c06d402383b60dec216843d27b2027c7d5400b8046002c02cc6d11245008e005802324a615242e88077096e13cc490868300b101de2e88e591242016606588151db63e0401ec8fb06fe23d2005c02324a6048403b85490ab200f402d800b0222134c25b839509e613c42008a93148a1a0c1f4916b1dca207440f817721fe1f8c391814b00b22a4430c85a7042a08dc0cd8197015202d201ec02324a615242ac86bf00b6002c0bc8401096e13cc341803d1dca05dc30d8a03145a201412b8bfd209625a201ed16b102a3b6c7c093230859008e01186d11246008c01e89210196205476d81f7160223ea01ec0230da2248c2a4802312421da447a93a706fe016c47d40238a9214742ac803d00b6002c088840109a61b4452280bf004604c44be85570f9a1c940998e0d02b212640e34023a5364ec40db8371004607fc0c4818524ee028205fc3a107360f74530403d8a92156405f805b00164c8c01e402385b60dc41028b61004500f62a4840104164ec40fc842d007904c61d583af15f212dc43e8c2927ba07ec0988086841715247728185031212dc1b88d6d24ee29941fe8a9a83f30e8c1cd8d130c6a04ca05fc6bf02f102f605f8ef700fa02f20fbc36505ea0d8c18d824d07420e9c81991a70bbe3ffa0f7c7691ed107ae21f933e807b132462b83af007902b600283b30c9a02b40eac63503a907762ac817883b73e6c8c98a0082f723ec1c088e28197) (ReplayFast.packedGroup 6 0x134c04f925315c206540c78aa916362ee407b8ad0813f2cf45d88bb50ac2105c0748bb5167a0174424406180c22b0c02291af15c200dc0298b3d176200e45da856101d20ed45c9805d14361ca40e2800310f60442030d1af15c2014c59e8bb100722ed42b0841701d20ed45c981af174e0a3c0a4808300c22eb400c83bf041e027c754428f806e00b408a8b1716362db40c78049046a31020a6c01904ed052e2c385850292040c36b8725038900e60298b3d076a2e4c5d8842502ce03a402e85870b0a090c20c803916ae092c02680f101ee2b0c5548045006a44fc045814b051e1b5a01cc2430072052c60c91af16362b8412390f5109d014e1da8b930b0616041868bb5084a014c0a6824304962db45ab8313235e06940d18ae1174e2b0c18182af22210c4e01c85830b0201940a580af0f210c3607d8163076a2e4c5d8805d082e0c345c8804d16da08bc125804916ae057c01c87ed00d2037c0d18ac2861b161420e8bad02be1f943c4903d177d01865da8bb10ac203a40d48bbf163613540c7806080e7108c07f80728533104c0ab42478b0e160418181f282bf160c2c08243083616fa0abc5850b0213141ea415581d238aa0a7c4272211053612380528297139c5d6804b00ba019420791c4826703a40738bb11702091c13240658b0a160c26984e707e62eb202ec05d167a053c57e815515c2056c5c9815d176a052c54a813280bb01740ce8afd029a46cc570405d80ba01942c28b1b076e2e4c0af815702a22ed45708afd235e068c26984e715860a645d643079fc605740a784de85ff1bcc04f42ef89624d22173c2e705de16441b48b05060a2412177c2e714961b4c17782ff14650bbe1b482e7160a0c1c012825d160a0e2437982ef1b2d0c1e481830587120c1217fc12504ee125c21782bb08962952173c36907121bcc04f802b0da60b9c2d18025010e150a173c6d304ee0da41c491a7060e0bfc092854f0c36000c33c82e705490c1e1b48389234e2454182c00305ff40ec43a8d9685df061c043887485cf12c409289fb11e90b968078aa285c7149c51540d981b209da170cf9b123d0b7e2c083cf0cee1bc200fc01f1c0a380c2ad8e0885bb0f3c37e87990b2a3bfc22642d980062422036c42f092e112a02cc6d112461b4c02c89050a1e1434490867111ea01b49d34059a122247c3698905124219c402c803d285901b64c4806d1ef10b260b38264819b15c42ba856d0031004e00980cc8033004c00c42278026089a019c0130065008e00980228017004c005420d8026083204fc013013d0b1600985328503004c14040418026010209ac01302690b0e00988c88583004c61442b3802614da150c0131e950a160098d0e8507004c69942798026221a136c0131101076e00981da84d3004c2524265802622d2131c0132135098600983048457004c7df41fd80262a5a0fcc01304c107ae009886c83af004c53240a7802613da043c0130b3501de00989fc80eb004c4db4071802625fa037c01312d901b600982de80d7004c4804053802623a2028c0131195013e009880e809b004c043402180422f240eb40218c62351a00fc283050a3aaa009c04d00a6122c036806b00de01c40278075002601dc136939f233a029c420401380ea013c41f800303d609b40fc846500ea09b402780510042007c026853f0d7606349de83b9076e0b1c00941f9907e013c03a800300a601341b687b31ea507ae0018559022215c4283407580ea01de02781cf256901d603b807503d622341368435009e014c0268f15233a05dc43341eb809e12548b5881f0dc64ad40fe81bd04ee07e42b4407780ee1b52053c83f00a6013400187b32065013e24a806d00d601bc038804f03d609b413280a7107e000c21a805327ea05dc1bd818b03fa4fe413b822b11ae223c43488a30bee19c4793422b8456225c42888a084572b1c442885d0d8622c20f5c559009e20fc010801f0712063408881eb04c5013e1d2822b073620fc1d98d8108c648ca009c04f009a0ee4009426587122102111c397022107f60368053009e01c428d84f083f3227c27e88ae83d715ac77a41b794a606d20b7c6cf00e9046e9f98f68819b042451380b4814f01340298e3f150a09b203ac6d104ee0e4483b864f0c4a4fb403a93e901aa033408d80a702de239c1798927010208841248f211cfa2ebc1d891710006479a0b7c39127da18940b780d520ee197c36883b5075e0ee416e936d036e2ebc8d7817701062b0418d8a851e5e450c1298e71054905be06a8fab27262f0c1dc8083175d029e9f683910c4a01d49f480d5019a2a3c53689690c32095c0b781eb06924e4c53e8a4305a61534053416fa7da0e4431290770c9e0354368816f15822ebc1dc80fd010a239a0b7ca85104a4c9c5fe411b8be6253c2fa8a85104a1662066c07500ee28b42fb83910c4a28ac30c80d520ee1a0c31593ed142e45ac40e88150fc61ea43e080cd143a46e4a11849507d218dc2d382d31d09033606a83910c4a4fb43fb91f1085605dc54181b7037600bc0e5814880eb4fb41c890770c9e189403b80cd02de01d45168a2b023609d424a849703f2282a03ac0cd02de01d40fe82a11fc907f69f683910c4a41dc327916b1402207447a874902364f542da849513ca27fc0fcd0b31ac101d61c88625019a01dc137807482df)) (q (ReplayFast.packedGroup 6 0x118c05d8b568093000457e804700ba01a41208b8100922e9c0d68b1b031e2d72024c00115fa431c1978b6d057e1edc11e8b56802f001c59e87790e26000457e805d002e2b84082812b098a0a2409440178f0a1f4c00b816b00e500762c3858100be039c0708b8115520cb442f826f03e22d5a00bc77d000e2cf400b90ff1635005e38a800115fa2a9c5df40078076005c00e8bb5098a2b840b490ff2422001c58d401d882a1e0437b87790efa00ec0008afd008e01742c38585003a2ec402480d701f603bc07a806917022b0c5548237047e08e4058808b16da2e4c5ab826f0dae0a7c0828ae0809305c420a877d0f1200ec2c28583007201161f68bac80731de43c2800115fa011c02e85830b020f4411780af00d100760b884270af2146a00bc7790e26000457e801715c2019c1448dd4802f1df438a803b00022bf4023805d0b0e16140b4914f0206043c36b8b1b011e2b0c07781a7027604e45df8ba709b60c9c19784d7175a2e4c5b68bb504920f42003c3010efa1c543c2873900022bf4023805d0b0e16142c0810b0dae023c0468ac3155246d413781a703ea04e45d38b57064e0c445c94001800e0004570810d229d0006003819d1636058c0008ba90076161c2c2810703462b0c022808f0dae1b643be86ff05322ed45dc8017029e49245d8401780022ea42c2803b000e067458d810703462b0c0228587011e1b5c3be8299176a005c3c9858309a6139c71c8bac800f2efc00e80070ab22cf42af855d17622ed42138b34803b494c5708007167a00045d485850b0616042698147177e157c2ae8bb1176a440c5d6804b081202fc3c587890efe0f4c223874f17020904558400780922c6c0038ae1235e00e4269801d1759001e0248b1b03522b0c0008ba9000e2ed42098b3d00ba055c3bf87271bbe014c0a6404980022ea40038bb508262cf40248ae1098a055c8939138809300045d48007176a104c02e8583235e134c01c8bad009202fa01cd1af167a00e407380e917022ec420f809e807346bc27584ed167a017454a85870b021e5c180810903fe04c45ab830b172608ec39681c6800f2efc0b38007253a2c6c59e91af15c2063c0008ba900722eb42108519041a2ee201cc05d0b0a160c2048bb9029e2ec486d8154800f2cf40008ba900762a542c285830b02134c27184e909ce2eb40258409017e1e2c3c887890efe1f4c39283d3003a2c6c0038ae10f2e05040ff8b56803b00045d484090b0602fc3bd8b3d00ba06a41678ac2800f111c02e85870b0a041c0c786d91bbe07140528ac325362aa2000c039170200045d880eb00ba001c030819d035206ac59e8ac3174e00341568e91003901865df8b1b00022ec40038bb5082e156c0308bad00ca068c5618b2f0f39019658d8061175a00045d88007176a156c20b8039170203ac02e8b3d003201940d78ac3050e023c5708ff3235e1c0426987b90a1101961df841d174e09e49c9820f123101860008bb1000e2ed42ad841700ba161481e84d500931e243da8508800f012458d800700c101260008bb100722e042c28115035630640d49103174e134c5618bad055a4ab4383801c800f00dc0248b3d084a059c01c8b8100022ec4075805d031e0314003808f011a2b0c5548b73045e3ecc2058064818b041c0248b3d031e00dc0008bb100ba161c2c28bbf02aa1c9436b804b00cb46f45d6404980022ec401c8b810b0e16142c1819d034a068c58d8ba715861a4c1568045011e2eb400e91030dfe040c08686d9006e2b82000c0391702108c0008bb501e62cf43c1819d045e2c6c0d281a3174e2b0c15680dd011e0314380877b0e6a1cfc0248b6d049209145c98b57048e01948d78ae081e703cc2ac8001176a059c9b440f380c202a45d6804b00722e040738001176a059c02e803700a60714392878901e6052494e814b005e2c6c55c808d155103ce2c2858309a60fca054c78f177100062118001015200dc01a8ae11552058407c804c8153106c01c8b81048200040548b3d01ce108c02e80ff175a2efc2ae815f09a6051402680f901e62aa456181810f760a820afc05d235e12045708ac300a601147f140ff8096039c02e85850b063b5c36e872b0f120fbc26991af15c2014c5ae40498b0e160c024400180722e0405480011679012610e82a905562e9c0d78ac2800308bc073805d0b0e160420d800116da09241228b9316ae057c3f3878d0e661ca40f9828903850006073805d0b0e160c0008ac3035e2efc5d3855d055208743a081c6800301242c385830556087439e873f0dba1c0400080c48153108c3c1819d163608bc01c8b810b0e160c0d281a3174e2b0c06e82ad24961c0439f878d043a2db4124807382be2e4a01cc5870b0600e421180ff00e62e4c0548b3d02c61e0c5c8822f16da0abc5da815f0fca1cf410f8325034a2e9a157c2af239102a601c8073172602a48d78ae100a60c0c5da82c9183208bc1258b1b16ae494487a8246860700e40de8bb909f6117c0058ae4815300e40398b93055e2ed405485591772117c57242af859208bc125831316ad01ce12780728153134c054841b05430174284428f80162ee2054c7bd0fa6057a04fc4d301fe01740b082a1009a2e4c117824b16ae0c4c5da841b0152057a030d25315c1014e0ca818f15522c6c7ac8bb88073014c59e803900c2) (ReplayFast.packedGroup 6 0x121c7a081f70066050c003401da5361204250849f239e13c200bd29b034e10d48da83711b020244076802f0ab231d455784851959003e00b801d1b3e003c0018c7b061e36cc0ad83151b4608ec61180e1060200b419b87630e52071c1cd8dcb1b3e2cb42ae81b51b92043485c80b2805b007463d8003002e003c1878db3005a0e6c6df402d864e494c69e401d802e069c0d18dbf1a7a00741938038803b00b4001800f02d203bc0e780171b96068c0d380391a7a011c1808c23006a054400e84db09ae37146e4848107a22abc6e3822f1b8203940ef401d9a7a00746df402d8006003c00b81a31a7a069c6df84d300720c9c00ec301066a054409f871d0e8a3ccc19b8f471b5a00b400e8da6808b0c04117833f1b660544193828c80730edc6d9402d846a08ec11f8da71b46218c6d64017802e00b402b40378afe0814244402f84460842016c3a5002d007615f821a802f005c1db8003002e068c00e830107723a746be88cd1d69006e00d8e6c803b0ec400b401b818e360c1958ea2802f003c00d9253002d006e09b81b4802f30540c88d50802b042c1938151161a22b2007c11f07620faa003c2f9063100060038bad00022bf400a8ae10b0a160c5df84db07e61e4c38f87fe800f001c5d480a9001d005600a816d04e6003a00ac00f000e2ea40008afd00ba2ed40248bb90f1e495c5d6802f081a005c8a78789167a1ed400d8508801f001c5d48a950b06003c5da8425002a00dc4618ae102da02cc34a8516802b2ec400a8b3d01d2001c5d4800115fa01742c2803915522efc2af801d15c206540e287250e561e243d18adf008a2eb200ec02d003900e600e8039000e2ea40768ad11771011695c8447267900e600e8bb100022bf4561802d15c20414022808b15522ee45d880071752000457e846925722eb401c84db177d00b6007928f176900765d8800115fa2c6c085801d1586023c022401d96360074044808d155203b4003802d1751007600a8b3d00022bf408580071752011c02e85870b0a1b64393801d155203b4048802da59a2ee200ec1911ea900560038ba9001e2ed42128bb102e2005458d801d155200d4046804b158603bc016804c8097000457e810b008900b62c2858700022bf400a8b1b021600745548035008e023436c8bb101ca017411784190dd100760038ba9001e2ed45dc8469003900560038ba9005a134c0cf8014805b000457e8007175246cc5708105006e2ec402385870b0a1ffc38b871b0db200b401c8bad23064ae4305804b25fa001c5d4800f176a46cc5708037084a2ec40008afd008e0174131819f045e2b0c06f8ed6809710645d840398b0a160c0e4402d8072067c561400f801e2cf45d880071752000457e804700ba161c2c2802d15c22ee48d982a3229e2c6c5548103006a023436c8717027601260008afd09ae2efa022c0df00022bf40238044805b00b45df40458b0e16145284039800e2ea4044808b259e2aa2016c00115fa041420b84d70ab61342007cbb1005a13ec00740178b0a160c26c83ee801f06f414740078b0a16040038017176a104c14c83d315c2111c5dc800f176211245548c35167a002c016c56104ed003e0038017176a0a64570800f02d216042c2841317720f4c223800b1581006e2ae8bbe801f001c00b8bb505322b842c2858108260f4c2238bb900362cf40008afd21fe2c6c0858583001e2eb42408ac3177e135c86f401ba29e15cc2a1802f005a044c1604017800e16142c0801b1762109c00b8b3d0af210541e9844701f9005e00d8bb1002e15ac5dc401780362ec42138017172605cc28d4017977216142c08007008a2aa401c844707a610245d6801b1762005c570800115fa0414024403981c2006c5d8800115fa005c5708105007600e42048bad0093120456192671bc9011600d8bb1084e44c201cc05300022bf4023805d181a1d3c5c0401b8b0a1604003841107a611245548bb9088e006c59e801d81ea15bc963854300aa144200dc5850b02001c20883d308922aa400b8ae1177200ec223800115fa041402385870b0a4a6c561801b0172022436c86ff1ba1006e2b69282802f001c02e8a950b0a16040b6841507a6111c00b8b3d00362e4c1398bb1089203a4554812f215a02cc44d802d004e0c04188826f017233945ab823100fa1a541148b6c8037090c00b8b3d0b021614003841507a6111c0b6803b00022bf40238587251e04bc58d810304e62ec4224883b15521b6494d808f1585005e2c08585000e10541e9844702da30d48d98aa908922ec45dc857914e2053a003c415000e2cf43be87150f0a1ce40008afd002e2ed400d8ae102da00e406b80e701d204cc00e8b8117622db458d8281052e2e4a01cc03b0ef2000457e804700ba01a401c8241170100e60008afd008e01743bc803b00d208bc00b8bb500362b840b682651762005c5da801b15c205b40038b3d0f021bdc3be8789007601145d6803901ee2aa4381928f163501162c2858307d9006e01d8779000e2cf400b8bb50efe1c9c3be87150f12000457e804700ba161c2c28583020a1b5c0258069009209045618b8101162aa407b801b172601dc21080448037000457e823b046a006c5ab8b6d057a2e9a025c007167a1de438987850e72000457e805f01ce03840748b8115522ec40298281024e2e4c1808bb9048e))) (q (q (ReplayFast.packedGroup 6 0xc63678a45024a28bc34f86d304ee00c453f842f140a00fc1c689ad0c3a012201fc6cf148a00c45028a7f085e0494517869f0da609dc022803f12d600e44d6804984b21fcc3b7806d0d522a32022c6cf148a0494517861d0c3226b45488039211e25ac0cc8a6e80631b4c13b86cf148a125c0928a2f05120a941b98a0500620dec56c8039250225ac0558649189e0b4c560827314b601cc8028c5080631b3c0928a2f140a0bb43698277148a0a241528031135a17fc6c9896b0eda1e1c52d9071151a40347f4852714dd00c63678a4505120a941b9838d00724a049bc896a80530b9c50e4027807a2a72003c16f039e004c00183a50762001c1dc81cd004e09dc848807311ce4fa417982451be2237c044919e804f073c0098003054a05bc13b80270daa00a448a8923120a1b2447a4027804e05bc0e7939f0da9009e003909102de004c1528003076e0e941d881cf039607340188045146e469c0138547045a005c47a404591c609dc10588ff008a248402485f9009a1fec76d82e11245013630e863723ce0b54304867b1efa166446f820726d22d8c27840458ce63ca440a886f1db623f47d188ec806342441d281cf0772239c9c9808501f9009e05382e6802705bc009909100ae00c41d283b1000e0ee402680452122015c01881cf04ee0edc1d283b109a6001c6b68ad9004e067c0388ea51b0a1d0c73740718a9e28744fa80911339009e1db83a50762001c0dd91b3004e0c6a031c25900c60adc148891e80c700d412c89f51db229e2026c3b100ae00c484883b7074a001c1dc8923140a28bc5488a7f02fa01140138d6d15b226b418d821923663692013c007039e073432f866905ee0be427980270a25011647382f3124e18bc06a8065000a06ea018ca7305cd009e068813480273b9400384b703121a9401384f907fa004a013c3b1076e197c8d9831a80230c9c0a881e4800f0ec400881a3034a0ee400382c7008a0674013816f0326082a014c6cf041617441734027834606941dc8007058e01140ce80031b2e009c3678ad8804f05bc02b4011839605240088003034606941dc8007058e01141d886f302de082a008c1cb07620edc00d40078762069400887b7004e001c31290591ada0a943cb8328800f009c00887b7008a06940ce81cf0772072c0e68029045a089412480310416000c03283170cc619a4026801b000e45c46588fd114ea2bc404b404d8f6e0c5c3d582d1233d00c61af86f30bce09ac53a814880531edc2a5872105362cc2013c16f00221edc02281a503460ee40e68027005a0a6c2a5806324a60c5c001820a804f004402281a5034606740e783b9039607343db80270492451411280310052494c14140278f6e494c18b8003054a238c62f82ad004e08b4848808c804f1edc2a58721040100460d281a30772072c0e68011009a22ec1108245004e01be0a3862f04da0b3427384ed04ce01c2013c1a503461aac0ce92e9008a073c1dc81cb0292006c0138119258a05bc0018077233e439416c4011834a068c35583b9033a073c0e580850c5a0edc03782a50f2e022c008808d85b2052408c90e48023021447384c10bda0042045d1ad065101de46d88e080df0214316801b0daa1a840f18011a38e18a4064869507f6014c008806f09dd01161db804500060ec40e5801b034606941dc807707620674022808b02de000c1138d97011902463118fa30d1220bc0a98219011f16cc53c408d858e36d46598e971cf2397c155823f131605f42d9843112f64ebc241408b87620114001865f1d1901de0228003076201dc0458b5f22e1022e03b804500060ec4929831b062e19a412287b71e420b0c008828a80ef011400183b10396006a022c3b1034a068c0ce83b9076e011403b808d235e0b14045408d9dc612dc04585ef0bca098416687b722e1022e152879701161d6c35587b68037006c0f44077876206940e780771d6d022e1528797235a1d6a03bc16f011209da022c1cf04ee06940d183b9058e238c022816f00ee0226491854f122901de0ce81a50762073c77280d90a223aca039c1fd124e07ea035c341067e0132033c10f0c42093418d40658492091418c4061849e201a02fc14703d50176217849726b20aea029c26701360564166404b9c963a72016c25f00a600bc12f92c7039e0e249a0903f005a15140254053874a0d7a025c2f505f60bf407a825f06b24b1c0cf929103b61aac7ae8709052900be029804b005e015e0e786d480a7014c3ae4055819a1b52029c25f23120a6c18483a106b5012e63f838b26ee40fa024c49711fd011e9f488e2808b39bc74582ab198100e61ba93b4806b153c13f402f8d4e0e62016c9a105cd007635088588037198c0f3401180fe004200bc0c7003500560558c1c801f003c8da81e1002e3ad400791b5002e000c00e816f036a072c0e7802d2156005469e8dcb01aa0244076929b123200bc5b9849f0186371c212855b1b9100be19f80451b6615342a889c2802b003c00b8003003a06d4180809101da4a6c6be8ec5005e0b0c117833f002a3a72017c49f01863af421282931d8100b67c8929a803b068c9298d80802f000c00791b506e24a6c30980ed034e06bc1c68bbd1b0210d400b801d0ca240d46b69277005a13c4244816d084a179c69c806b053900b694d8435236a0dc4309809101da) (ReplayFast.packedGroup 6 0x28ec01a8a0a803b004c00680150da609dc018801d0a9e14a200ec6d304ee005430d800d002600c441587a9276e125c0028289054a0dcc4af812d071a0072018c2771f021b143224013801a001400a861b05120a941b986d304ee29cc0098611007e00e40208497221a00c44ef898b141e3e8c4ee882b142e1ea400393b705a641c488e8a2904ea089416e8a2b0bce41ba018c2a504ee29cc020803113ce27744f7907113fe149c9274031854a29cc020849704de186c34487df1056209c416882f0dfa1ea43b586e3276e0b4c8389037006205dc0228049037a09ec2b48997148e299c20d82d702a6140c118859480931a641dd91af10862ba40d84045800e3b8c02f81b4807f0a241528a73000a00541c6803f0083282c4f2898d0d12420201fc289054a004c53980150da609dc01f8a0f13ba285c838827505c500fe3698277092e17e414482a506e6004c30883a3206e0e340068005002a186c34d803f13ce26044ee825913de010416f907113fd01062158ee3030a06240eb81ad03560ff451180a0807f184430d87df05da20ac41386fd0f321dac838912327d6094c2e9899120122692018c2ed022e0d444c889a504a60b72009c289054a29cc0068005002a186c369827700620e340098497007e3b4c02091231281010630d83312246260201fc61b13be25244c5868905aa4dc47c193b680630a241528a73001a001400a861b0da609dc00984970062277c4a4868901563e044158799089a0f2c5078f71079e28a2018c6d304ee005430d800505120a945398013092e00341b9801d12821f7c41587a9276e0b4c018895313ba25649d8800718ae080c2b3403185120a941b98005001a005430d8a7300261b4c13b8497003a2b04850895313ba25640038ee521fe132200ec0ab189642847584013941627949d6894c801b004c14482a5002a0014539800d06f61b3c0098289054a1b4c00a800514e62b6401c801d00533bd435b8040803b007450b837f13dd007613b942113ba209c3b58953141e44644f3401385ce001400a861b0da609dc009854f001a17e424b842f0a520aec7d88fa70f321ea4321864126664edc3ca88b301460b4c1298f031281004e00a81d90051003613e8a0a800b0a2415293f905ce005436982770d9e001400681bd00262b6400e8035141e410450b401d9496410452e400d800a0a2415293f905ce005436982770d9e003456c801d02ee00c401489f5022e2672018c035160e283a00ec6cf05120a949fc82e706e62b64232803f0d320e8c0ea400d800a0a2415293f905ce005408486d304ee1b3c35092530062003427d8511250641848e780b324c220c40b683d109a6101c80d86830d2a040c8c68b9b15b23e040da882d07420e8c3718bd7003a01142b2854f14ee16d40474045838206fc0ba8ccd00d235ac6b487931105007646185b51179003600e8289054a0dcc369800d04ed00c600e8289054a1194929800527f20b9c307801506e61b4c13b86a1282a19bc087928f25e243fc747818d034201e40e98083010211cc04c83e316ee07e45678f5f0dc200c42a7855d0ab627b44ce403182ca1584119401d85120a942329253000a4fe4173860f002a0dcc36982770d9e1a8424a8463019e00740bb866f021e0684313847f036e13c456c83a307f2273434b89d100ea07fc22c401d85120a9423280cf08c6117c929800527f20b9c00a83730da609dc36782b9036a0dec1d083a303a64f7c96e823f067a1d9408e82091c6e3e0416b82d5105644ac3a68c7f05361edc0d9837b0c3609dc06084810b622e6c031925914323ae2002c289054a119430783730d420e34002801d006100fe1d984630c9900c631780d50362494c1d98463015900761c68289054a1194307837302121b3c35083b900260edc0c180d505e60074317812100a60c5c18d82851e423d2433483ff086d007632f91710d2e00740f6806508be096a002c289054a4fe4173866f071a183c1b981090d4218bc0d0819703ba00140878067050a0ed41a080d511ce09440f6401585120a9400a93f9024a00c433794150d9e28bc53f817d08ca296c36982770c1e04243508a05007e2a340fc896b04ae1fa43b787710e9a1f248f982ef14de10ac003804515220b2c56c932f1359011684780ca807f1b3c14482a5002a4fe40928a7f14b628bc0be86d304ee1a7c2588a0505da160433a803f14de42447f440318d9e0a24152801527f229fc2328a5b09620494517817d0da609dc34f83730d422814176803112d607e454685810cea00fc537804505de174c0c18ad906a21db4836884c808b1b3c0928a2f05da1a7c3e287cb20da3dcc54887f3135a1ff416d845d192100fe347901723e100c63678a05024a28bc14482a5002a4fe453f817d08ca296c369827706e6095c3f487710f9247cc8428a6f000e36642af855d1b6e36e423180cf185900563678125145e0a2415283730da609dc5228497002a05dc0be8a7f006225ac0558331158a26b41c680bd087e07ec069804e8063291434f8a0505da00c48388a8c806316d454880310d2a089a018ca5b14de038c3478802802b00c43678a45024a28bc14482a506e61b4c13b8a05007e26b41c6803912d602f400a403f8bf21a7c30e82590bfe1fcc4b5876f0eda1e1c8388a8d0b021aa4459842b14fe3b8c537900d14b5)) (q (ReplayFast.packedGroup 6 0x1c337941500860e6c005c3a10509001e00a80cd000a0e240038eb48013003400d92f6800f00140e7801d0ab20dec0b791a705fe1bcc01580010006013c08489cf206640ec2ef8028800b0d94001800182de001c013800520d2415400088de800f248c003803d1246001400388fb0c36013400488df20e242448f3400780260014003805900320d941c4801700460eea002c00b000a0a940269067102a3b6c01288e3005a3e8c4a08025000100b6012816f00022382012c00b0fb2005c7bc401d80ba05bc019818b0039003e066800e800b0e24006908d1e0a05bc82a825f0006009400282ff095a0eec0179291049a43dc334865f0cae003482a825f0d4e184c14e910b07b6015a006c37106ce002e00182a5004e002c0188f8b008e23ec153820b10023dcc417805e8017000c47d82a505d6005c00682770da201343399067102a3c4400588df1c9a45d40bb93d90415002e47d80270da200e402c804d0bee00b400580371d6900b61bd838d20e6238a006c16f0006013400188fb005a0a943b3867305d6156401d88f30a9e0034762403b91f6009c25b90e502ee036c7269389006e237a016c2a5000623e401c867311f6009c08d88e301aa423c1c688e700a6367200ec01d004d006e1c6801a80530c14043809500524abc52092f2804b0d9c016401782de00161da8005074600ec01386f30566009402280270746469c0a48b15002e0102012c03b004e00fc43d82a50746469c16d90ed0049011601d802705660e8c8d383b9162a0104022804918e9011601d8027056601041d191a7162a00fc379804507460ee400c804982ce005a020c8ef11e20104479851f11f101161d18027159e21ec15291a70d4e0b4c24a8051004a066c30b804d0bee1bec0f7403f87461bcc7c7812f24fa4154567403b87460ee401d827700b2006401f9253042500fe01d827700b20ee400c8af904d2092c5be8025054900ee2ac80128073001c013402d877200b2019c559003a013a013c90f004e23ec01988e3007223d408b8177019a00ec29a89148077013428f890480674fa40b7803311bd00e613b8851009900de9f4820a806b03e472a84a900d5008600d8003004241540b78981007226b456c8689154900860b780030036415430e80130ab2044456c801d004200d45178a0514fe0964550817d0562293a01ac61d0ab2044400e80210bee0e1c4ef8521141d008601a8045007600fc12c817d1009006e0008953000224ac02585f722ce205476d816f12d63e8c4a040018002006c16a88e280370084000816f00360e841da80051d12016c4914021800205bc019800102de17ec1b2892311c623d402680db054a186c445401b800205bc13780130ab2073c01b8389234e17441dd8acf162a238c026891500be20ac41488270e9a1ea43d886df1de20a944918255107a20e447a85fb0c36036c1c182b50fea4cbc31b80df042e247c20c822b0092006c2a983070041017e1788922806f00040b78033924623d49d788fa800305bc2fd8003021200cc16a89ad0072260430d916b275a20744c586a707120d942e882f520660004009899d04a6179c2f780cd0ab2073c4598393006e12844c64033800605bc2fd806100be26b401c89810c3645ac9d68013103a262c2ac87a90712365c58290330de6013c31b81870bce12540194061800605bc1b28ad90736004c06685c080bf09bc0b78013019a017c1d18e8280bf04f400182f5160a22dc74184b5128a2b3c03080f08093243c0b7804880bb033429a4049809229bc02e893d142d0176001804900ba209c36f8ffb215e299c1b5895880bb29bc0919069132d015e05a91bf2046167a02ac5590725014e750806e800b001402a404f800a05e2026c0051241012e0028968809300145364045800a28b2020c00511ed00fe0028a7c807700145014039800a26aa01ac005152500c60028378805300142a4402782de248a012c04b1a49007e979839b18b100760668ef4802b05bc009c0050da900362a280058d9e001449180130d36003400286d304ee1b3c46f8375120a005410a890f28422774257882911fe4fe429f82a50b4623d417484f512390056002800d0a4e247c342801311be10fc9e788e31dca05dc2da891d04ba41c447d817b054a09647c08eef1e7d004e009800511ea09bc30d800d0ba223ec0148ee511b24e92009c00501b623d4137869b001a1b4c13b890f284220a4413876b00264fe41528905095e0e7448e8025004d004e00286d304ee243c47f89dd12090036009800d05ce001401e4013800a2b32006c6cf000a248c1738005001a245400286d304ee004c47d88ff120a23d43648523054a19d488d81f91239004e36982770026153c55187c9096214942e28b0708a2209c3b5882b0f521eb430d8005002a18dc24a849b107220f447d8a9d11fe05fc1808109003a0b943f584fb170a0364003801e803b158457184cb099a0f2c33a932712390056369827700262a8c2a786e30c36001412086350ac642c420d850301ce20e441e8fb280270014482400d8c361b4c13b85f9092e00342a78aa300ba10bc3ea86c70f921e6c01d841520420aec22785250ac642c43d480a30c8e03840ae93b711660b4c120825304e24264781884a801b2454002c6d304ee0a241528015000a003400982e7006200742a1911a8063) (q (ReplayFast.packedGroup 3 0x13c424081b9071a0082001c015039e005406680031b0200241f54003800e00540668055000a06a40d684d300060c0400e80130cde002c5fb92f318b202dc1d783c300223002005c099236a0034142803500d6143400c4005802a00740018013000a001c00b8093065a19bca0a8043001a002a00bc005002a033400b4005802a03349798005002a007406683eb282a19bc97983af003e0e6c021809d11ba00543688ad880270054253801503a2004c00a80cd07d64bcc00180550602134c1d7801f0756300408083c3035200445fb4013802a033407a8013002f00246c0401380fe01f403d8b7301ea00540498003003a) (ReplayFast.packedGroup 1 0x200540e78005000633fc002800f0029001600a86d10ab2013c001925300064a3c00a81cf0032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31423 : (runProg 6 (evenMask 217) (s31423,get4 s31423 0) p31423).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z232 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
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
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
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
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h30 h46 h52 h56 h60 h64 h78 h79 h91 h96 h103 h106 h111 h124 h128
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u116 := (R u52 Z2666 52)
  have u53 := Z2719
  have u117 := Z2720
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31423 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3830,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z897,(R (R (R Z5500 u60 60) u91 91) u124 124),Z897,Z897⟩,⟨Z1805,Z6736,Z1805,Z1805⟩,⟨(R u53 Z2760 53),Z7437,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z171 68),(R Z4364 u91 91),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1107,(R (R Z5840 u60 60) u124 124),Z1107,Z1107⟩,⟨(R u103 Z2010 103),(R Z6907 u30 30),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7647 u30 30),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z384,(R (R Z4859 u78 78) u106 106),Z384,Z384⟩,⟨Z1288,Z6202,Z1288,Z1288⟩,⟨Z2249,(R Z7085 u30 30),Z2249,Z2249⟩,Z3385⟩,⟨⟨Z619,(R (R (R Z5219 u60 60) u91 91) u124 124),Z619,Z619⟩,⟨Z1568,(R Z6453 u30 30),Z1568,Z1568⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7259,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3879,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z944,Z5565,Z944,Z944⟩,⟨(R u68 Z1853 68),Z6773,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2819 53),(R Z7457 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z225,(R Z4584 u106 106),Z225,Z225⟩,⟨Z1126,Z5974,Z1126,Z1126⟩,⟨(R u103 Z2058 103),(R Z6961 u30 30),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7699,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z440,(R (R (R Z4901 u60 60) u78 78) u124 124),Z440,Z440⟩,⟨Z1340,Z6262,Z1340,Z1340⟩,⟨Z2310,(R Z7131 u30 30),Z2310,Z2310⟩,Z3452⟩,⟨⟨(R u79 Z734 79),(R (R Z5295 u60 60) u124 124),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z6518 u46 46),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2611,(R Z7310 u30 30),Z2611,Z2611⟩,Z3691⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4048 u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u52 (R u4 Z989 4) 52),(R (R Z5699 u60 60) u124 124),(R u52 (R u4 Z989 4) 52),(R u52 (R u4 Z989 4) 52)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6820,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u57 Z2920 57),(R Z7518 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z281,(R (R Z4683 u60 60) u124 124),Z281,Z281⟩,⟨Z1165,Z6054,Z1165,Z1165⟩,⟨(R Z2131 u106 106),(R Z7006 u111 111),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3232 u64 64),(R (R Z7759 u30 30) u46 46),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z519 u15 15),(R (R (R Z5099 u60 60) u91 91) u124 124),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u96 Z1432 96),Z6314,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2388,Z7190,Z2388,Z2388⟩,Z3503⟩,⟨⟨Z773,Z5382,Z773,Z773⟩,⟨(R u65 Z1692 65),(R (R Z6558 u30 30) u111 111),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2721 53),(R Z7373 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3733⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4241 u60 60) u124 124),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1059 117),Z5796,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1963,(R Z6865 u46 46),Z1963,Z1963⟩,⟨(R u121 Z2939 121),(R Z7591 u30 30),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4767 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1219 96),(R Z6129 u30 30),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2217,Z7059,Z2217,Z2217⟩,Z3333⟩,⟨⟨(R u68 Z574 68),(R (R Z5175 u60 60) u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1498,Z6378,Z1498,Z1498⟩,⟨Z2472,(R Z7224 u111 111),Z2472,Z2472⟩,Z3581⟩,⟨⟨(R u65 Z849 65),(R Z5445 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1761,(R Z6678 u111 111),Z1761,Z1761⟩,⟨(R u117 Z2742 117),(R Z7413 u30 30),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3837,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z908,Z5523,Z908,Z908⟩,⟨(R u4 Z1822 4),Z6740,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2784 117),(R Z7441 u111 111),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z175,(R (R Z4410 u60 60) u124 124),Z175,Z175⟩,⟨Z1114,(R (R Z5854 u60 60) u124 124),Z1114,Z1114⟩,⟨(R (R u103 Z2024 103) u111 111),Z6934,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨(R u57 Z3012 57),(R Z7656 u46 46),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4868 u78 78),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1316,(R Z6218 u46 46),Z1316,Z1316⟩,⟨(R Z2267 u60 60),Z7098,(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3412⟩,⟨⟨(R u79 Z640 79),Z5228,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u96 (R u79 Z1582 79) 96),Z6462,(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7274 u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3883,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z967 u91 91),(R (R Z5574 u60 60) u124 124),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z1865 u116 116),Z6782,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u117 Z2845 117),(R Z7464 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z243,Z4604,Z243,Z243⟩,⟨Z1134,(R Z5989 u30 30),Z1134,Z1134⟩,⟨Z2067,(R Z6967 u46 46),Z2067,Z2067⟩,⟨Z3158,(R Z7719 u46 46),Z3158,Z3158⟩⟩,⟨⟨Z462,Z5059,Z462,Z462⟩,⟨Z1348,Z6274,Z1348,Z1348⟩,⟨(R Z2319 u46 46),Z7139,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3471⟩,⟨⟨(R u79 Z742 79),Z5305,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u96 Z1644 96),(R Z6537 u30 30),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2658,(R Z7333 u30 30),Z2658,Z2658⟩,Z3710⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4178 u60 60) u124 124),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1004 68),(R Z5760 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1937,(R Z6835 u46 46),Z1937,Z1937⟩,⟨(R u57 Z2927 57),(R Z7526 u30 30),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R Z307 u15 15) u39 39),(R (R Z4721 u60 60) u124 124),(R (R Z307 u15 15) u39 39),(R (R Z307 u15 15) u39 39)⟩,⟨Z1177,Z6074,Z1177,Z1177⟩,⟨(R Z2157 u46 46),Z7038,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3237,(R Z7799 u46 46),Z3237,Z3237⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z5112 u60 60) u124 124),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1469 u30 30),Z6326,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2399 u78 78) u106 106),Z7194,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,Z3531⟩,⟨⟨(R Z784 u32 32),Z5390,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1706,Z6606,Z1706,Z1706⟩,⟨(R u53 Z2726 53),(R Z7388 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3739⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4252,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1067 117),(R (R Z5808 u60 60) u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1968,(R (R Z6878 u46 46) u111 111),Z1968,Z1968⟩,⟨(R u121 Z2944 121),Z7599,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4794 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u57 Z1239 57),Z6146,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2225,Z7069,Z2225,Z2225⟩,Z3351⟩,⟨⟨(R u68 Z583 68),(R (R Z5190 u60 60) u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1530 96),Z6402,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7240,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3589⟩,⟨⟨Z864,(R (R Z5472 u91 91) u106 106),Z864,Z864⟩,⟨Z1765,Z6718,Z1765,Z1765⟩,⟨(R u117 Z2747 117),(R Z7419 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3866,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z915,(R Z5550 u106 106),Z915,Z915⟩,⟨(R u4 Z1831 4),(R Z6754 u30 30),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2788 117),(R Z7447 u30 30),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4501 u60 60) u124 124),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1118,(R (R Z5867 u60 60) u124 124),Z1118,Z1118⟩,⟨(R (R u103 Z2028 103) u111 111),Z6940,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨(R u121 Z3036 121),(R Z7675 u111 111),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4875 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1328,Z6234,Z1328,Z1328⟩,⟨(R (R Z2289 u106 106) u124 124),Z7112,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,Z3418⟩,⟨⟨Z654,(R (R (R Z5274 u60 60) u106 106) u124 124),Z654,Z654⟩,⟨(R u96 (R u79 Z1589 79) 96),(R Z6478 u46 46),(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨Z2560,(R Z7280 u111 111),Z2560,Z2560⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3982 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z973 4),Z5586,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1881 53),(R Z6789 u46 46),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u56 (R u52 Z2865 52) 56),Z7474,(R u56 (R u52 Z2865 52) 56),(R u56 (R u52 Z2865 52) 56)⟩⟩,⟨⟨Z251,Z4616,Z251,Z251⟩,⟨Z1151,Z6002,Z1151,Z1151⟩,⟨(R u57 Z2089 57),(R Z6978 u46 46),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z7735 u30 30),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R Z490 u106 106),Z5076,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1363,Z6294,Z1363,Z1363⟩,⟨(R Z2342 u111 111),(R Z7154 u46 46),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3488⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5324 u60 60) u91 91) u124 124),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z6545 u30 30),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R Z2662 u116 116),Z7347,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4193 u91 91),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1018 u116 116),(R (R (R Z5771 u60 60) u106 106) u124 124),(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨(R Z1949 u46 46),(R Z6843 u30 30),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2931 121),Z7567,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u103 (R u79 Z322 79) 103),(R (R Z4726 u60 60) u124 124),(R u103 (R u79 Z322 79) 103),(R u103 (R u79 Z322 79) 103)⟩,⟨Z1181,(R Z6090 u111 111),Z1181,Z1181⟩,⟨(R Z2162 u46 46),Z7045,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u128 (R u96 Z3300 96) 128),(R (R Z7843 u46 46) u111 111),(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨(R u4 Z554 4),Z5137,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1473,(R Z6338 u111 111),Z1473,Z1473⟩,⟨Z2407,(R Z7198 u46 46),Z2407,Z2407⟩,Z3547⟩,⟨⟨(R u96 Z804 96),Z5402,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1734,Z6630,Z1734,Z1734⟩,⟨(R u53 Z2732 53),Z7400,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3754⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4312,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1079,Z5817,Z1079,Z1079⟩,⟨Z1972,Z6890,Z1972,Z1972⟩,⟨(R u57 Z2952 57),(R Z7620 u111 111),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4804 u78 78) u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u57 Z1253 57),Z6170,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2237 u111 111),Z7073,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3357⟩,⟨⟨(R u68 Z590 68),Z5199,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1537 96),Z6414,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u128 Z2494 128),(R Z7244 u46 46),(R u128 Z2494 128),(R u128 Z2494 128)⟩,Z3595⟩,⟨⟨Z887,(R Z5479 u91 91),Z887,Z887⟩,⟨(R Z1790 u39 39),Z6722,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u117 Z2752 117),Z7425,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3875,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z935,Z5558,Z935,Z935⟩,⟨(R u52 (R u4 Z1837 4) 52),Z6767,(R u52 (R u4 Z1837 4) 52),(R u52 (R u4 Z1837 4) 52)⟩,⟨(R u56 (R u53 Z2807 53) 56),Z7453,(R u56 (R u53 Z2807 53) 56),(R u56 (R u53 Z2807 53) 56)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4566 u106 106),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1122,Z5958,Z1122,Z1122⟩,⟨(R u56 Z2046 56),Z6946,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7691 u30 30),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4886 u60 60) u78 78) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1336,Z6250,Z1336,Z1336⟩,⟨(R Z2293 u124 124),Z7123,(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3425⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5283,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u96 Z1635 96),Z6502,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R Z2607 u116 116),(R Z7297 u30 30),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3675⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z4037 u60 60) u78 78) u124 124),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z982 4),(R (R Z5677 u60 60) u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1905 117),Z6809,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z2914 57),Z7501,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4664 u60 60) u124 124),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1156,(R Z6018 u111 111),Z1156,Z1156⟩,⟨(R u121 Z2123 121),(R Z6996 u30 30),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u128 Z3199 128),(R (R Z7745 u30 30) u111 111),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R Z514 u15 15),Z5087,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R Z1418 u60 60),Z6306,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R Z2347 u111 111),(R Z7178 u30 30),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3495⟩,⟨⟨(R (R u79 Z756 79) u111 111),(R (R Z5360 u60 60) u124 124),(R (R u79 Z756 79) u111 111),(R (R u79 Z756 79) u111 111)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R Z6553 u30 30) u46 46),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u56 (R u52 Z2673 52) 56),(R Z7357 u30 30),(R u56 (R u52 Z2673 52) 56),(R u56 (R u52 Z2673 52) 56)⟩,Z3727⟩⟩,⟨⟨⟨(R u4 Z149 4),Z4206,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u53 Z1038 53),(R (R (R Z5786 u60 60) u106 106) u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1955,(R Z6852 u46 46),Z1955,Z1955⟩,⟨(R u121 Z2935 121),(R Z7578 u30 30),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4751 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1203 u32 32),Z6112,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2198,Z7055,Z2198,Z2198⟩,Z3319⟩,⟨⟨(R u4 Z561 4),(R (R Z5162 u60 60) u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1485,(R Z6362 u30 30),Z1485,Z1485⟩,⟨Z2454,Z7220,Z2454,Z2454⟩,Z3568⟩,⟨⟨(R u1 Z819 1),(R (R Z5416 u60 60) u124 124),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1739,Z6654,Z1739,Z1739⟩,⟨(R u117 Z2738 117),Z7405,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4338 u91 91),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1100 u30 30),(R (R Z5829 u60 60) u124 124),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1976,Z6896,Z1976,Z1976⟩,⟨(R u57 Z2956 57),(R Z7643 u30 30),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4812 u78 78) u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1271 121),Z6186,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2241 u111 111),Z7077,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3376⟩,⟨⟨Z606,(R Z5213 u91 91),Z606,Z606⟩,⟨(R Z1551 u78 78),Z6430,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2498,(R Z7251 u30 30),Z2498,Z2498⟩,Z3613⟩,⟨⟨Z891,(R (R (R Z5491 u60 60) u91 91) u124 124),Z891,Z891⟩,⟨(R u103 Z1797 103),Z6731,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u56 (R u53 Z2756 53) 56),(R Z7430 u46 46),(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3832,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z899,(R (R (R Z5506 u60 60) u91 91) u124 124),Z899,Z899⟩,⟨(R u103 Z1808 103),Z6737,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u53 Z2761 53),Z7438,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4382 u106 106),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1108,(R (R Z5844 u60 60) u124 124),Z1108,Z1108⟩,⟨(R u103 Z2013 103),(R Z6914 u111 111),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2999,(R (R Z7648 u30 30) u46 46),Z2999,Z2999⟩⟩,⟨⟨Z387,(R (R Z4862 u78 78) u106 106),Z387,Z387⟩,⟨Z1302,Z6206,Z1302,Z1302⟩,⟨Z2255,Z7087,Z2255,Z2255⟩,Z3386⟩,⟨⟨(R u79 Z637 79),(R Z5220 u91 91),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1571,(R Z6454 u30 30),Z1571,Z1571⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7261 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3880,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z956,(R (R Z5569 u60 60) u124 124),Z956,Z956⟩,⟨(R u68 Z1857 68),(R Z6775 u46 46),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2821 53),Z7461,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z228,(R Z4588 u106 106),Z228,Z228⟩,⟨Z1127,Z5978,Z1127,Z1127⟩,⟨(R u103 Z2060 103),Z6963,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7701 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z453,(R (R (R Z4902 u60 60) u78 78) u124 124),Z453,Z453⟩,⟨Z1344,Z6266,Z1344,Z1344⟩,⟨Z2313,(R Z7132 u30 30),Z2313,Z2313⟩,Z3456⟩,⟨⟨(R u79 Z736 79),Z5297,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z6520 u46 46),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2613,(R Z7316 u46 46),Z2613,Z2613⟩,Z3692⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4122,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u52 (R u4 Z990 4) 52),(R (R Z5705 u60 60) u124 124),(R u52 (R u4 Z990 4) 52),(R u52 (R u4 Z990 4) 52)⟩,⟨(R u117 Z1914 117),Z6823,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2921 57),(R Z7522 u30 30),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),(R (R Z4697 u60 60) u124 124),(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨Z1172,(R Z6061 u30 30),Z1172,Z1172⟩,⟨Z2140,Z7009,Z2140,Z2140⟩,⟨(R Z3233 u64 64),(R (R Z7760 u30 30) u111 111),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z523,(R Z5100 u91 91),Z523,Z523⟩,⟨(R (R Z1444 u91 91) u124 124),Z6316,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R (R Z2396 u78 78) u106 106),Z7191,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,Z3505⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z5383,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u65 Z1694 65),Z6570,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2722 53),Z7377,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3735⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4242 u60 60) u124 124),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1062 117),(R (R Z5799 u60 60) u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1965,Z6869,Z1965,Z1965⟩,⟨(R u121 Z2941 121),(R Z7592 u30 30),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4781 u60 60) u78 78) u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 Z1222 96),(R Z6130 u30 30),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2219,Z7062,Z2219,Z2219⟩,Z3337⟩,⟨⟨(R u68 Z577 68),(R (R Z5180 u60 60) u124 124),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1499,Z6382,Z1499,Z1499⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7228 u30 30),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3583⟩,⟨⟨(R u65 Z851 65),(R Z5446 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1762 u106 106),(R (R Z6690 u46 46) u111 111),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2743 117),Z7414,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3840,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z911,(R (R Z5529 u60 60) u124 124),Z911,Z911⟩,⟨(R u4 Z1825 4),Z6742,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2785 117),(R Z7444 u30 30),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4412 u60 60) u124 124),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1115,(R (R Z5860 u60 60) u124 124),Z1115,Z1115⟩,⟨(R (R u103 Z2025 103) u111 111),Z6935,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨(R u57 Z3013 57),(R Z7657 u111 111),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4869 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1317,(R Z6220 u46 46),Z1317,Z1317⟩,⟨(R Z2268 u60 60),(R Z7103 u46 46),(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3413⟩,⟨⟨(R u79 Z641 79),(R (R Z5232 u60 60) u124 124),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u96 Z1583 96),Z6466,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7275 u111 111),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3884,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z968 u91 91),(R (R Z5578 u60 60) u124 124),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1871,(R Z6783 u30 30),Z1871,Z1871⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z7465 u111 111),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨Z248,(R (R Z4609 u60 60) u124 124),Z248,Z248⟩,⟨Z1135,(R Z5990 u30 30),Z1135,Z1135⟩,⟨(R Z2082 u120 120),(R Z6972 u30 30),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7720 u111 111),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z464,(R (R Z5070 u60 60) u124 124),Z464,Z464⟩,⟨Z1349,(R Z6278 u46 46),Z1349,Z1349⟩,⟨(R Z2320 u46 46),(R Z7141 u46 46),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3472⟩,⟨⟨(R u79 Z743 79),(R (R Z5310 u60 60) u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z6538 u30 30),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2659,Z7334,Z2659,Z2659⟩,Z3712⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4179 u60 60) u124 124),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1008 68),(R (R (R Z5765 u60 60) u106 106) u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1945 u46 46),(R Z6839 u30 30),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2928 57),(R (R Z7527 u30 30) u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z310,(R (R Z4722 u60 60) u124 124),Z310,Z310⟩,⟨Z1178,Z6078,Z1178,Z1178⟩,⟨(R Z2158 u46 46),Z7041,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R Z3263 u111 111),Z7803,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z546,Z5114,Z546,Z546⟩,⟨(R Z1470 u30 30),Z6330,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2400 u78 78) u106 106),Z7195,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,Z3534⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R (R Z5394 u60 60) u124 124),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1712,Z6610,Z1712,Z1712⟩,⟨(R u53 Z2728 53),(R (R Z7392 u46 46) u111 111),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3741⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4254 u91 91),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1069 117),Z5809,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1969,Z6886,Z1969,Z1969⟩,⟨(R u121 Z2945 121),Z7600,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4796 u60 60) u78 78) u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1242 57),Z6148,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2230,Z7070,Z2230,Z2230⟩,Z3352⟩,⟨⟨(R u68 Z586 68),(R (R Z5191 u60 60) u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1531,Z6406,Z1531,Z1531⟩,⟨Z2491,Z7241,Z2491,Z2491⟩,Z3591⟩,⟨⟨Z877,(R Z5473 u91 91),Z877,Z877⟩,⟨(R Z1787 u39 39),Z6719,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u117 Z2748 117),(R Z7420 u111 111),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3868,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z916,Z5551,Z916,Z916⟩,⟨(R u4 Z1833 4),Z6758,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2789 117),(R Z7448 u30 30),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4502 u60 60) u124 124),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1119,(R (R Z5872 u60 60) u124 124),Z1119,Z1119⟩,⟨(R (R u103 Z2029 103) u111 111),Z6941,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R u121 Z3037 121),(R Z7678 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4876 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1330,Z6238,Z1330,Z1330⟩,⟨(R Z2290 u106 106),(R Z7114 u46 46),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3420⟩,⟨⟨Z657,(R Z5276 u106 106),Z657,Z657⟩,⟨(R u79 Z1593 79),(R Z6493 u30 30),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u52 Z2576 52),Z7294,(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3984 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z976 4),(R (R (R Z5669 u60 60) u106 106) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1888 53),Z6794,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u56 Z2869 56),(R Z7475 u46 46),(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨Z254,(R (R Z4637 u60 60) u124 124),Z254,Z254⟩,⟨Z1152,Z6006,Z1152,Z1152⟩,⟨(R u57 Z2095 57),(R Z6992 u30 30),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u128 Z3196 128),(R Z7736 u30 30),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z5080,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1367,Z6296,Z1367,Z1367⟩,⟨(R Z2344 u111 111),(R Z7159 u46 46),(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3489⟩,⟨⟨(R (R u79 Z753 79) u111 111),Z5331,(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨(R u96 Z1649 96),(R Z6546 u30 30),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2665,(R Z7349 u46 46),Z2665,Z2665⟩,Z3722⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4194 u91 91),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1023,(R Z5773 u106 106),Z1023,Z1023⟩,⟨(R Z1950 u46 46),(R (R Z6844 u30 30) u46 46),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u121 Z2932 121),(R Z7568 u30 30),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u103 Z323 103),(R (R Z4727 u60 60) u124 124),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1182,Z6102,Z1182,Z1182⟩,⟨Z2189,Z7047,Z2189,Z2189⟩,(R u128 (R u96 Z3306 96) 128)⟩,⟨⟨(R u4 Z555 4),(R (R (R Z5154 u60 60) u106 106) u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1476,Z6350,Z1476,Z1476⟩,⟨Z2413,(R Z7199 u111 111),Z2413,Z2413⟩,Z3548⟩,⟨⟨Z811,(R (R Z5405 u60 60) u124 124),Z811,Z811⟩,⟨Z1735,Z6634,Z1735,Z1735⟩,⟨(R u53 Z2735 53),(R Z7401 u30 30),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4314 u91 91),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1082,(R (R Z5820 u60 60) u124 124),Z1082,Z1082⟩,⟨Z1973,(R Z6891 u30 30),Z1973,Z1973⟩,⟨(R u57 Z2953 57),(R Z7633 u30 30),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4805 u78 78) u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u57 Z1254 57),Z6174,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2238 u111 111),Z7074,(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3359⟩,⟨⟨(R u68 Z592 68),Z5202,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1539 96),Z6418,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2495,(R Z7248 u30 30),Z2495,Z2495⟩,Z3596⟩,⟨⟨Z888,(R Z5480 u91 91),Z888,Z888⟩,⟨(R Z1791 u39 39),Z6725,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2753,Z7426,Z2753,Z2753⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3876,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z938,Z5559,Z938,Z938⟩,⟨(R u52 (R u4 Z1838 4) 52),Z6768,(R u52 (R u4 Z1838 4) 52),(R u52 (R u4 Z1838 4) 52)⟩,⟨(R u56 (R u53 Z2808 53) 56),Z7454,(R u56 (R u53 Z2808 53) 56),(R u56 (R u53 Z2808 53) 56)⟩⟩,⟨⟨(R u65 Z214 65),(R (R (R Z4577 u60 60) u106 106) u124 124),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1123,Z5962,Z1123,Z1123⟩,⟨(R u56 Z2050 56),(R Z6949 u30 30),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7692 u30 30),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4888 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1337,(R Z6253 u30 30),Z1337,Z1337⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z7124 u46 46),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3427⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5284,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u128 (R u96 Z1636 96) 128),Z6506,(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨(R Z2608 u116 116),Z7298,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3677⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z4038 u60 60) u78 78) u124 124),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z984 4),(R (R Z5684 u60 60) u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1907 117),(R Z6814 u46 46),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 Z2916 57),(R Z7502 u30 30),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z277,Z4674,Z277,Z277⟩,⟨Z1158,Z6030,Z1158,Z1158⟩,⟨(R u121 Z2125 121),(R (R Z6997 u30 30) u46 46),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u128 Z3200 128),(R Z7754 u30 30),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨(R Z515 u15 15),(R Z5088 u91 91),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R (R Z1419 u32 32) u60 60),Z6308,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨Z2376,Z7182,Z2376,Z2376⟩,Z3496⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z5362,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u96 Z1653 96),(R (R Z6554 u30 30) u46 46),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u56 (R u52 Z2678 52) 56),(R (R Z7358 u30 30) u46 46),(R u56 (R u52 Z2678 52) 56),(R u56 (R u52 Z2678 52) 56)⟩,Z3729⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z4214 u106 106),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u117 Z1053 117),(R (R (R Z5787 u60 60) u106 106) u124 124),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1957,(R Z6860 u111 111),Z1957,Z1957⟩,⟨(R u121 Z2936 121),Z7582,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4753 u78 78) u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 Z1210 96),Z6114,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2207,Z7056,Z2207,Z2207⟩,Z3321⟩,⟨⟨(R u4 Z563 4),Z5163,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1495,Z6366,Z1495,Z1495⟩,⟨Z2459,Z7221,Z2459,Z2459⟩,Z3570⟩,⟨⟨(R u65 Z840 65),(R Z5422 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1744,(R Z6658 u46 46),Z1744,Z1744⟩,⟨(R u117 Z2739 117),(R Z7407 u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4346 u91 91),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1101 u30 30),Z5831,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u103 Z2004 103),(R Z6897 u46 46),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u121 Z2977 121),(R Z7644 u30 30),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z377 68),(R (R (R Z4823 u60 60) u78 78) u124 124),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1279 121),Z6190,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2242,(R Z7078 u46 46),Z2242,Z2242⟩,Z3380⟩,⟨⟨Z608,(R Z5214 u91 91),Z608,Z608⟩,⟨Z1553,(R Z6434 u46 46),Z1553,Z1553⟩,⟨(R u128 Z2499 128),(R Z7252 u30 30),(R u128 Z2499 128),(R u128 Z2499 128)⟩,Z3620⟩,⟨⟨Z892,(R Z5493 u91 91),Z892,Z892⟩,⟨Z1799,Z6733,Z1799,Z1799⟩,⟨(R u56 (R u53 Z2757 53) 56),(R Z7431 u111 111),(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3833,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z901,(R (R (R Z5507 u60 60) u91 91) u124 124),Z901,Z901⟩,⟨Z1815,(R Z6738 u30 30),Z1815,Z1815⟩,⟨(R u53 Z2762 53),Z7439,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z173 68),Z4388,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1110,(R (R Z5850 u60 60) u124 124),Z1110,Z1110⟩,⟨(R u103 Z2016 103),Z6932,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u57 Z3010 57),(R (R Z7649 u30 30) u111 111),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R (R Z4865 u60 60) u78 78) u106 106) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1310 u30 30),Z6210,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2264,(R Z7091 u46 46),Z2264,Z2264⟩,Z3388⟩,⟨⟨(R u79 Z638 79),(R Z5221 u91 91),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R (R Z1574 u15 15) u32 32),(R Z6455 u30 30),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7262 u111 111),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3881,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z964 u91 91),Z5571,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1859 68),Z6780,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2843 117),Z7462,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z232,Z4593,Z232,Z232⟩,⟨Z1128,Z5982,Z1128,Z1128⟩,⟨(R u103 Z2061 103),Z6964,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7702 u111 111),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z459,Z5057,Z459,Z459⟩,⟨Z1346,Z6270,Z1346,Z1346⟩,⟨(R Z2316 u46 46),(R (R Z7133 u30 30) u46 46),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3469⟩,⟨⟨(R u79 Z737 79),(R (R Z5300 u60 60) u124 124),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z6522 u111 111),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u52 Z2623 52),Z7323,(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3696⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4130 u91 91),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z999 68),(R (R Z5706 u60 60) u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1917 117),(R Z6825 u46 46),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u57 Z2922 57),(R Z7523 u30 30),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z304 u39 39),(R (R Z4698 u60 60) u124 124),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1174,(R Z6062 u30 30),Z1174,Z1174⟩,⟨Z2151,(R Z7018 u46 46),Z2151,Z2151⟩,⟨(R Z3234 u64 64),(R (R (R Z7763 u30 30) u46 46) u111 111),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u79 Z526 79),(R Z5101 u91 91),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1447,Z6318,Z1447,Z1447⟩,⟨(R (R Z2397 u78 78) u106 106),(R Z7192 u30 30),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,Z3527⟩,⟨⟨(R Z780 u15 15),(R (R Z5387 u60 60) u124 124),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u65 Z1698 65),(R Z6588 u46 46),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2724 53),(R Z7379 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3737⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4244 u60 60) u124 124),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1064 117),Z5802,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1966,(R Z6870 u46 46),Z1966,Z1966⟩,⟨(R u121 Z2942 121),(R (R Z7593 u30 30) u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4783 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1231 u120 120),Z6138,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2223,(R Z7064 u46 46),Z2223,Z2223⟩,Z3339⟩,⟨⟨(R u68 Z580 68),(R (R Z5184 u60 60) u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1527 96),(R Z6386 u46 46),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7235 u111 111),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3585⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5451 u60 60) u91 91) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1763 u106 106),Z6713,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2744 117),Z7417,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3854,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z913,(R Z5542 u106 106),Z913,Z913⟩,⟨(R u4 Z1827 4),(R Z6744 u46 46),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2786 117),(R Z7445 u30 30),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u1 Z180 1),Z4416,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1116,(R (R Z5861 u60 60) u124 124),Z1116,Z1116⟩,⟨(R u103 Z2026 103),(R Z6936 u30 30),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u57 Z3014 57),Z7667,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4871 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1322,(R Z6222 u111 111),Z1322,Z1322⟩,⟨Z2273,(R Z7108 u30 30),Z2273,Z2273⟩,Z3415⟩,⟨⟨(R Z650 u78 78),(R (R Z5255 u60 60) u124 124),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u96 (R u79 Z1587 79) 96),Z6470,(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7278,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3885,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z969 u91 91),(R (R Z5584 u60 60) u124 124),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u53 Z1877 53),Z6784,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2847 117),Z7468,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z249,(R (R Z4610 u60 60) u124 124),Z249,Z249⟩,⟨Z1137,Z5994,Z1137,Z1137⟩,⟨Z2083,Z6976,Z2083,Z2083⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7724 u111 111),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R Z487 u78 78),Z5072,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1351,(R Z6280 u46 46),Z1351,Z1351⟩,⟨Z2328,Z7147,Z2328,Z2328⟩,Z3473⟩,⟨⟨(R u79 Z745 79),(R (R Z5311 u60 60) u124 124),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u96 Z1646 96),(R Z6541 u30 30),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R Z2660 u116 116),(R Z7339 u46 46),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3713⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4188,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1010 68),(R Z5766 u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1946 u46 46),(R Z6840 u30 30),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u57 Z2929 57),(R (R Z7528 u30 30) u111 111),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u103 (R u79 Z316 79) 103),(R (R Z4724 u60 60) u124 124),(R u103 (R u79 Z316 79) 103),(R u103 (R u79 Z316 79) 103)⟩,⟨Z1179,Z6082,Z1179,Z1179⟩,⟨(R Z2159 u46 46),Z7042,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u128 Z3293 128),(R Z7833 u46 46),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z5135 u60 60) u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1471 u30 30),(R Z6334 u46 46),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2402,Z7196,Z2402,Z2402⟩,Z3540⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z5396,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1723,(R Z6614 u46 46),Z1723,Z1723⟩,⟨(R u53 Z2729 53),Z7398,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3750⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4274 u106 106),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1070,(R (R Z5814 u60 60) u124 124),Z1070,Z1070⟩,⟨Z1970,Z6888,Z1970,Z1970⟩,⟨Z2946,(R Z7601 u46 46),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4799 u78 78) u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 Z1248 57),Z6150,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2235,Z7071,Z2235,Z2235⟩,Z3353⟩,⟨⟨(R u68 Z587 68),(R Z5193 u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1533,(R Z6409 u30 30),Z1533,Z1533⟩,⟨(R u128 Z2492 128),Z7242,(R u128 Z2492 128),(R u128 Z2492 128)⟩,Z3593⟩,⟨⟨Z882,(R Z5476 u91 91),Z882,Z882⟩,⟨(R Z1788 u39 39),Z6720,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u117 Z2750 117),Z7423,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3873,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z917,Z5552,Z917,Z917⟩,⟨(R u52 (R u4 Z1834 4) 52),(R Z6760 u46 46),(R u52 (R u4 Z1834 4) 52),(R u52 (R u4 Z1834 4) 52)⟩,⟨(R Z2805 u120 120),(R (R Z7449 u30 30) u46 46),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4503 u60 60) u124 124),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1120,(R Z5914 u30 30),Z1120,Z1120⟩,⟨Z2030,(R Z6942 u46 46),Z2030,Z2030⟩,⟨(R u121 Z3039 121),(R Z7679 u111 111),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4880 u60 60) u78 78) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1331,Z6242,Z1331,Z1331⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z7118 u30 30),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3422⟩,⟨⟨Z663,Z5277,Z663,Z663⟩,⟨Z1594,(R Z6494 u30 30),Z1594,Z1594⟩,⟨Z2585,Z7295,Z2585,Z2585⟩,Z3671⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z3987 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z978 4),(R Z5671 u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6795,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u56 (R u52 Z2878 52) 56),(R Z7479 u46 46),(R u56 (R u52 Z2878 52) 56),(R u56 (R u52 Z2878 52) 56)⟩⟩,⟨⟨Z264,(R (R Z4638 u60 60) u124 124),Z264,Z264⟩,⟨Z1153,Z6010,Z1153,Z1153⟩,⟨(R u57 Z2097 57),(R Z6994 u30 30),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u128 Z3197 128),(R (R Z7737 u30 30) u46 46),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z5081,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1394,Z6298,Z1394,Z1394⟩,⟨(R Z2345 u111 111),(R Z7163 u46 46),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3491⟩,⟨⟨(R (R u79 Z754 79) u111 111),(R (R Z5337 u60 60) u124 124),(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z6549 u30 30),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u56 (R u52 Z2667 52) 56),(R Z7353 u30 30),(R u56 (R u52 Z2667 52) 56),(R u56 (R u52 Z2667 52) 56)⟩,Z3725⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4196 u91 91),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u53 Z1027 53),(R (R (R Z5776 u60 60) u106 106) u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1952,(R (R Z6845 u30 30) u111 111),Z1952,Z1952⟩,⟨(R u121 Z2933 121),(R Z7574 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u103 (R u79 Z327 79) 103),(R (R Z4728 u60 60) u124 124),(R u103 (R u79 Z327 79) 103),(R u103 (R u79 Z327 79) 103)⟩,⟨(R u56 Z1186 56),Z6106,(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨Z2194,Z7048,Z2194,Z2194⟩,(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩,⟨⟨(R u4 Z557 4),(R Z5156 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1479,Z6358,Z1479,Z1479⟩,⟨(R (R Z2423 u15 15) u39 39),Z7209,(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,Z3550⟩,⟨⟨(R u1 Z814 1),(R (R Z5409 u60 60) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1736,(R Z6638 u46 46),Z1736,Z1736⟩,⟨(R u53 Z2736 53),Z7402,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3758⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4322 u91 91),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1088,Z5823,Z1088,Z1088⟩,⟨Z1974,Z6892,Z1974,Z1974⟩,⟨(R u57 Z2954 57),Z7637,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R (R Z4810 u60 60) u78 78) u91 91) u124 124),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1268 121),Z6176,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2239,Z7075,Z2239,Z2239⟩,Z3373⟩,⟨⟨Z595,(R (R Z5205 u60 60) u124 124),Z595,Z595⟩,⟨(R u96 Z1541 96),Z6422,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u128 Z2496 128),(R Z7249 u30 30),(R u128 Z2496 128),(R u128 Z2496 128)⟩,Z3606⟩,⟨⟨Z889,(R (R (R Z5485 u60 60) u91 91) u124 124),Z889,Z889⟩,⟨Z1793,Z6726,Z1793,Z1793⟩,⟨(R u56 (R u53 Z2754 53) 56),Z7428,(R u56 (R u53 Z2754 53) 56),(R u56 (R u53 Z2754 53) 56)⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3877,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z940,(R (R Z5563 u60 60) u124 124),Z940,Z940⟩,⟨(R u68 Z1848 68),(R Z6769 u30 30),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u56 (R u53 Z2810 53) 56),Z7455,(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩⟩,⟨⟨(R u65 Z218 65),(R (R (R Z4578 u60 60) u106 106) u124 124),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1124,Z5966,Z1124,Z1124⟩,⟨(R Z2052 u39 39),Z6952,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7693 u30 30) u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4891 u60 60) u78 78) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1338,(R Z6254 u30 30),Z1338,Z1338⟩,⟨Z2295,(R Z7128 u30 30),Z2295,Z2295⟩,Z3428⟩,⟨⟨(R u79 Z732 79),(R (R Z5289 u60 60) u124 124),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u96 Z1637 96),Z6510,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2609 u116 116),Z7301,(R Z2609 u116 116),(R Z2609 u116 116)⟩,Z3689⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z4039 u60 60) u78 78) u124 124),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u52 (R u4 Z986 4) 52),(R (R Z5690 u60 60) u124 124),(R u52 (R u4 Z986 4) 52),(R u52 (R u4 Z986 4) 52)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6818,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u57 Z2917 57),Z7506,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z4681 u60 60) u124 124),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1160,Z6042,Z1160,Z1160⟩,⟨(R u121 Z2126 121),(R (R Z6998 u30 30) u111 111),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3209,(R (R Z7755 u30 30) u46 46),Z3209,Z3209⟩⟩,⟨⟨Z517,(R Z5093 u91 91),Z517,Z517⟩,⟨(R (R Z1420 u32 32) u60 60),(R Z6309 u30 30),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨Z2377,(R Z7184 u46 46),Z2377,Z2377⟩,Z3498⟩,⟨⟨Z758,(R Z5376 u106 106),Z758,Z758⟩,⟨(R u1 Z1663 1),(R (R Z6556 u30 30) u46 46),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u56 (R u52 Z2679 52) 56),(R (R Z7359 u30 30) u111 111),(R u56 (R u52 Z2679 52) 56),(R u56 (R u52 Z2679 52) 56)⟩,Z3730⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4220,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1056 117),(R (R Z5793 u60 60) u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1959,Z6863,Z1959,Z1959⟩,⟨(R u121 Z2937 121),(R Z7584 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4754 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1213 96),Z6118,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2210,Z7057,Z2210,Z2210⟩,Z3327⟩,⟨⟨(R u4 Z564 4),Z5164,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1496,Z6370,Z1496,Z1496⟩,⟨Z2461,Z7222,Z2461,Z2461⟩,Z3575⟩,⟨⟨(R u65 Z843 65),(R Z5424 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1750,(R Z6662 u111 111),Z1750,Z1750⟩,⟨(R u117 Z2740 117),(R Z7408 u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z4358 u60 60) u91 91) u124 124),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1103,(R (R Z5835 u60 60) u124 124),Z1103,Z1103⟩,⟨(R u103 Z2007 103),Z6902,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u121 Z2979 121),(R Z7645 u30 30),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4825 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1280 121),(R Z6193 u30 30),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2243,Z7083,Z2243,Z2243⟩,Z3382⟩,⟨⟨Z609,(R Z5215 u91 91),Z609,Z609⟩,⟨Z1564,(R Z6438 u111 111),Z1564,Z1564⟩,⟨(R u128 Z2500 128),(R (R Z7253 u30 30) u46 46),(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3632⟩,⟨⟨Z894,(R Z5494 u91 91),Z894,Z894⟩,⟨(R u103 Z1802 103),Z6734,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u53 Z2758 53),(R Z7434 u30 30),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3835,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z903,(R Z5508 u91 91),Z903,Z903⟩,⟨Z1818,Z6739,Z1818,Z1818⟩,⟨(R u53 Z2763 53),(R Z7440 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4409 u60 60) u124 124),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1113,(R (R Z5851 u60 60) u124 124),Z1113,Z1113⟩,⟨(R u103 Z2022 103),Z6933,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u57 Z3011 57),Z7654,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4867 u78 78) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1313 u30 30),Z6214,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R Z2266 u60 60),(R Z7097 u30 30),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3390⟩,⟨⟨(R u79 Z639 79),Z5226,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u96 Z1581 96),(R Z6456 u30 30),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7266,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3882,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z966,Z5572,Z966,Z966⟩,⟨(R u68 Z1862 68),Z6781,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z7463,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨Z242,Z4602,Z242,Z242⟩,⟨Z1129,Z5986,Z1129,Z1129⟩,⟨(R u103 Z2065 103),Z6966,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7718,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z461,(R Z5058 u91 91),Z461,Z461⟩,⟨Z1347,Z6272,Z1347,Z1347⟩,⟨(R Z2318 u46 46),(R (R Z7134 u30 30) u111 111),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3470⟩,⟨⟨(R u79 Z739 79),(R (R Z5304 u60 60) u124 124),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u96 Z1643 96),(R Z6533 u30 30),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2639,(R Z7328 u46 46),Z2639,Z2639⟩,Z3707⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4150 u106 106),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1002 68),(R (R (R Z5758 u60 60) u106 106) u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1924,(R Z6829 u30 30),Z1924,Z1924⟩,⟨(R u57 Z2926 57),(R Z7525 u30 30),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),(R (R Z4699 u60 60) u124 124),(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨Z1176,Z6070,Z1176,Z1176⟩,⟨Z2152,(R Z7024 u111 111),Z2152,Z2152⟩,⟨(R Z3235 u64 64),Z7797,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u79 Z532 79),Z5106,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1458,Z6322,Z1458,Z1458⟩,⟨(R Z2398 u78 78),Z7193,(R Z2398 u78 78),(R Z2398 u78 78)⟩,Z3530⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z5389,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u65 Z1700 65),Z6602,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2725 53),(R Z7384 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3738⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4248,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1065 117),(R (R Z5804 u60 60) u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1967,(R Z6874 u46 46),Z1967,Z1967⟩,⟨(R u121 Z2943 121),(R (R Z7594 u30 30) u111 111),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4793 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1235,Z6142,Z1235,Z1235⟩,⟨Z2224,Z7068,Z2224,Z2224⟩,Z3341⟩,⟨⟨(R u68 Z581 68),Z5185,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1528 96),(R Z6390 u111 111),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7238 u30 30),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3586⟩,⟨⟨Z859,(R (R (R (R Z5470 u60 60) u91 91) u106 106) u124 124),Z859,Z859⟩,⟨(R Z1764 u106 106),Z6716,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u117 Z2745 117),Z7418,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3861,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z914,(R (R (R Z5548 u60 60) u106 106) u124 124),Z914,Z914⟩,⟨(R u52 (R u4 Z1828 4) 52),Z6752,(R u52 (R u4 Z1828 4) 52),(R u52 (R u4 Z1828 4) 52)⟩,⟨(R u117 Z2787 117),(R Z7446 u30 30),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z186 1),Z4420,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1117,(R (R Z5866 u60 60) u124 124),Z1117,Z1117⟩,⟨(R (R u103 Z2027 103) u111 111),Z6939,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R u57 Z3015 57),(R Z7674 u46 46),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4873 u60 60) u78 78) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1326,(R Z6224 u111 111),Z1326,Z1326⟩,⟨Z2275,Z7109,Z2275,Z2275⟩,Z3417⟩,⟨⟨Z653,(R Z5269 u106 106),Z653,Z653⟩,⟨(R u96 Z1588 96),Z6474,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7279 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3886,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z970,(R (R Z5585 u60 60) u124 124),Z970,Z970⟩,⟨(R u53 Z1879 53),Z6787,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z7470 u46 46),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨Z250,(R (R Z4612 u60 60) u124 124),Z250,Z250⟩,⟨Z1146,Z5998,Z1146,Z1146⟩,⟨(R u57 Z2086 57),Z6977,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z7733 u30 30),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z5073 u91 91),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1358,(R Z6282 u111 111),Z1358,Z1358⟩,⟨Z2330,Z7152,Z2330,Z2330⟩,Z3475⟩,⟨⟨(R u79 Z748 79),Z5312,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z6542 u30 30),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R Z2661 u116 116),(R Z7343 u30 30),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3715⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4190,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1013 68),(R Z5768 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1948 u46 46),(R Z6842 u30 30),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2930 121),(R Z7553 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u79 Z321 79),(R (R Z4725 u60 60) u124 124),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1180,(R Z6086 u46 46),Z1180,Z1180⟩,⟨(R Z2161 u46 46),(R Z7043 u30 30),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u128 (R u96 Z3294 96) 128),(R (R Z7837 u46 46) u111 111),(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨(R u4 Z551 4),Z5136,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1472 u30 30),(R Z6336 u46 46),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2404,Z7197,Z2404,Z2404⟩,Z3543⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R (R Z5400 u60 60) u124 124),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1729,(R Z6618 u111 111),Z1729,Z1729⟩,⟨(R u53 Z2731 53),Z7399,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3753⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4302 u60 60) u124 124),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1076,(R (R Z5815 u60 60) u124 124),Z1076,Z1076⟩,⟨Z1971,Z6889,Z1971,Z1971⟩,⟨(R u57 Z2951 57),(R Z7602 u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4803 u78 78) u91 91) u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u57 Z1250 57),(R Z6154 u46 46),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2236 u111 111),(R Z7072 u30 30),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3355⟩,⟨⟨(R u68 Z589 68),Z5194,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1535,(R Z6410 u30 30),Z1535,Z1535⟩,⟨Z2493,Z7243,Z2493,Z2493⟩,Z3594⟩,⟨⟨Z885,(R (R (R Z5478 u60 60) u91 91) u124 124),Z885,Z885⟩,⟨Z1789,(R Z6721 u30 30),Z1789,Z1789⟩,⟨(R u117 Z2751 117),(R Z7424 u30 30),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3874,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z922,(R (R Z5556 u60 60) u124 124),Z922,Z922⟩,⟨(R u4 Z1836 4),Z6766,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2806,(R (R Z7450 u30 30) u111 111),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z208 65),(R Z4556 u106 106),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1121,Z5954,Z1121,Z1121⟩,⟨(R u56 Z2044 56),(R Z6943 u111 111),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z7688 u30 30),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4882 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1335,Z6246,Z1335,Z1335⟩,⟨(R (R Z2292 u106 106) u124 124),Z7122,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3424⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5282 u60 60) u124 124),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u79 Z1595 79),Z6498,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2606,Z7296,Z2606,Z2606⟩,Z3674⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z3990 u78 78) u91 91),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u52 (R u4 Z980 4) 52),Z5675,(R u52 (R u4 Z980 4) 52),(R u52 (R u4 Z980 4) 52)⟩,⟨(R u117 Z1903 117),(R Z6796 u30 30),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R u56 Z2883 56) u64 64),(R (R Z7483 u46 46) u111 111),(R (R u56 Z2883 56) u64 64),(R (R u56 Z2883 56) u64 64)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4662 u60 60) u124 124),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1155,(R Z6014 u46 46),Z1155,Z1155⟩,⟨(R u121 Z2121 121),(R Z6995 u30 30),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u128 Z3198 128),(R (R Z7738 u30 30) u111 111),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨Z493,(R (R Z5085 u60 60) u124 124),Z493,Z493⟩,⟨(R Z1415 u32 32),Z6302,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2346,(R (R Z7167 u46 46) u111 111),Z2346,Z2346⟩,Z3493⟩,⟨⟨(R (R u79 Z755 79) u111 111),Z5339,(R (R u79 Z755 79) u111 111),(R (R u79 Z755 79) u111 111)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z6550 u30 30),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u56 (R u52 Z2672 52) 56),(R Z7356 u30 30),(R u56 (R u52 Z2672 52) 56),(R u56 (R u52 Z2672 52) 56)⟩,Z3726⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4198,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u53 Z1032 53),(R (R (R Z5780 u60 60) u106 106) u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1954,Z6850,Z1954,Z1954⟩,⟨(R u121 Z2934 121),(R Z7575 u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z334,Z4732,Z334,Z334⟩,⟨(R u56 Z1192 56),Z6110,(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨Z2196,(R Z7049 u46 46),Z2196,Z2196⟩,Z3317⟩,⟨⟨(R u4 Z560 4),Z5158,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1481,(R Z6361 u30 30),Z1481,Z1481⟩,⟨(R Z2424 u15 15),(R Z7217 u30 30),(R Z2424 u15 15),(R Z2424 u15 15)⟩,Z3563⟩,⟨⟨(R u1 Z817 1),(R (R Z5415 u60 60) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1738,(R Z6642 u111 111),Z1738,Z1738⟩,⟨(R u117 Z2737 117),Z7404,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3759⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4330 u91 91) u106 106),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1098 u30 30),(R (R Z5825 u60 60) u124 124),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1975,Z6893,Z1975,Z1975⟩,⟨(R u57 Z2955 57),(R Z7639 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4811 u78 78) u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1270 121),Z6182,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2240 u111 111),Z7076,(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3375⟩,⟨⟨Z599,Z5207,Z599,Z599⟩,⟨Z1544,Z6426,Z1544,Z1544⟩,⟨(R u128 Z2497 128),(R Z7250 u30 30),(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3610⟩,⟨⟨Z890,(R Z5487 u91 91),Z890,Z890⟩,⟨(R u103 Z1796 103),(R Z6727 u46 46),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u56 (R u53 Z2755 53) 56),Z7429,(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3878,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z941,Z5564,Z941,Z941⟩,⟨(R u68 Z1851 68),Z6770,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2817 53),Z7456,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z219 65),(R (R (R Z4580 u60 60) u106 106) u124 124),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1125,Z5970,Z1125,Z1125⟩,⟨(R u103 Z2057 103),Z6960,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7694 u30 30) u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z436,(R (R (R Z4895 u60 60) u78 78) u124 124),Z436,Z436⟩,⟨Z1339,Z6258,Z1339,Z1339⟩,⟨Z2308,(R Z7129 u30 30),Z2308,Z2308⟩,Z3430⟩,⟨⟨(R u79 Z733 79),Z5291,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u96 Z1638 96),Z6514,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R Z2610 u116 116),(R Z7303 u46 46),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3690⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z4040 u60 60) u78 78) u124 124),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z987 4),(R (R Z5695 u60 60) u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z6819 u30 30),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u57 Z2918 57),(R Z7508 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z4682 u60 60) u124 124),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1161,Z6046,Z1161,Z1161⟩,⟨(R u121 Z2128 121),(R Z7005 u46 46),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3211,(R (R Z7756 u30 30) u111 111),Z3211,Z3211⟩⟩,⟨⟨(R Z518 u15 15),(R Z5094 u91 91),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u96 Z1431 96),(R Z6310 u30 30),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2382,Z7189,Z2382,Z2382⟩,Z3501⟩,⟨⟨Z771,(R (R (R Z5379 u60 60) u106 106) u124 124),Z771,Z771⟩,⟨(R u65 Z1689 65),(R (R Z6557 u30 30) u111 111),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R u52 Z2690 52) u60 60),(R Z7366 u46 46),(R (R u52 Z2690 52) u60 60),(R (R u52 Z2690 52) u60 60)⟩,Z3732⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4230,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1058 117),Z5795,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1961,Z6864,Z1961,Z1961⟩,⟨(R u121 Z2938 121),(R Z7588 u30 30),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4765 u60 60) u78 78) u124 124),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 Z1216 96),Z6122,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2212,(R Z7058 u30 30),Z2212,Z2212⟩,Z3331⟩,⟨⟨(R u4 Z566 4),(R (R Z5169 u60 60) u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1497,Z6374,Z1497,Z1497⟩,⟨Z2463,(R Z7223 u46 46),Z2463,Z2463⟩,Z3579⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5428 u60 60) u91 91) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1760 u106 106),(R Z6674 u46 46),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2741 117),Z7412,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z4359 u60 60) u91 91) u124 124),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1105,(R (R Z5836 u60 60) u124 124),Z1105,Z1105⟩,⟨(R u103 Z2009 103),Z6904,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u121 Z2981 121),(R Z7646 u30 30),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z379 68),(R (R (R Z4846 u60 60) u78 78) u124 124),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1282 u91 91),(R Z6194 u30 30),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2247,Z7084,Z2247,Z2247⟩,Z3384⟩,⟨⟨Z618,(R Z5217 u91 91),Z618,Z618⟩,⟨Z1566,Z6450,Z1566,Z1566⟩,⟨(R Z2502 u111 111),(R (R Z7254 u30 30) u111 111),(R Z2502 u111 111),(R Z2502 u111 111)⟩,Z3633⟩,⟨⟨Z895,(R (R (R Z5496 u60 60) u91 91) u124 124),Z895,Z895⟩,⟨(R u103 Z1803 103),Z6735,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u53 Z2759 53),Z7435,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3829⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31423 ok31423)
