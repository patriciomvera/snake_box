import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s29597 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391869) (lf 90117) (lf 90117)) (node (lf 125905692565667) (lf 139652339056726) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027399367) (lf 7969669061156398088212) (lf 14027399367) (lf 14027399367)) (node (lf 15906676941) (lf 7969849224932702535736) (lf 15906676941) (lf 15906676941))) (node (node (lf 1384601) (lf 15435874311) (lf 1384601) (lf 1384601)) (node (lf 95119232770189) (lf 82470016352278) (lf 95119232770189) (lf 95119232770189)) (node (lf 6510223377) (lf 972858889681436692) (lf 6510223377) (lf 6510223377)) (lf 7986798679)) (node (node (lf 11879587985) (lf 112161729380396) (lf 11879587985) (lf 11879587985)) (node (lf 101716973740181) (lf 124808529051708) (lf 101716973740181) (lf 101716973740181)) (node (lf 12765696389844703002650) (lf 990893083426488346) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3178773)) (node (node (lf 12550627467) (lf 117659824472116) (lf 12550627467) (lf 12550627467)) (node (lf 17114325167) (lf 738667308729532428) (lf 17114325167) (lf 17114325167)) (node (lf 128108474179749) (lf 127558114082848) (lf 128108474179749) (lf 128108474179749)) (lf 3162439))) (node (node (node (lf 1138823) (lf 1089564) (lf 1138823) (lf 1138823)) (node (lf 127005338427555) (lf 139653412798566) (lf 127005338427555) (lf 127005338427555)) (node (lf 1663171) (lf 7231844334202947633172) (lf 1663171) (lf 1663171)) (node (lf 17114718383) (lf 127557308121148) (lf 17114718383) (lf 17114718383))) (node (node (lf 13624270987) (lf 1144009971319816220) (lf 13624270987) (lf 13624270987)) (node (lf 34637770711055) (lf 1022408385615937568) (lf 34637770711055) (lf 34637770711055)) (node (lf 14698569923) (lf 720658410059857942) (lf 14698569923) (lf 14698569923)) (lf 1711436586065756268)) (node (node (lf 14161240211) (lf 125355869110316) (lf 14161240211) (lf 14161240211)) (node (lf 3825524759) (lf 127558584156230) (lf 3825524759) (lf 3825524759)) (node (lf 1135030266232520908) (lf 972862188216320026) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3211553)) (node (node (lf 10477894764999764770828) (lf 7896125300132025040954) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 5570617411) (lf 936825693676208140) (lf 5570617411) (lf 5570617411)) (node (lf 135805189808295) (lf 120957285400612) (lf 135805189808295) (lf 135805189808295)) (lf 3178841))) (node (node (node (lf 1351813) (lf 102263641767994) (lf 1351813) (lf 1351813)) (node (lf 15637749927) (lf 1022431474018287628) (lf 15637749927) (lf 15637749927)) (node (lf 114912724033677) (lf 7010510426915794632724) (lf 114912724033677) (lf 114912724033677)) (node (lf 111830139851395718072385586) (lf 1044953873959813188) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7527046280383705464964) (lf 139646433132572) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8781505959783715618958) (lf 1022421580024102948) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 47834326425623) (lf 882787994900594710) (lf 47834326425623) (lf 47834326425623)) (lf 17114833121)) (node (node (lf 118207768879251) (lf 9371783754641110941742) (lf 118207768879251) (lf 118207768879251)) (node (lf 94905178124558541550665754) (lf 5682263784414951669772) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1585320401054597152) (lf 7969786161343779700768) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3440943)) (node (node (lf 104464343318670) (lf 125356808634426) (lf 104464343318670) (lf 104464343318670)) (node (lf 112713432342723) (lf 7010429358823966933006) (lf 112713432342723) (lf 112713432342723)) (node (lf 909411) (lf 91265773830182) (lf 909411) (lf 909411)) (lf 3490145))) (node (node (node (lf 598033) (lf 14362402902) (lf 598033) (lf 598033)) (node (lf 11745452195) (lf 1022405086275698708) (lf 11745452195) (lf 11745452195)) (node (lf 16040730823) (lf 972858889278554132) (lf 16040730823) (lf 16040730823)) (lf 9224480056518695862450)) (node (node (lf 2214731791) (lf 1144052852273938460) (lf 2214731791) (lf 2214731791)) (node (lf 483379) (lf 1022425978875985968) (lf 483379) (lf 483379)) (node (lf 53332287348821) (lf 7674566195271317061658) (lf 53332287348821) (lf 53332287348821)) (lf 3227913)) (node (node (lf 10805780631) (lf 9298194936729743179822) (lf 10805780631) (lf 10805780631)) (node (lf 68723570860061) (lf 5903651734897633214476) (lf 68723570860061) (lf 68723570860061)) (node (lf 811043) (lf 127554086731808) (lf 811043) (lf 811043)) (lf 3440955)) (node (node (lf 11208532131) (lf 1144031961552699476) (lf 11208532131) (lf 11208532131)) (node (lf 14430052551) (lf 7305658328797149446158) (lf 14430052551) (lf 14430052551)) (node (lf 1859755) (lf 972874282441343024) (lf 1859755) (lf 1859755)) (lf 3408241)))) (node (node (node (node (lf 155655) (lf 3506557) (lf 155655) (lf 155655)) (node (lf 125906229469349) (lf 126458467762266) (lf 125906229469349) (lf 125906229469349)) (node (lf 14564270277) (lf 6789095454835348815892) (lf 14564270277) (lf 14564270277)) (node (lf 15906480301) (lf 936849883871707192) (lf 15906480301) (lf 15906480301))) (node (node (lf 1138699) (lf 16912539772) (lf 1138699) (lf 1138699)) (node (lf 130303739076749) (lf 1022431474689376278) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027432081) (lf 6789095455934860443670) (lf 14027432081) (lf 14027432081)) (lf 17114783959)) (node (node (lf 1204243) (lf 11543412780) (lf 1204243) (lf 1204243)) (node (lf 134702591025301) (lf 16846127164) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510733373595) (lf 972862187813437466) (lf 121510733373595) (lf 121510733373595)) (lf 3293461)) (node (node (lf 120409073868939) (lf 119858847760436) (lf 120409073868939) (lf 120409073868939)) (node (lf 17114325179) (lf 7010510422517748121612) (lf 17114325179) (lf 17114325179)) (node (lf 9003074083391570215076) (lf 792723698397610020) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3342663))) (node (node (node (lf 1335435) (lf 11543814188) (lf 1335435) (lf 1335435)) (node (lf 1035923583082487942) (lf 15571116155) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14698504331) (lf 720657310548230164) (lf 14698504331) (lf 14698504331)) (node (lf 202317522370608) (lf 14764720188) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 1155085) (lf 12080021532) (lf 1155085) (lf 1155085)) (node (lf 91277957943850287122169870) (lf 124805307662368) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12544308436063486623812) (lf 7674593214670058078230) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 14020088513050675347516)) (node (node (lf 46732801187861) (lf 138550008840236) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515577) (lf 124809066037336) (lf 1515577) (lf 1515577)) (node (lf 69825498701915) (lf 1044925284241145888) (lf 69825498701915) (lf 69825498701915)) (lf 3326241)) (node (node (lf 10805797007) (lf 1144016568389894202) (lf 10805797007) (lf 10805797007)) (node (lf 13624729795) (lf 127552744554508) (lf 13624729795) (lf 13624729795)) (node (lf 9076870067985174806694) (lf 792724797909237798) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3342681))) (node (node (node (lf 319495) (lf 1135009369739460666) (lf 319495) (lf 319495)) (node (lf 12416589993) (lf 127558583681036) (lf 12416589993) (lf 12416589993)) (node (lf 130306960629957) (lf 792714902304587796) (lf 130306960629957) (lf 130306960629957)) (node (lf 2007251) (lf 120960238469200) (lf 2007251) (lf 2007251))) (node (node (lf 1215980696489771014) (lf 1144031961552699420) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 3288719401) (lf 1022418281623388198) (lf 3288719401) (lf 3288719401)) (node (lf 135804250415303) (lf 120956345876502) (lf 135804250415303) (lf 135804250415303)) (lf 17047716064)) (node (node (lf 1253401) (lf 1144009971320127534) (lf 1253401) (lf 1253401)) (node (lf 105015911276699) (lf 6493920523659648335884) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101305041) (lf 7674674284960909033504) (lf 15101305041) (lf 15101305041)) (lf 3260721)) (node (node (lf 53328528777241) (lf 139650460008506) (lf 53328528777241) (lf 53328528777241)) (node (lf 8412634141899923931268) (lf 7674521152677973508110) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 811051) (lf 855775194974240806) (lf 811051) (lf 811051)) (lf 3424613))) (node (node (node (lf 79791760605869320014184452) (lf 14630469639) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550758539) (lf 1022418280415428628) (lf 12550758539) (lf 12550758539)) (node (lf 16040648847) (lf 7674701299961603538964) (lf 16040648847) (lf 16040648847)) (lf 8389566517)) (node (node (lf 3288473613) (lf 6862999537914772619308) (lf 3288473613) (lf 3288473613)) (node (lf 12550824099) (lf 127558583975984) (lf 12550824099) (lf 12550824099)) (node (lf 12691792317210304249880) (lf 1044923084815204378) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3178765)) (node (node (lf 12416393365) (lf 9372080992216517935150) (lf 12416393365) (lf 12416393365)) (node (lf 68723570745373) (lf 7674539165976971395084) (lf 68723570745373) (lf 68723570745373)) (node (lf 1859747) (lf 7674728328156437577760) (lf 1859747) (lf 1859747)) (lf 3195197)) (node (node (lf 12013854883) (lf 1144037459110920276) (lf 12013854883) (lf 12013854883)) (node (lf 15503777987) (lf 990888684574605326) (lf 15503777987) (lf 15503777987)) (node (lf 1941613) (lf 990896383437815856) (lf 1941613) (lf 1941613)) (lf 3539313)))) (node (node (node (node (lf 286731) (lf 3408255) (lf 286731) (lf 286731)) (node (lf 8412526037914533249156) (lf 125359358771296) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638143177) (lf 990876590349172756) (lf 15638143177) (lf 15638143177)) (node (lf 909359) (lf 972881979022753852) (lf 909359) (lf 909359))) (node (node (lf 2885902347) (lf 783720896249823260) (lf 2885902347) (lf 2885902347)) (node (lf 1062946280693907596) (lf 127558583762966) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1008921229187940496) (lf 6051252714582900473878) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 1040507)) (node (node (lf 10134659219) (lf 117659287601196) (lf 10134659219) (lf 10134659219)) (node (lf 1098979476296319124) (lf 1022431477373730878) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9224362949183415074970) (lf 7674701303260138422298) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3227927)) (node (node (lf 33537319477275) (lf 9371954894725486215220) (lf 33537319477275) (lf 33537319477275)) (node (lf 1564833) (lf 7674638245168773726220) (lf 1564833) (lf 1564833)) (node (lf 108203214782563297027211302) (lf 7010591500505180471332) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3244369))) (node (node (node (lf 1597603) (lf 11678031918) (lf 1597603) (lf 1597603)) (node (lf 3288670247) (lf 1022401787203895308) (lf 3288670247) (lf 3288670247)) (node (lf 12249124496039062568972) (lf 7010501419716539875348) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 958547) (lf 990906279982137406) (lf 958547) (lf 958547))) (node (node (lf 80999653353768227677749252) (lf 1135009369000722460) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 131403519221927) (lf 124809335013408) (lf 131403519221927) (lf 131403519221927)) (node (lf 12544308436063486509076) (lf 7674638250666331865110) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 2089087)) (node (node (lf 810731505810817156) (lf 7527082325669036064814) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12416622761) (lf 15571116252) (lf 12416622761) (lf 12416622761)) (node (lf 1843297) (lf 7969741125347505913888) (lf 1843297) (lf 1843297)) (lf 3162407)) (node (node (lf 12819112079) (lf 117660227125306) (lf 12819112079) (lf 12819112079)) (node (lf 46734412161093) (lf 1044939576550342668) (lf 46734412161093) (lf 46734412161093)) (node (lf 1049465172316979368) (lf 828753594928267302) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3473755))) (node (node (node (lf 1368199) (lf 1135019265209892940) (lf 1368199) (lf 1368199)) (node (lf 1400875) (lf 1022413881966198798) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132676) (lf 7010591491709087449108) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2023635)) (node (node (lf 96216999387275) (lf 15033171996) (lf 96216999387275) (lf 96216999387275)) (node (lf 11879702697) (lf 1022425978204897318) (lf 11879702697) (lf 11879702697)) (node (lf 135804116066455) (lf 990896381692985366) (lf 135804116066455) (lf 135804116066455)) (lf 3326211)) (node (node (lf 5972893719) (lf 9371909855430677545006) (lf 5972893719) (lf 5972893719)) (node (lf 1126004372998013082) (lf 7674512144379207122956) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 123709622460577) (lf 1044936279357587488) (lf 123709622460577) (lf 123709622460577)) (lf 3424567)) (node (node (lf 1297089471455658008) (lf 117661435084876) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 1630279) (lf 6125039686479826386958) (lf 1630279) (lf 1630279)) (node (lf 1941731) (lf 127554489663526) (lf 1941731) (lf 1941731)) (lf 3424615))) (node (node (node (lf 1646727) (lf 15033491552) (lf 1646727) (lf 1646727)) (node (lf 26941055082509) (lf 1022431474555158548) (lf 26941055082509) (lf 26941055082509)) (node (lf 130855844003982) (lf 1044939577087213588) (lf 130855844003982) (lf 130855844003982)) (lf 16980549861)) (node (node (lf 5436219409) (lf 8264952087519248678956) (lf 5436219409) (lf 5436219409)) (node (lf 33538930286629) (lf 1022431476971077688) (lf 33538930286629) (lf 33538930286629)) (node (lf 1008925627905540248) (lf 6789149501329412243482) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3293453)) (node (node (lf 14564139161) (lf 102266661453876) (lf 14564139161) (lf 14564139161)) (node (lf 4228341807) (lf 6789122472035066576908) (lf 4228341807) (lf 4228341807)) (node (lf 13134604257418382426180) (lf 7969930276531855818784) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3350935)) (node (node (lf 55528894308389) (lf 17046683732) (lf 55528894308389) (lf 55528894308389)) (node (lf 1646665) (lf 127552878772238) (lf 1646665) (lf 1646665)) (node (lf 892973) (lf 127558114213936) (lf 892973) (lf 892973)) (lf 3473779)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539327) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6912548903) (lf 9371981942711529554020) (lf 6912548903) (lf 6912548903)) (node (lf 1679563) (lf 6493974571253223391252) (lf 1679563) (lf 1679563)) (node (lf 17114718439) (lf 107758448312380) (lf 17114718439) (lf 17114718439))) (node (node (lf 11476770955) (lf 11543085084) (lf 11476770955) (lf 11476770955)) (node (lf 34637904994343) (lf 124804905009178) (lf 34637904994343) (lf 34637904994343)) (node (lf 6107619411) (lf 7231844335302459260950) (lf 6107619411) (lf 6107619411)) (lf 2089211)) (node (node (lf 10403111059) (lf 119858310889516) (lf 10403111059) (lf 10403111059)) (node (lf 3825623079) (lf 1022431477910601798) (lf 3825623079) (lf 3825623079)) (node (lf 139103053766861) (lf 7969930273233320935450) (lf 139103053766861) (lf 139103053766861)) (lf 3162395)) (node (node (lf 18143888187405) (lf 9371981916323250487348) (lf 18143888187405) (lf 18143888187405)) (node (lf 1450145) (lf 7969822179145682452492) (lf 1450145) (lf 1450145)) (node (lf 135805324288199) (lf 855774093315112996) (lf 135805324288199) (lf 135805324288199)) (lf 3424597))) (node (node (node (lf 303109) (lf 1144009971924451374) (lf 303109) (lf 303109)) (node (lf 3825606697) (lf 1022418279878557708) (lf 3825606697) (lf 3825606697)) (node (lf 112713566560397) (lf 990882087907393556) (lf 112713566560397) (lf 112713566560397)) (node (lf 974899) (lf 7674737355146901635140) (lf 974899) (lf 974899))) (node (node (lf 112711552835723) (lf 1144026463994478620) (lf 112711552835723) (lf 112711552835723)) (node (lf 7010555477762724118670) (lf 1022408385884373028) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 65427317923927) (lf 7674674279463350894614) (lf 65427317923927) (lf 65427317923927)) (lf 14093884496544902529086)) (node (node (lf 98966248267908) (lf 9371756733043346669614) (lf 98966248267908) (lf 98966248267908)) (node (lf 34638710399003) (lf 6124958620587021942796) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332287299617) (lf 792721499374354464) (lf 53332287299617) (lf 53332287299617)) (lf 3375405)) (node (node (lf 12819030159) (lf 9298140900131284402234) (lf 12819030159) (lf 12819030159)) (node (lf 97926090784102505085681668) (lf 6051198666989325418510) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 909421) (lf 855775192826740774) (lf 909421) (lf 909421)) (lf 3244383))) (node (node (node (lf 204807) (lf 1106004) (lf 204807) (lf 204807)) (node (lf 11745468587) (lf 1022431474152505358) (lf 11745468587) (lf 11745468587)) (node (lf 8707854107422429315212) (lf 1044936278552281108) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2056371)) (node (node (lf 11745222795) (lf 15435874332) (lf 11745222795) (lf 11745222795)) (node (lf 797232803100295312) (lf 124806381404208) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 9076770979996205891734) (lf 6493974574551758274586) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3547567)) (node (node (lf 3825475609) (lf 9371954891426951331886) (lf 3825475609) (lf 3825475609)) (node (lf 33539064504349) (lf 675616913946230796) (lf 33539064504349) (lf 33539064504349)) (node (lf 1859683) (lf 936836688792485920) (lf 1859683) (lf 1859683)) (lf 3227961)) (node (node (lf 1319057) (lf 9371972922318135263308) (lf 1319057) (lf 1319057)) (node (lf 12027736550504451858438) (lf 7674566188674247294990) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 2056431) (lf 855780690384879664) (lf 2056431) (lf 2056431)) (lf 3457387))) (node (node (node (lf 1646725) (lf 1144039658604183652) (lf 1646725) (lf 1646725)) (node (lf 90673421238059478307651596) (lf 1022405086409916438) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5436448841) (lf 882786897133862932) (lf 5436448841) (lf 5436448841)) (lf 2023543)) (node (node (lf 14026940559) (lf 7896044227642150830124) (lf 14026940559) (lf 14026940559)) (node (lf 33538661720085) (lf 124807320944700) (lf 33538661720085) (lf 33538661720085)) (node (lf 123159866572952) (lf 7010555466210603302938) (lf 123159866572952) (lf 123159866572952)) (lf 3244303)) (node (node (lf 10404369013426366930962) (lf 9371864822732938641460) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 12819325103) (lf 7969714092754625363980) (lf 12819325103) (lf 12819325103)) (node (lf 130307766132933) (lf 990910676015448096) (lf 130307766132933) (lf 130307766132933)) (lf 3227973)) (node (node (lf 88255274414891845003001860) (lf 125358687682646) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5436416069) (lf 6789077440436839301140) (lf 5436416069) (lf 5436416069)) (node (lf 8389501005) (lf 120958627577912) (lf 8389501005) (lf 8389501005)) (lf 3449251))))) (node (node (node (node (node (lf 155653) (lf 3416479) (lf 155653) (lf 155653)) (node (lf 125906229436579) (lf 123159932829786) (lf 125906229436579) (lf 125906229436579)) (node (lf 14564270279) (lf 990874391325884436) (lf 14564270279) (lf 14564270279)) (node (lf 15906676909) (lf 990896383974686776) (lf 15906676909) (lf 15906676909))) (node (node (lf 1646745) (lf 1144040758115811430) (lf 1646745) (lf 1646745)) (node (lf 97318390243469) (lf 124804636573718) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396644407632368042000) (lf 120956211937300) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 974951)) (node (node (lf 14027071633) (lf 9298077842039919706156) (lf 14027071633) (lf 14027071633)) (node (lf 99517816152213) (lf 118753900298300) (lf 99517816152213) (lf 99517816152213)) (node (lf 12765696389844702937114) (lf 828747000140202010) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3195157)) (node (node (lf 14698111115) (lf 9298122882434240004148) (lf 14698111115) (lf 14698111115)) (node (lf 2089151) (lf 7674584201973245181964) (lf 2089151) (lf 2089151)) (node (lf 9003074085041039229124) (lf 127554087010336) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3211591))) (node (node (node (lf 1204359) (lf 1105948) (lf 1204359) (lf 1204359)) (node (lf 783718705347707014) (lf 9372081023002843512934) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1794251) (lf 7674566191972782178324) (lf 1794251) (lf 1794251)) (node (lf 1958063) (lf 120960775290940) (lf 1958063) (lf 1958063))) (node (node (lf 11476885643) (lf 837768490630152220) (lf 11476885643) (lf 11476885643)) (node (lf 61026049777679) (lf 1022413883174158368) (lf 61026049777679) (lf 61026049777679)) (node (lf 14698569875) (lf 7674584207470803320854) (lf 14698569875) (lf 14698569875)) (lf 14020088513050675347516)) (node (node (lf 7748434236364146507923) (lf 126455380754476) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228177943) (lf 1022435876628267088) (lf 4228177943) (lf 4228177943)) (node (lf 138553297944780) (lf 120956614590490) (lf 138553297944780) (lf 138553297944780)) (lf 3244321)) (node (node (lf 10478020867438799962124) (lf 112162668904506) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 13356277955) (lf 972854491232043020) (lf 13356277955) (lf 13356277955)) (node (lf 9076870068535266394310) (lf 90166262202404) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3211609))) (node (node (node (lf 1613957) (lf 963872583899070522) (lf 1613957) (lf 1613957)) (node (lf 11879653541) (lf 1022435872064864268) (lf 11879653541) (lf 11879653541)) (node (lf 130306960662733) (lf 7674593213570546450452) (lf 130306960662733) (lf 130306960662733)) (node (lf 2023669) (lf 120959433162820) (lf 2023669) (lf 2023669))) (node (node (lf 918828891447050372) (lf 981902372551442460) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8781505959233624260750) (lf 1022431475628900388) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 52232641372183) (lf 891795194289553430) (lf 52232641372183) (lf 52232641372183)) (lf 2089213)) (node (node (lf 14429659287) (lf 112161863598126) (lf 14429659287) (lf 14429659287)) (node (lf 94905178124558541550600218) (lf 5903624713299868942348) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709890961617) (lf 792721501656055840) (lf 123709890961617) (lf 123709890961617)) (lf 3457327)) (node (node (lf 104464343285902) (lf 9371972912422530613306) (lf 104464343285902) (lf 104464343285902)) (node (lf 125907840311491) (lf 7231790287708884205582) (lf 125907840311491) (lf 125907840311491)) (node (lf 909387) (lf 7674701309857208188966) (lf 909387) (lf 909387)) (lf 3514795))) (node (node (node (lf 335897) (lf 1135024762902249558) (lf 335897) (lf 335897)) (node (lf 12550791339) (lf 1022407285298987028) (lf 12550791339) (lf 12550791339)) (node (lf 14027382927) (lf 120956211658772) (lf 14027382927) (lf 14027382927)) (lf 2007157)) (node (node (lf 3288473615) (lf 6862972516317008347180) (lf 3288473615) (lf 3288473615)) (node (lf 12550840499) (lf 1022431476434206768) (lf 12550840499) (lf 12550840499)) (node (lf 103971162662587912732344344) (lf 7969714100451206758426) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3260681)) (node (node (lf 12416393367) (lf 9371981913024715604014) (lf 12416393367) (lf 12416393367)) (node (lf 33538661785629) (lf 6493947545257412608012) (lf 33538661785629) (lf 33538661785629)) (node (lf 1876195) (lf 7674701306558673305632) (lf 1876195) (lf 1876195)) (lf 3473723)) (node (node (lf 11476967587) (lf 14630469716) (lf 11476967587) (lf 11476967587)) (node (lf 15503794375) (lf 990883187016384526) (lf 15503794375) (lf 15503794375)) (node (lf 2056363) (lf 120958090706992) (lf 2056363) (lf 2056363)) (lf 3441009)))) (node (node (node (node (lf 286727) (lf 3539325) (lf 286727) (lf 286727)) (node (lf 125906229502117) (lf 9371981937213971415130) (lf 125906229502117) (lf 125906229502117)) (node (lf 15638012101) (lf 693635710502256660) (lf 15638012101) (lf 15638012101)) (node (lf 1957999) (lf 972878680890736696) (lf 1957999) (lf 1957999))) (node (node (lf 1006739467) (lf 17046741118) (lf 1006739467) (lf 1006739467)) (node (lf 792728653582860428) (lf 1022435872735952918) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15101206729) (lf 693636810013884438) (lf 15101206729) (lf 15101206729)) (lf 16577781975)) (node (node (lf 1543675923) (lf 1144008871808499756) (lf 1543675923) (lf 1543675923)) (node (lf 134702322458773) (lf 6644547644) (lf 134702322458773) (lf 134702322458773)) (node (lf 1126020867820241098) (lf 120956614311962) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3326229)) (node (node (lf 981886983751221386) (lf 9298140896832749518900) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12819308721) (lf 7969741114352389636108) (lf 12819308721) (lf 12819308721)) (node (lf 1892455) (lf 7969786163542802956324) (lf 1892455) (lf 1892455)) (lf 3440973))) (node (node (node (lf 1597579) (lf 1135001673023848492) (lf 1597579) (lf 1597579)) (node (lf 1035923583015338118) (lf 1022395190134030348) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1679437) (lf 1044923084412551188) (lf 1679437) (lf 1679437)) (node (lf 1657385143260282928) (lf 15571058748) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 24740957921293) (lf 1135006070465789980) (lf 24740957921293) (lf 24740957921293)) (node (lf 91277957943849737030778894) (lf 1022421579755667488) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12544182333624451366932) (lf 990883187553255446) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 16980549853)) (node (node (lf 83417800140907063963435012) (lf 139649520484396) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3825639465) (lf 127558584303704) (lf 3825639465) (lf 3825639465)) (node (lf 69825498701911) (lf 6494001599448057430048) (lf 69825498701911) (lf 69825498701911)) (lf 3195173)) (node (node (lf 12819112091) (lf 8043744288718243676218) (lf 12819112091) (lf 12819112091)) (node (lf 14161600707) (lf 7674701295563557027852) (lf 14161600707) (lf 14161600707)) (node (lf 128108608659657) (lf 7674638259462424887334) (lf 128108608659657) (lf 128108608659657)) (lf 3359067))) (node (node (node (lf 581639) (lf 1144016568994218042) (lf 581639) (lf 581639)) (node (lf 15637815465) (lf 1022399588314824718) (lf 15637815465) (lf 15637815465)) (node (lf 121509793800333) (lf 7010555462912068419604) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007219) (lf 127558114476112) (lf 2007219) (lf 2007219))) (node (node (lf 9961448974183116652550) (lf 1008926169741606940) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3288719377) (lf 91266109374502) (lf 3288719377) (lf 3288719377)) (node (lf 119311441649815) (lf 82469680807958) (lf 119311441649815) (lf 119311441649815)) (lf 3162371)) (node (node (lf 1677910037) (lf 8043744282121173909550) (lf 1677910037) (lf 1677910037)) (node (lf 105015911211163) (lf 666609714691473420) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709890896033) (lf 7969822190140798730272) (lf 123709890896033) (lf 123709890896033)) (lf 3309873)) (node (node (lf 53328528777233) (lf 9372080998813587701818) (lf 53328528777233) (lf 53328528777233)) (node (lf 1026930679425286276) (lf 6125012664882062114830) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 614443) (lf 7969930279830390702118) (lf 614443) (lf 614443)) (lf 3457381))) (node (node (node (lf 1187975) (lf 15033171973) (lf 1187975) (lf 1187975)) (node (lf 6862972516324592599178) (lf 81370504724500) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130855844004038) (lf 7969849205141493235732) (lf 130855844004038) (lf 130855844004038)) (lf 7852564565)) (node (node (lf 5435957261) (lf 7527082324569524437036) (lf 5435957261) (lf 5435957261)) (node (lf 12550824083) (lf 101161714024504) (lf 12550824083) (lf 12550824083)) (node (lf 123709622509769) (lf 738675005310926874) (lf 123709622509769) (lf 123709622509769)) (lf 3195149)) (node (node (lf 14563877013) (lf 837768492375031860) (lf 14563877013) (lf 14563877013)) (node (lf 11658900734477227950124) (lf 7969687071156861091852) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1876069) (lf 7969876233336327274528) (lf 1876069) (lf 1876069)) (lf 3244349)) (node (node (lf 12013887651) (lf 15301640276) (lf 12013887651) (lf 12013887651)) (node (lf 127008023044291) (lf 855761998687207438) (lf 127008023044291) (lf 127008023044291)) (node (lf 893029) (lf 855780692532379696) (lf 893029) (lf 893029)) (lf 3359091)))) (node (node (node (node (lf 548875) (lf 3441023) (lf 548875) (lf 548875)) (node (lf 8412526040113556504708) (lf 126458870415456) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8560262142083443769540) (lf 693635712783958036) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8523735143) (lf 120959030247484) (lf 8523735143) (lf 8523735143))) (node (node (lf 5033385995) (lf 810742494416699420) (lf 5033385995) (lf 5033385995)) (node (lf 1062944631225090188) (lf 1022405086678351898) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728595) (lf 6125039690877872898070) (lf 1728595) (lf 1728595)) (lf 1007707)) (node (node (lf 10403094675) (lf 9298122878036193493036) (lf 10403094675) (lf 10403094675)) (node (lf 9002839869819446395028) (lf 138003474792510) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1126020317460381850) (lf 7969849208440028119066) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3277079)) (node (node (lf 15944730714125) (lf 125356405981236) (lf 15944730714125) (lf 15944730714125)) (node (lf 12416589985) (lf 7969786150348663422988) (lf 12416589985) (lf 12416589985)) (node (lf 135805726957799) (lf 7674674287159932289060) (lf 135805726957799) (lf 135805726957799)) (lf 3260753))) (node (node (node (lf 7158066364012550996100) (lf 11678048302) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825541159) (lf 1022405085738827788) (lf 3825541159) (lf 3825541159)) (node (lf 121510062301387) (lf 7231862348601457147924) (lf 121510062301387) (lf 121510062301387)) (node (lf 958515) (lf 990910678028714046) (lf 958515) (lf 958515))) (node (node (lf 81000833945388945089052676) (lf 1144016568389681180) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 96218744414351) (lf 138003474546720) (lf 96218744414351) (lf 96218744414351)) (node (lf 1761367) (lf 828744798835245078) (lf 1761367) (lf 1761367)) (lf 69826975096895)) (node (node (lf 83572884127876) (lf 7896017207143898185774) (lf 83572884127876) (lf 83572884127876)) (node (lf 12416622745) (lf 15571116126) (lf 12416622745) (lf 12416622745)) (node (lf 53332690018385) (lf 990883188224344096) (lf 53332690018385) (lf 53332690018385)) (lf 3227943)) (node (node (lf 10403111055) (lf 9371909862027747311674) (lf 10403111055) (lf 10403111055)) (node (lf 55530505183301) (lf 990910674673270796) (lf 55530505183301) (lf 55530505183301)) (node (lf 1049465172316979368) (lf 7674674288259443916838) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3490139))) (node (node (node (lf 1630343) (lf 117656804573268) (lf 1630343) (lf 1630343)) (node (lf 3154485291) (lf 78071969841166) (lf 3154485291) (lf 3154485291)) (node (lf 8117504253868195217548) (lf 7674674278363839266836) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2023603)) (node (node (lf 11745239183) (lf 1144037459110920220) (lf 11745239183) (lf 11745239183)) (node (lf 11879702673) (lf 1022431475763118118) (lf 11879702673) (lf 11879702673)) (node (lf 1108004270019068102) (lf 855766398881218582) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3416479)) (node (node (lf 2214797333) (lf 119858445107246) (lf 2214797333) (lf 2214797333)) (node (lf 1126002723126591642) (lf 990873291277369356) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101272225) (lf 855771894291857440) (lf 15101272225) (lf 15101272225)) (lf 3473719)) (node (node (lf 1297089471455625232) (lf 119860458373196) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12027664485213765386246) (lf 6493974567954688507918) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1941707) (lf 828759092486406192) (lf 1941707) (lf 1941707)) (lf 3457383))) (node (node (node (lf 1187973) (lf 1035953267547095140) (lf 1187973) (lf 1187973)) (node (lf 33538393350157) (lf 1022435872601735188) (lf 33538393350157) (lf 33538393350157)) (node (lf 130855843971214) (lf 7305793440084505690132) (lf 130855843971214) (lf 130855843971214)) (lf 16980549813)) (node (node (lf 9731956877) (lf 98967589650476) (lf 9731956877) (lf 9731956877)) (node (lf 33538930286613) (lf 1022435875017654328) (lf 33538930286613) (lf 33538930286613)) (node (lf 123159866687640) (lf 7010510430214329516058) (lf 123159866687640) (lf 123159866687640)) (lf 3326221)) (node (node (lf 7969822190145161576596) (lf 9297996781644673400884) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8523341883) (lf 720652910220017676) (lf 8523341883) (lf 8523341883)) (node (lf 13134604257418382426148) (lf 990906277968871456) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3547567)) (node (node (lf 55528894341157) (lf 119861129461846) (lf 55528894341157) (lf 55528894341157)) (node (lf 4899528773) (lf 990896381156114446) (lf 4899528773) (lf 4899528773)) (node (lf 8389501029) (lf 855785088431390776) (lf 8389501029) (lf 8389501029)) (lf 3506547)))) (node (node (node (node (lf 1138821) (lf 94566925828124) (lf 1138821) (lf 1138821)) (node (lf 6912598055) (lf 138553766936676) (lf 6912598055) (lf 6912598055)) (node (lf 13758980291) (lf 6789122476433113088020) (lf 13758980291) (lf 13758980291)) (node (lf 1958119) (lf 972891874627551292) (lf 1958119) (lf 1958119))) (node (node (lf 13624254603) (lf 1135001672419213340) (lf 13624254603) (lf 13624254603)) (node (lf 26941189316623) (lf 1022431474957811738) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698602707) (lf 7674566193072293806102) (lf 14698602707) (lf 14698602707)) (lf 2056411)) (node (node (lf 12013723795) (lf 9371927868729675431980) (lf 12013723795) (lf 12013723795)) (node (lf 4228325415) (lf 1022435875957178438) (lf 4228325415) (lf 4228325415)) (node (lf 139103322218701) (lf 990906277566218266) (lf 139103322218701) (lf 139103322218701)) (lf 3391773)) (node (node (lf 33537319477269) (lf 138550545711156) (lf 33537319477269) (lf 33537319477269)) (node (lf 104465954111648) (lf 990893082486964236) (lf 104465954111648) (lf 104465954111648)) (node (lf 135805324288167) (lf 882795691481989156) (lf 135805324288167) (lf 135805324288167)) (lf 3473749))) (node (node (node (lf 565253) (lf 12080685108) (lf 565253) (lf 565253)) (node (lf 11342766245) (lf 76972458213388) (lf 11342766245) (lf 11342766245)) (node (lf 121509793849485) (lf 1044925283435839508) (lf 121509793849485) (lf 121509793849485)) (node (lf 811091) (lf 7969885260326791331908) (lf 811091) (lf 811091))) (node (node (lf 112711552868493) (lf 117653516222492) (lf 112711552868493) (lf 112711552868493)) (node (lf 8781505959783715651750) (lf 1022418281489170468) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232775720983) (lf 7969822184643240591382) (lf 52232775720983) (lf 52232775720983)) (lf 14093884496544902398014)) (node (node (lf 1237015) (lf 7896044228741662457902) (lf 1237015) (lf 1237015)) (node (lf 33539064422427) (lf 639588116927201292) (lf 33539064422427) (lf 33539064422427)) (node (lf 1585320401457315920) (lf 7231916398394055458848) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3440941)) (node (node (lf 855771900466610318) (lf 9371927876426256826426) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 97926681079912863791333380) (lf 6124985643284297842702) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 893027) (lf 936839987327369254) (lf 893027) (lf 893027)) (lf 3277151))) (node (node (node (lf 335877) (lf 138547525812308) (lf 335877) (lf 335877)) (node (lf 11611234467) (lf 124809334865934) (lf 11611234467) (lf 11611234467)) (node (lf 8707854109071898083468) (lf 855765297222090772) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1859795)) (node (node (lf 1433743) (lf 1144040757645852700) (lf 1433743) (lf 1433743)) (node (lf 1466419) (lf 96765278126128) (lf 1466419) (lf 1466419)) (node (lf 1108004270018969750) (lf 6789122479731647971354) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3383707)) (node (node (lf 5972959257) (lf 125356003328046) (lf 5972959257) (lf 5972959257)) (node (lf 68723570860085) (lf 7674521151578461880332) (lf 68723570860085) (lf 68723570860085)) (node (lf 827491) (lf 972865486348320800) (lf 827491) (lf 827491)) (lf 3277113)) (node (node (lf 1843361) (lf 138552156323916) (lf 1843361) (lf 1843361)) (node (lf 12027736550504384708614) (lf 1044923084009897998) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1958091) (lf 882802288551755824) (lf 1958091) (lf 1958091)) (lf 3539307))) (node (node (node (lf 1253521) (lf 1144039658738401380) (lf 1253521) (lf 1253521)) (node (lf 90673421238057828838834188) (lf 1022408384944848918) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6510223437) (lf 1044942875622146068) (lf 6510223437) (lf 6510223437)) (lf 8523800679)) (node (node (lf 10805715085) (lf 102266124582956) (lf 10805715085) (lf 10805715085)) (node (lf 93091568025198314593337380) (lf 107758783856700) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1794139) (lf 828746997858500634) (lf 1794139) (lf 1794139)) (lf 3260687)) (node (node (lf 10404369013426366930954) (lf 12080283700) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1564859) (lf 990879888347234316) (lf 1564859) (lf 1564859)) (node (lf 130307766132901) (lf 972865486751203360) (lf 130307766132901) (lf 130307766132901)) (lf 3260741)) (node (node (lf 88255274414894044026257412) (lf 126458199326806) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5973286981) (lf 675621311992741908) (lf 5973286981) (lf 5973286981)) (node (lf 8389500973) (lf 101161378480184) (lf 8389500973) (lf 8389500973)) (lf 3187075))))) (node (node (node (node (node (lf 548869) (lf 3441021) (lf 548869) (lf 548869)) (node (lf 99517413531813) (lf 9371954915616207143002) (lf 99517413531813) (lf 99517413531813)) (node (lf 15638012103) (lf 5903651739295679725588) (lf 15638012103) (lf 15638012103)) (node (lf 16980484301) (lf 855785090578890808) (lf 16980484301) (lf 16980484301))) (node (node (lf 1646761) (lf 1144040758250029158) (lf 1646761) (lf 1646761)) (node (lf 130304007577765) (lf 137998776107030) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027432137) (lf 127558113984532) (lf 14027432137) (lf 14027432137)) (lf 974935)) (node (node (lf 14027202705) (lf 9371864818334892130348) (lf 14027202705) (lf 14027202705)) (node (lf 101716973625493) (lf 124809065988156) (lf 101716973625493) (lf 101716973625493)) (node (lf 12765696388194831515674) (lf 855768595756974106) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3227925)) (node (node (lf 14698373275) (lf 9371909858729212428340) (lf 14698373275) (lf 14698373275)) (node (lf 12819325103) (lf 7969732107153134878732) (lf 12819325103) (lf 12819325103)) (node (lf 9003074085041039229092) (lf 1044926384021225508) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3227975))) (node (node (node (lf 1597575) (lf 139647037456412) (lf 1597575) (lf 1597575)) (node (lf 8486285992611741450374) (lf 139654889193596) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1663115) (lf 7969714097152671875092) (lf 1663115) (lf 1663115)) (node (lf 7449747505) (lf 118753564753980) (lf 7449747505) (lf 7449747505))) (node (node (lf 13624369291) (lf 1026919677798285340) (lf 13624369291) (lf 13624369291)) (node (lf 91277957943850287122169894) (lf 1022418281220735008) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 981902380672499858) (lf 747680005542428694) (lf 981902380672499858) (lf 981902380672499858)) (lf 1711436586065756220)) (node (node (lf 1220629) (lf 9298194935630231552044) (lf 1220629) (lf 1220629)) (node (lf 11437512784544570687526) (lf 124808529166416) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 138553499295948) (lf 738678303845810208) (lf 138553499295948) (lf 138553499295948)) (lf 3277089)) (node (node (lf 10478020865789331144716) (lf 963872580610719802) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 13624713411) (lf 120955674787852) (lf 13624713411) (lf 13624713411)) (node (lf 9076870068535266394278) (lf 120957285679140) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3227993))) (node (node (node (lf 122887) (lf 1008908580172857402) (lf 122887) (lf 122887)) (node (lf 12416524453) (lf 124809334849548) (lf 12416524453) (lf 12416524453)) (node (lf 121510062301325) (lf 990883187419037716) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056437) (lf 990910679236673616) (lf 2056437) (lf 2056437))) (node (node (lf 918828891648401540) (lf 1008923970718318620) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1450033) (lf 127558583877668) (lf 1450033) (lf 1450033)) (node (lf 119311441748167) (lf 936831191234347030) (lf 119311441748167) (lf 119311441748167)) (lf 2089185)) (node (node (lf 14429642899) (lf 9371864819434403758126) (lf 14429642899) (lf 14429642899)) (node (lf 94905178115550791936065562) (lf 6051198665889813790732) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15101305049) (lf 1044931881311010848) (lf 15101305049) (lf 15101305049)) (lf 3522863)) (node (node (lf 104463940632718) (lf 126456320278586) (lf 104463940632718) (lf 104463940632718)) (node (lf 125907840344261) (lf 6124994650483552600078) (lf 125907840344261) (lf 125907840344261)) (node (lf 909355) (lf 7969849215037097885734) (lf 909355) (lf 909355)) (lf 3375461))) (node (node (node (lf 598041) (lf 14630469637) (lf 598041) (lf 598041)) (node (lf 11745452171) (lf 1022408384810631188) (lf 11745452171) (lf 11745452171)) (node (lf 16040730767) (lf 81370169180180) (lf 16040730767) (lf 16040730767)) (lf 8389566565)) (node (node (lf 5435957263) (lf 95669054717996) (lf 5435957263) (lf 5435957263)) (node (lf 12148170915) (lf 1022435874480783408) (lf 12148170915) (lf 12148170915)) (node (lf 12691760790363645214744) (lf 990879889286758426) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3293449)) (node (node (lf 14563877015) (lf 138550143057966) (lf 14563877015) (lf 14563877015)) (node (lf 68723570810925) (lf 6789095450437302304780) (lf 68723570810925) (lf 68723570810925)) (node (lf 1892579) (lf 990896382364074016) (lf 1892579) (lf 1892579)) (lf 3506491)) (node (node (lf 12013838499) (lf 1135026961187029076) (lf 12013838499) (lf 12013838499)) (node (lf 127008023060679) (lf 792711603769704462) (lf 127008023060679) (lf 127008023060679)) (node (lf 1663147) (lf 96763331969072) (lf 1663147) (lf 1663147)) (lf 3457393)))) (node (node (node (node (lf 548871) (lf 3359103) (lf 548871) (lf 548871)) (node (lf 6641602578041397330052) (lf 138553095848026) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14564335817) (lf 7010456383720266088468) (lf 14564335817) (lf 14564335817)) (node (lf 909415) (lf 882809985133166652) (lf 909415) (lf 909415))) (node (node (lf 1812045835) (lf 17046757502) (lf 1812045835) (lf 1812045835)) (node (lf 1062946280693907620) (lf 124809334931478) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15101206673) (lf 7674539171474529533974) (lf 15101206673) (lf 15101206673)) (lf 139654554501334)) (node (node (lf 1812111379) (lf 8043744281021662281772) (lf 1812111379) (lf 1812111379)) (node (lf 828761849185206420) (lf 15570067516) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1126020867820241050) (lf 84668704063514) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3162391)) (node (node (lf 18143888236565) (lf 9371927873127721943092) (lf 18143888236565) (lf 18143888236565)) (node (lf 1564857) (lf 792710504258076684) (lf 1564857) (lf 1564857)) (node (lf 13208400242012121219142) (lf 792723700679311396) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3457357))) (node (node (node (lf 1335443) (lf 1144008872412823596) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 1022398488668962828) (lf 1384489) (lf 1384489)) (node (lf 44535388872717) (lf 6493992585651732906004) (lf 44535388872717) (lf 44535388872717)) (node (lf 974965) (lf 15570026556) (lf 974965) (lf 974965))) (node (node (lf 42333143965709) (lf 1144013269854748700) (lf 42333143965709) (lf 42333143965709)) (node (lf 105015240155303) (lf 1022431475360464928) (lf 105015240155303) (lf 105015240155303)) (node (lf 12544308436063486623764) (lf 1044926383081701398) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 16980484317)) (node (node (lf 83418980732527781374738436) (lf 9372080991117006307372) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3825639449) (lf 15235514462) (lf 3825639449) (lf 3825639449)) (node (lf 69825364451415) (lf 6789149504627947126816) (lf 69825364451415) (lf 69825364451415)) (lf 3260709)) (node (node (lf 10805764239) (lf 8265105217603160948794) (lf 10805764239) (lf 10805764239)) (node (lf 8338874188302428700867) (lf 990896381021896716) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108541542600) (lf 990888686185218086) (lf 128108541542600) (lf 128108541542600)) (lf 3391835))) (node (node (node (lf 1171591) (lf 13691297868) (lf 1171591) (lf 1171591)) (node (lf 15637881001) (lf 1022405085873045518) (lf 15637881001) (lf 15637881001)) (node (lf 130305886822541) (lf 7674638249566820237332) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056439) (lf 120960775340120) (lf 2056439) (lf 2056439))) (node (node (lf 1215997189231337478) (lf 14630469660) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 11215841098488869093392) (lf 124805710315558) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 135804250415255) (lf 127553415643158) (lf 135804250415255) (lf 135804250415255)) (lf 3195139)) (node (node (lf 2214797335) (lf 117659421818926) (lf 2214797335) (lf 2214797335)) (node (lf 1126004372998078634) (lf 7010429357724455305228) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101304993) (lf 990893083829141536) (lf 15101304993) (lf 15101304993)) (lf 3473717)) (node (node (lf 1297054836503805968) (lf 13690896460) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 1026932878448541828) (lf 6789095451536813932558) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 109412288176133264657432618) (lf 936839988267057190) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3359079))) (node (node (node (lf 1253511) (lf 15033475168) (lf 1253511) (lf 1253511)) (node (lf 1417261) (lf 124804502355988) (lf 1417261) (lf 1417261)) (node (lf 114362766901390) (lf 990896381558767636) (lf 114362766901390) (lf 114362766901390)) (lf 7852564533)) (node (node (lf 3288604689) (lf 7896017206044386557996) (lf 3288604689) (lf 3288604689)) (node (lf 837768498751226002) (lf 124806918275128) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 123709622509721) (lf 7674584209669826576410) (lf 123709622509721) (lf 123709622509721)) (lf 3244301)) (node (node (lf 12416458905) (lf 7896044232040197341236) (lf 12416458905) (lf 12416458905)) (node (lf 11658900734476825231388) (lf 990876589812301836) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 59930162274341) (lf 7674737335355692335136) (lf 59930162274341) (lf 59930162274341)) (lf 3277117)) (node (node (lf 8338730055520019054755) (lf 15435874388) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15503909063) (lf 891790796243042318) (lf 15503909063) (lf 15503909063)) (node (lf 1024109) (lf 936845485825196080) (lf 1024109) (lf 1024109)) (lf 3391859)))) (node (node (node (node (lf 286739) (lf 3473791) (lf 286739) (lf 286739)) (node (lf 8412526040113757855876) (lf 138553498501216) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1663051) (lf 1044919785877618708) (lf 1663051) (lf 1663051)) (node (lf 7449927727) (lf 104459913379900) (lf 7449927727) (lf 7449927727))) (node (node (lf 9597722763) (lf 837764092583575580) (lf 9597722763) (lf 9597722763)) (node (lf 1062946280693858444) (lf 1022413882771505178) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5839167571) (lf 6789122477532624715798) (lf 5839167571) (lf 5839167571)) (lf 1007675)) (node (node (lf 12013707411) (lf 9371909854331165917228) (lf 12013707411) (lf 12013707411)) (node (lf 1098977826827436180) (lf 127558584090686) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123709890977997) (lf 990896381961420826) (lf 123709890977997) (lf 123709890977997)) (lf 3293463)) (node (node (lf 33537051025429) (lf 126455917625396) (lf 33537051025429) (lf 33537051025429)) (node (lf 1515697) (lf 792710506539778060) (lf 1515697) (lf 1515697)) (node (lf 131407277777095) (lf 990893084097576996) (lf 131407277777095) (lf 131407277777095)) (lf 3342673))) (node (node (node (lf 106501) (lf 1135002772669693998) (lf 106501) (lf 106501)) (node (lf 3288670245) (lf 1022407284762116108) (lf 3288670245) (lf 3288670245)) (node (lf 114912724082829) (lf 7305649324896429572116) (lf 114912724082829) (lf 114912724082829)) (node (lf 974947) (lf 120959030509630) (lf 974947) (lf 974947))) (node (node (lf 81000834017446539126980612) (lf 13690830876) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105015105872015) (lf 124805307940896) (lf 105015105872015) (lf 105015105872015)) (node (lf 52232775721043) (lf 7231952421693516349462) (lf 52232775721043) (lf 52232775721043)) (lf 69826438225983)) (node (node (lf 810731505810817156) (lf 98967723868206) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101716906541208) (lf 5903597691702104670220) (lf 101716906541208) (lf 101716906541208)) (node (lf 53332690018337) (lf 747685505382268960) (lf 53332690018337) (lf 53332690018337)) (lf 3260711)) (node (node (lf 12819062935) (lf 8265123232001670463546) (lf 12819062935) (lf 12819062935)) (node (lf 55531042054213) (lf 120955675066380) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108541313192) (lf 990893084231794726) (lf 128108541313192) (lf 128108541313192)) (lf 3539291))) (node (node (node (lf 57349) (lf 688133) (lf 57349) (lf 57349)) (node (lf 3959791659) (lf 124804099702798) (lf 3959791659) (lf 3959791659)) (node (lf 8707800064226900869260) (lf 7969822183543728963604) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2056419)) (node (node (lf 1187983) (lf 15301640220) (lf 1187983) (lf 1187983)) (node (lf 11879686313) (lf 127558583894054) (lf 11879686313) (lf 11879686313)) (node (lf 972895731106496662) (lf 936831192174034966) (lf 972895731106496662) (lf 972895731106496662)) (lf 3449251)) (node (node (lf 3825410069) (lf 9371927869829187059758) (lf 3825410069) (lf 3825410069)) (node (lf 9224227823600260169882) (lf 666609716973174796) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101206689) (lf 882793492458733600) (lf 15101206689) (lf 15101206689)) (lf 3522871)) (node (node (lf 10625756950164750401552) (lf 123158993305676) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 12027736542807803314182) (lf 720654009731645454) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1941675) (lf 7674674293757002055728) (lf 1941675) (lf 1941675)) (lf 3539303))) (node (node (node (lf 1253509) (lf 15301640197) (lf 1253509) (lf 1253509)) (node (lf 33538124849165) (lf 124809334915092) (lf 33538124849165) (lf 33538124849165)) (node (lf 130855441318030) (lf 7674728321559367811092) (lf 130855441318030) (lf 130855441318030)) (lf 16443547829)) (node (node (lf 10805715087) (lf 9297969755648862617644) (lf 10805715087) (lf 10805715087)) (node (lf 64325524332597) (lf 127558584041528) (lf 64325524332597) (lf 64325524332597)) (node (lf 119311374549144) (lf 7674593216869081333786) (lf 119311374549144) (lf 119311374549144)) (lf 3162383)) (node (node (lf 1269787) (lf 9371783757939645825076) (lf 1269787) (lf 1269787)) (node (lf 69823216705583) (lf 7010483400919983849484) (lf 69823216705583) (lf 69823216705583)) (node (lf 13134568224772871192612) (lf 936836689732173856) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3178821)) (node (node (lf 88253503491431971867082756) (lf 9371927891819419615318) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436416071) (lf 855762000834707470) (lf 5436416071) (lf 5436416071)) (node (lf 7315693645) (lf 936849882932019256) (lf 7315693645) (lf 7315693645)) (lf 3539315)))) (node (node (node (node (lf 1204357) (lf 98959536390151) (lf 1204357) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 139653278580836) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698520779) (lf 720657308266528788) (lf 14698520779) (lf 14698520779)) (node (lf 16040911023) (lf 120960238354492) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403045515) (lf 1144008871808172060) (lf 10403045515) (lf 10403045515)) (node (lf 34637904994319) (lf 138003474497562) (lf 34637904994319) (lf 34637904994319)) (node (lf 14430134467) (lf 7969714098252183502870) (lf 14430134467) (lf 14430134467)) (lf 2056379)) (node (node (lf 14161207443) (lf 123156845821996) (lf 14161207443) (lf 14161207443)) (node (lf 4228325399) (lf 124809335324742) (lf 4228325399) (lf 4228325399)) (node (lf 123160135155916) (lf 936833391197290522) (lf 123160135155916) (lf 123160135155916)) (lf 3490077)) (node (node (lf 33537319477261) (lf 139650057355316) (lf 33537319477261) (lf 33537319477261)) (node (lf 4765294659) (lf 855760899175579660) (lf 4765294659) (lf 4765294659)) (node (lf 128108608413863) (lf 936838887815741476) (lf 128108608413863) (lf 128108608413863)) (lf 3490133))) (node (node (node (lf 1155205) (lf 1144013270325116980) (lf 1155205) (lf 1155205)) (node (lf 11879653543) (lf 124803965485068) (lf 11879653543) (lf 11879653543)) (node (lf 121510062301381) (lf 6789149498030877360148) (lf 121510062301381) (lf 121510062301381)) (node (lf 811059) (lf 1044943978355015748) (lf 811059) (lf 811059))) (node (node (lf 774698310208405636) (lf 125351037141020) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8781442908838841073806) (lf 90166597746724) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48934106488855) (lf 990893083158052886) (lf 48934106488855) (lf 48934106488855)) (lf 115457101795695841518534718)) (node (node (lf 10256777027746147745798) (lf 8264979110216524578862) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 34638576115739) (lf 7010402336126691033100) (lf 34638576115739) (lf 34638576115739)) (node (lf 1585320401457315872) (lf 7305703374689027883040) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3457325)) (node (node (lf 87971266216078) (lf 123157785346106) (lf 87971266216078) (lf 87971266216078)) (node (lf 97926681115941660810297348) (lf 6789068429939049660430) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 893003) (lf 972868784883204134) (lf 893003) (lf 893003)) (lf 3318163))) (node (node (node (lf 204817) (lf 139647037456468) (lf 204817) (lf 204817)) (node (lf 12550774955) (lf 127558583697422) (lf 12550774955) (lf 12550774955)) (node (lf 14027415751) (lf 882786895388966932) (lf 14027415751) (lf 14027415751)) (lf 1859763)) (node (node (lf 1187857) (lf 16912449564) (lf 1187857) (lf 1187857)) (node (lf 434227) (lf 138000520937520) (lf 434227) (lf 434227)) (node (lf 1108003719927611542) (lf 720660606801412122) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3178761)) (node (node (lf 5973155865) (lf 9371972905825460846638) (lf 5973155865) (lf 5973155865)) (node (lf 33539064438813) (lf 7969669056758351577100) (lf 33539064438813) (lf 33539064438813)) (node (lf 843875) (lf 120957016965152) (lf 843875) (lf 843875)) (lf 3359035)) (node (node (lf 15100813457) (lf 139651667968076) (lf 15100813457) (lf 15100813457)) (node (lf 118210990497987) (lf 738668408241160206) (lf 118210990497987) (lf 118210990497987)) (node (lf 1958059) (lf 891809487940714544) (lf 1958059) (lf 1958059)) (lf 3285391))) (node (node (node (lf 1384593) (lf 15435874309) (lf 1384593) (lf 1384593)) (node (lf 97318390292645) (lf 1022413882503069718) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436448785) (lf 7969930269934786052116) (lf 5436448785) (lf 5436448785)) (lf 8523800663)) (node (node (lf 11879456909) (lf 9297996777246626889772) (lf 11879456909) (lf 11879456909)) (node (lf 93091568025196665124454420) (lf 108858295500860) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52232909840411) (lf 7010591495007622332442) (lf 52232909840411) (lf 52232909840411)) (lf 3293455)) (node (node (lf 12550627475) (lf 8043744285419708792884) (lf 12550627475) (lf 12550627475)) (node (lf 17114325179) (lf 720652912501719052) (lf 17114325179) (lf 17114325179)) (node (lf 134705812644037) (lf 1044953871543894048) (lf 134705812644037) (lf 134705812644037)) (lf 3293509)) (node (node (lf 95119098552483) (lf 9298194958719975735382) (lf 95119098552483) (lf 95119098552483)) (node (lf 5973352521) (lf 7231799298206673846292) (lf 5973352521) (lf 5973352521)) (node (lf 7315497005) (lf 127555697344568) (lf 7315497005) (lf 7315497005)) (lf 3219847))))) (node (node (node (node (node (lf 90119) (lf 3473789) (lf 90119) (lf 90119)) (node (lf 125905692598437) (lf 125358956118106) (lf 125905692598437) (lf 125905692598437)) (node (lf 14027399365) (lf 6493947549655459119124) (lf 14027399365) (lf 14027399365)) (node (lf 16980484269) (lf 7969930289725995352120) (lf 16980484269) (lf 16980484269))) (node (node (lf 7379454317793767374980) (lf 16912523388) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 130304007577741) (lf 1022425977131155478) (lf 130304007577741) (lf 130304007577741)) (node (lf 15101206733) (lf 127553281703956) (lf 15101206733) (lf 15101206733)) (lf 17114783975)) (node (node (lf 7674638256168252850316) (lf 1035922479140995116) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 134702591025317) (lf 14764761148) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510733439131) (lf 936833390257602586) (lf 121510733439131) (lf 121510733439131)) (lf 3277077)) (node (node (lf 120409073868947) (lf 8265123228703135580212) (lf 120409073868947) (lf 120409073868947)) (node (lf 140200551866543) (lf 738667311011233804) (lf 140200551866543) (lf 140200551866543)) (node (lf 9003056068993060733092) (lf 6789194542823244169252) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3260743))) (node (node (node (lf 1204363) (lf 1026915281966759980) (lf 1204363) (lf 1204363)) (node (lf 1035920284480454790) (lf 16845135932) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14698504387) (lf 990879888884105236) (lf 14698504387) (lf 14698504387)) (node (lf 202317522370640) (lf 127557845057596) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 7453250302387237781643) (lf 1035926877187244060) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957880799342247591950) (lf 87967574491168) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 48933972254741) (lf 7305658333195195957270) (lf 48933972254741) (lf 48933972254741)) (lf 1711436586065690684)) (node (node (lf 46731190542357) (lf 9371981911925203976236) (lf 46731190542357) (lf 46731190542357)) (node (lf 11437512784544167936022) (lf 127558584238160) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 53332690034775) (lf 7674584212968361459744) (lf 53332690034775) (lf 53332690034775)) (lf 3293473)) (node (node (lf 10805797015) (lf 12482936890) (lf 10805797015) (lf 10805797015)) (node (lf 14161584323) (lf 76972122669068) (lf 14161584323) (lf 14161584323)) (node (lf 8781695141208057757862) (lf 127554355445796) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3277145))) (node (node (node (lf 188423) (lf 12483338298) (lf 188423) (lf 188423)) (node (lf 15637749925) (lf 124803965763596) (lf 15637749925) (lf 15637749925)) (node (lf 130306155323533) (lf 6789194534027151147028) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007267) (lf 1044953874765119568) (lf 2007267) (lf 2007267))) (node (node (lf 1171471) (lf 14362001436) (lf 1171471) (lf 1171471)) (node (lf 3288719405) (lf 1022413883576811558) (lf 3288719405) (lf 3288719405)) (node (lf 119311441748119) (lf 972859988790181910) (lf 119311441748119) (lf 119311441748119)) (lf 2072801)) (node (node (lf 963853893275631750) (lf 11677630510) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 94905178124557991190806554) (lf 6124985642184786214924) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123709890961569) (lf 828750296393383968) (lf 123709890961569) (lf 123709890961569)) (lf 3244337)) (node (node (lf 1318945) (lf 138550948364346) (lf 1318945) (lf 1318945)) (node (lf 918844288368394372) (lf 675618013457858574) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 811083) (lf 990896382766727206) (lf 811083) (lf 811083)) (lf 3391845))) (node (node (node (lf 598057) (lf 14630821978) (lf 598057) (lf 598057)) (node (lf 12550758563) (lf 1022413882368851988) (lf 12550758563) (lf 12550758563)) (node (lf 13624729743) (lf 127553281425428) (lf 13624729743) (lf 13624729743)) (lf 8389566549)) (node (node (lf 2214731789) (lf 9371729710346070769708) (lf 2214731789) (lf 2214731789)) (node (lf 12148170899) (lf 124809335144496) (lf 12148170899) (lf 12148170899)) (node (lf 12691792317210438467608) (lf 720660609083113498) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3326217)) (node (node (lf 10805780629) (lf 139649654702126) (lf 10805780629) (lf 10805780629)) (node (lf 68723570810909) (lf 693631312455745548) (lf 68723570810909) (lf 68723570810909)) (node (lf 1859779) (lf 1044939577892519968) (lf 1859779) (lf 1859779)) (lf 3522875)) (node (node (lf 11476983971) (lf 15033172052) (lf 11476983971) (lf 11476983971)) (node (lf 14430036163) (lf 7674638246268285353998) (lf 14430036163) (lf 14430036163)) (node (lf 9224444023323630321834) (lf 127555160473648) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3482023)))) (node (node (node (node (lf 155659) (lf 3383707) (lf 155659) (lf 155659)) (node (lf 8412490009117514285188) (lf 139652607492186) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15638077641) (lf 7674539170375017906196) (lf 15638077641) (lf 15638077641)) (node (lf 1040495) (lf 936853181466918972) (lf 1040495) (lf 1040495))) (node (node (lf 1812062219) (lf 1144052852877934716) (lf 1812062219) (lf 1812062219)) (node (lf 8707655931444491223180) (lf 124804636852246) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123709085556937) (lf 990876590483390486) (lf 123709085556937) (lf 123709085556937)) (lf 1024123)) (node (node (lf 1812127763) (lf 8265105209906579554348) (lf 1812127763) (lf 1812127763)) (node (lf 1098979476296319140) (lf 15571116092) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1126020867820175514) (lf 127553684078618) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3211543)) (node (node (lf 18143888236557) (lf 123157382692916) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564849) (lf 7010555458514021908492) (lf 1564849) (lf 1564849)) (node (lf 13208400242012121219110) (lf 1044931881579446308) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3178833))) (node (node (node (lf 1597587) (lf 963865986829303854) (lf 1597587) (lf 1597587)) (node (lf 2751782949) (lf 1022399588180606988) (lf 2751782949) (lf 2751782949)) (node (lf 12249124497688531386380) (lf 738671706776043540) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 958563) (lf 7969930293024530235454) (lf 958563) (lf 958563))) (node (node (lf 42334217805837) (lf 12482723868) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318524477583) (lf 1022435873407041568) (lf 97318524477583) (lf 97318524477583)) (node (lf 12544308434414017740820) (lf 792716001816215574) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 1139548161054703836)) (node (node (lf 83418980840614172431630340) (lf 6862999539014284247086) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1405154423310975000) (lf 16846127198) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1576312652513886294) (lf 7674593220167616217120) (lf 1576312652513886294) (lf 1576312652513886294)) (lf 3309861)) (node (node (lf 12819112087) (lf 8412679170193105797178) (lf 12819112087) (lf 12819112087)) (node (lf 1613893) (lf 855760901323079692) (lf 1613893) (lf 1613893)) (node (lf 128108541542568) (lf 1044931881713664038) (lf 128108541542568) (lf 128108541542568)) (lf 3440987))) (node (node (node (lf 1237127) (lf 13691314252) (lf 1237127) (lf 1237127)) (node (lf 8560118009301034123428) (lf 1022408384407977998) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 130306960629901) (lf 828743699323617300) (lf 130306960629901) (lf 130306960629901)) (node (lf 2023651) (lf 127557845106776) (lf 2023651) (lf 2023651))) (node (node (lf 1215997189164187654) (lf 1144034160575987740) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 11879702701) (lf 1022421580158320678) (lf 11879702701) (lf 11879702701)) (node (lf 118211661586583) (lf 7674701301061115166742) (lf 118211661586583) (lf 118211661586583)) (lf 3227907)) (node (node (lf 3825410071) (lf 9298122879135705120814) (lf 3825410071) (lf 3825410071)) (node (lf 1126004372998078618) (lf 7231790286609372577804) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101272273) (lf 828750298675085344) (lf 15101272273) (lf 15101272273)) (lf 3522869)) (node (node (lf 10625756950164750401552) (lf 1144026463994544204) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1026932878649892996) (lf 7010456380421731205134) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1958125) (lf 120957419896870) (lf 1958125) (lf 1958125)) (lf 3408231))) (node (node (node (lf 1384583) (lf 15033171975) (lf 1384583) (lf 1384583)) (node (lf 33538393350181) (lf 1022424877485293588) (lf 33538393350181) (lf 33538393350181)) (node (lf 1071971074081079438) (lf 855765299369590804) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 7852433461)) (node (node (lf 5436088337) (lf 8043591158634331406380) (lf 5436088337) (lf 5436088337)) (node (lf 1482805) (lf 1022421581366280248) (lf 1482805) (lf 1482805)) (node (lf 123159866687688) (lf 738675007592628250) (lf 123159866687688) (lf 123159866687688)) (lf 3260685)) (node (node (lf 14563942553) (lf 8043618184630142189620) (lf 14563942553) (lf 14563942553)) (node (lf 1564735) (lf 6493974566855176880140) (lf 1564735) (lf 1564735)) (node (lf 64328208785445) (lf 7969885240535582031904) (lf 64328208785445) (lf 64328208785445)) (lf 3309885)) (node (node (lf 1351717) (lf 16912449620) (lf 1351717) (lf 1351717)) (node (lf 8486466154191170060422) (lf 120955809005582) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 893005) (lf 972874282844225584) (lf 893005) (lf 893005)) (lf 3424627)))) (node (node (node (node (lf 548899) (lf 3506559) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 139653010145376) (lf 1368103) (lf 1368103)) (node (lf 6107537483) (lf 6125039689778361270292) (lf 6107537483) (lf 6107537483)) (node (lf 8523735087) (lf 127556100014140) (lf 8523735087) (lf 8523735087))) (node (node (lf 10403029131) (lf 1008900880973791260) (lf 10403029131) (lf 10403029131)) (node (lf 1433647) (lf 84669039607834) (lf 1433647) (lf 1433647)) (node (lf 6107603027) (lf 720658407778156566) (lf 6107603027) (lf 6107603027)) (lf 2072827)) (node (node (lf 14161191059) (lf 8265123224305089069100) (lf 14161191059) (lf 14161191059)) (node (lf 1098979476296204436) (lf 127558584139844) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 139103322218715) (lf 855768597904474138) (lf 139103322218715) (lf 139103322218715)) (lf 3326231)) (node (node (lf 33537051025421) (lf 9298194940028278063156) (lf 33537051025421) (lf 33537051025421)) (node (lf 1515681) (lf 828739301277106188) (lf 1515681) (lf 1515681)) (node (lf 131407277777063) (lf 1044936279626022948) (lf 131407277777063) (lf 131407277777063)) (lf 3375445))) (node (node (node (lf 172037) (lf 1144009971790233646) (lf 172037) (lf 172037)) (node (lf 3825541157) (lf 1022413881831981068) (lf 3825541157) (lf 3825541157)) (node (lf 121509793849541) (lf 7674584206371291693076) (lf 121509793849541) (lf 121509793849541)) (node (lf 974931) (lf 127556100276286) (lf 974931) (lf 974931))) (node (node (lf 81000834017453136398098436) (lf 1135019264605519900) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 131403384938639) (lf 127558583844896) (lf 131403384938639) (lf 131403384938639)) (node (lf 52232775721031) (lf 7305739397988488773654) (lf 52232775721031) (lf 52232775721031)) (lf 14093884496544902529118)) (node (node (lf 98966046916740) (lf 9297969756748374245422) (lf 98966046916740) (lf 98966046916740)) (node (lf 1531963) (lf 6051171644292049518604) (lf 1531963) (lf 1531963)) (node (lf 53332689952801) (lf 1044926383752790048) (lf 53332689952801) (lf 53332689952801)) (lf 3309863)) (node (node (lf 12819062927) (lf 119859250413626) (lf 12819062927) (lf 12819062927)) (node (lf 55531042086981) (lf 127558113918988) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108407095464) (lf 1044936279760240678) (lf 128108407095464) (lf 128108407095464)) (lf 3162463))) (node (node (node (lf 139271) (lf 1089620) (lf 139271) (lf 139271)) (node (lf 3959808043) (lf 1022425976594284558) (lf 3959808043) (lf 3959808043)) (node (lf 8707854109071898132620) (lf 990893083023835156) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2056403)) (node (node (lf 1171595) (lf 1144039658134208540) (lf 1171595) (lf 1171595)) (node (lf 11879686289) (lf 96763667513392) (lf 11879686289) (lf 11879686289)) (node (lf 1108004270019068054) (lf 120956346155030) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3514795)) (node (node (lf 5972893717) (lf 123156980039726) (lf 5972893717) (lf 5972893717)) (node (lf 33539064504365) (lf 1044916486805815308) (lf 33539064504365) (lf 33539064504365)) (node (lf 1013430876934635680) (lf 891800691847692320) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3211577)) (node (node (lf 1319065) (lf 125358016593996) (lf 1319065) (lf 1319065)) (node (lf 98531217821732469624815622) (lf 7305631307199385174030) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958115) (lf 1044936280431329328) (lf 1958115) (lf 1958115)) (lf 3391851))) (node (node (node (lf 1384581) (lf 15301910628) (lf 1384581) (lf 1384581)) (node (lf 90673421238059478307651620) (lf 127558583746580) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1712209) (lf 7969876226739257507860) (lf 1712209) (lf 1712209)) (lf 138554908639412)) (node (node (lf 11879456911) (lf 9371756731943835041836) (lf 11879456911) (lf 11879456911)) (node (lf 31339638464533) (lf 104460248924220) (lf 31339638464533) (lf 31339638464533)) (node (lf 1008925627905540248) (lf 792718200839471130) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3211535)) (node (node (lf 50031738724379) (lf 112162266251316) (lf 50031738724379) (lf 50031738724379)) (node (lf 8523341871) (lf 7674566187574735667212) (lf 8523341871) (lf 8523341871)) (node (lf 107598678076771388835266596) (lf 1044949473497317408) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3195205)) (node (node (lf 88255274378863047984037892) (lf 123159664394326) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5973286983) (lf 5903633724897170210836) (lf 5973286983) (lf 5973286983)) (node (lf 7315693613) (lf 972878680487854136) (lf 7315693613) (lf 7315693613)) (lf 3252619)))) (node (node (node (node (lf 1335429) (lf 123151744991239) (lf 1335429) (lf 1335429)) (node (lf 96218610196643) (lf 138553901154406) (lf 96218610196643) (lf 96218610196643)) (node (lf 13758980235) (lf 7010483405318030360596) (lf 13758980235) (lf 13758980235)) (node (lf 2089199) (lf 114355518177340) (lf 2089199) (lf 2089199))) (node (node (lf 11476787339) (lf 11677319196) (lf 11476787339) (lf 11476787339)) (node (lf 25841409253391) (lf 127558583795738) (lf 25841409253391) (lf 25841409253391)) (node (lf 14430134419) (lf 990879889018322966) (lf 14430134419) (lf 14430134419)) (lf 2072701)) (node (node (lf 12013756563) (lf 9371954890327439704108) (lf 12013756563) (lf 12013756563)) (node (lf 7986470969) (lf 124807858077766) (lf 7986470969) (lf 7986470969)) (node (lf 138553499295962) (lf 990910675612794906) (lf 138553499295962) (lf 138553499295962)) (lf 3178785)) (node (node (lf 33537050976269) (lf 9372080995515052818484) (lf 33537050976269) (lf 33537050976269)) (node (lf 5033730115) (lf 882782497342455820) (lf 5033730115) (lf 5033730115)) (node (lf 131407143297191) (lf 972867685371576356) (lf 131407143297191) (lf 131407143297191)) (lf 3539285))) (node (node (node (lf 1220741) (lf 1144013270459334708) (lf 1220741) (lf 1220741)) (node (lf 12416524455) (lf 1022425976460066828) (lf 12416524455) (lf 12416524455)) (node (lf 130306155323589) (lf 747678906030800916) (lf 130306155323589) (lf 130306155323589)) (node (lf 679987) (lf 1044949475913236548) (lf 679987) (lf 679987))) (node (node (lf 918813498284261508) (lf 688156) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8781505959783715651726) (lf 124805576097828) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 52232641470535) (lf 855766396733718550) (lf 52232641470535) (lf 52232641470535)) (lf 1148555360443678910)) (node (node (lf 10268893331) (lf 102266258800686) (lf 10268893331) (lf 10268893331)) (node (lf 94905178124558541550665770) (lf 7674485122781442850828) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1585320401457250336) (lf 7674638256163890004000) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3522861)) (node (node (lf 104464343318678) (lf 9371954898024021098554) (lf 104464343318678) (lf 104464343318678)) (node (lf 97926681115943860034904068) (lf 666610814203101198) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 892971) (lf 120957419618342) (lf 892971) (lf 892971)) (lf 3375457))) (node (node (node (lf 335889) (lf 14362386518) (lf 335889) (lf 335889)) (node (lf 11611234443) (lf 1022401787740766228) (lf 11611234443) (lf 11611234443)) (node (lf 14027415695) (lf 936830091722719252) (lf 14027415695) (lf 14027415695)) (lf 1728691)) (node (node (lf 1140973581) (lf 17046683676) (lf 1140973581) (lf 1140973581)) (node (lf 3959857203) (lf 1022424879364341808) (lf 3959857203) (lf 3959857203)) (node (lf 1777753) (lf 7010483408616565243930) (lf 1777753) (lf 1777753)) (lf 3211529)) (node (node (lf 10268893333) (lf 126455514972206) (lf 10268893333) (lf 10268893333)) (node (lf 68723570860077) (lf 990874390789013516) (lf 68723570860077) (lf 68723570860077)) (node (lf 811075) (lf 87967238946848) (lf 811075) (lf 811075)) (lf 3391803)) (node (node (lf 2617548835) (lf 14362001492) (lf 2617548835) (lf 2617548835)) (node (lf 127007083520195) (lf 7231871352502177021966) (lf 127007083520195) (lf 127007083520195)) (node (lf 1859787) (lf 936845484885508144) (lf 1859787) (lf 1859787)) (lf 3375473))) (node (node (node (lf 1646737) (lf 15436128358) (lf 1646737) (lf 1646737)) (node (lf 97318390292621) (lf 1022418280549646358) (lf 97318390292621) (lf 97318390292621)) (node (lf 6510223433) (lf 990910675210141716) (lf 6510223433) (lf 6510223433)) (lf 1040503)) (node (node (lf 14026940557) (lf 9371783753541599313964) (lf 14026940557) (lf 14026940557)) (node (lf 101716973740197) (lf 114355853721660) (lf 101716973740197) (lf 101716973740197)) (node (lf 12765696389844703002698) (lf 7674674281662374150170) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3326223)) (node (node (lf 14698111123) (lf 8265105214304626065460) (lf 14698111123) (lf 14698111123)) (node (lf 1564847) (lf 1044923083875680268) (lf 1564847) (lf 1564847)) (node (lf 134705812644005) (lf 120957017243680) (lf 134705812644005) (lf 134705812644005)) (lf 3342661)) (node (node (lf 99517413499043) (lf 138552827412566) (lf 99517413499043) (lf 99517413499043)) (node (lf 13490512069) (lf 7674521155976508391444) (lf 13490512069) (lf 13490512069)) (node (lf 16980484325) (lf 7674701319752812838968) (lf 16980484325) (lf 16980484325)) (lf 3375485))))))
set_option maxRecDepth 524288 in
private def p29597 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13527bdc67b0cfa27f24b0c6170c2625827bccbad18da06646b24f77884a035c0534f75883211c2769c55d0c2a1a0c10d858e8ebb1a3c76946db8db61d723a0c74105491aa634786a89ee719942f986a38d1e1a8a3a6c74d0e7b1f9c39e4e69807e01045368abf05ee2bb2352c68f0d4933c612b8e68987b33c461e818d1a593dc624c852d0a013b4e35186399da618e27b7c52d0d6d2dce7b68b73032633727b6c18d03322d9a7b5c4c50cc13da634a825706e20cfa3e5c7cb0fce1d3239dc7c90ff21cea7b3c7430ec53d961178ad48deb1f9c3e540c9808a1fec37a80c89ec701140644f618c261632370c7f70dc201a2394c795039e1dc43944f4180d23d040fa4f5f8f921fe44024f5d82c6021a156c2ad04493d6e3d0870d8ff61c323f6c8030fda19027a5cf4b0e211c0e3fe87029eb323dc1ad88fe9eaf1c8c0ea4f558e961ef437e4ec9821604f2375cec90dd51d463fc87509ea719b43f7c7f90fde19023d2c7f70f493d4638f8f4f8ff61bd27a6c1cf0f4a3d2e3fb87229e931f4c3b14f478ffa1baa7a2c16f0202021a7a1c103010d3d0639586de8b2f01a42cb87a690f70134161487990f221ec0434f3f81f2021a72cc171010d1a8672c86670b7a1a8279ec2eb05d23bf279dc7670ee61ed279cc69506e61f0276ec105010d3a4e34a81771d2520363b987668fa71f9c3e946b98d2a0dcc76e4639901a1d7434886b90c720cfa79bce890ffd3cd624c852709fd3cce77b85e69e63108c2f34ef98f5a3be2797c6230bcd3cb6636819b1ac93cae20c84509cab102c0434e5384360aaa1a9c69d1ca60d4c72a82e905d63c0238cc7fb0e313ca63928f278b2e01a2729c69d0bca099c1348e528eb31fdc3ac4f25848e16d239cc59d0b651b6e36d87389e47183c35b47d98fb2173277fc69d0cbe0ba41758eff0a252006333897a8da71b4c4004f21815e2ed278fc69d04c60de41a84f1d81b611c21c3c69d04c60e1c310834d0ca61afa3d5c80f0f553be634985030a02170c77c4e838d3a06242148e830d3a09a40c483529cef1a7473b47c18cfe1aea3d6c68f101a204436d86d30ffe1eb478e46d78dae1f02371c0690dc60cba78ec5030a0216f431886a09e37183c78cc67f0d6d13ce35886c889df13bc04184f29deb1a7477a4f178d3a0df435f44db8d3a061472f44d589b6194426a4f158c2e1a4433f83770d713c4e10d8dc69e23109421080329e1f1a4435087451e1b1a4433d86130d7116462ae85909e17159430d83ed0d1616a2784c4191d613c1e120823b0b093c162b2856904491ece36b87b29e07200c3d64f0188523bfe21380329dfb107c20d80329d0b3a143d64efb8c0e0a323e8c7d110253be631b86b69def159c2b480329deb0dec1aa478d8fce1e32779c6291de3200440187e09ddf395c3ef4eb18c123ac2776c60f1dd71a4435c4ee98ac619c42ff85849dcf07a41154ee581b6098c1c282be9dc7158c3018eb08e8b3b4c40646d98db21d123a0c7410fa31fe43e84ee184a60b1c15245d98bba17641a647d78fae173276fc5cd0f621f9c3ec4edd85c20cfa76dc25705c20d1a76cc5ed1daf1a3c35046b78d221ada76ac7ab1da7203c3ff47438fce1d0a768c2230c3a089a767c0510446187474d46e38eb6165e3ee86e2856301442cb82b104490c5e020823b03c20842186c30d0c960c5a766c051047a0ab411141d182a6043409581d11d971c0c764c7fd0e4105ee24d850c82f305ec00781789d8f039c0e64ec5822e04543304ec385c60d32760c6530cbe134a6b7cec11ade0fd46b84ec187ee0ff46b64ebf807e05a40434ebd8b3a10147524ebb8cea0c4275cc1e1041d3ade188830d0cea091c2d94eb5847a08ec1464eb387fe10042284eb18d3a09742f34eaf82e210447544ead8c3610642f34d299a6e08bc6944eab807a0a2422380c09d4b01447524ea980a208fc0434131822604c2753c11302d204c2752c22700620fba751c053080a021a750c0bd017e18241464e9f881e16d205ec03d01791cae3fe872a9d3708ec74d4e9d802200040fa85f703f13a6e02881e1044d3a6607e80ff1a7d3a5e028823d04513a560098007000201a41e986dd0f031fec3c046a98ffe1aa2749c3450c7e141236ac1f306c61b52748c40f010d16ee2dd86a90ffe1b6c3ae87eb067e172432045bb8b7616fc320833f0fde1fe43b04e8f830a39ae1bd8e7c8f17044409b46d5876e19ac057855b0aee1f2436a873b0f1639ac2e584309d1b188c23a4e8b82fe060c0194e89901e1d72743c69105c219fc1a38e6d0d7114ee3df853a9d0b1b4c408450f8d36143a741c65f0a25394672885129d030f9c0194e7f9c1a2e742168e0e9cfb1a7412e83509cd717f47354e7b8c0e0a4273cc2e30629160e2b185829cef0d3c1a8864b0baa1aba288c6970c0a107435786490a2139d61b181f3025230ba3dfce570f7d39ce1e180329ce31a6c24d84230a15398634d8e609cdf19a42fd83650d4539b6408875f90061d7a735c0af04f539a616f833e9ccf102c2da4e65851a0e2c1874e638d221eac3d686db0da61ffc40886a10b721ada3c7c6f50ff61e3a730c4231cbf126c28947d790061f5a72ec2e10689396e17482269cb31a4c24b84fe9caf203c4064e558a22197c1a94e538a22394625084a3006516be12b825511c916b62d680850b5d) (ReplayFast.packedGroup 6 0x179a817c1df03e940b6141820ea05729dc17c8ac4a0531aac33883cb08a11efe3df853ea04f17ec353502582d604e2811c7450d4d40861758ef4895b138409484950959407e07d80c4a03b186c2f3501b81e603122fac6170d7915de2fa8576a0331bbc38350178bf21a9a80ac07b0265404e30d868b07da168a808c4110b6d403e0f9866d0ae540361ad87f0a017096415f50098cea1982803c2590bcd401624b85008aef0edc2bb500384160c527c3c2e31f0e3b0a7c5c6751f154006149844b0b113ffe34586609ffb121c7fdc4191f6f186c7db4ff98cea160a7fbc5c709fd3fd630f86be9fe702540194fcf8c423f3a7f8c3791fc93e763348f9c9ccb082c732834c9fdf1a2c2d442778bf60da413b4fed841616127f5c55d0d061fba7f4c2e3069d3f9e13483509fcb098c7614fe386ce3f8633486a49fbf1dac382812a9fbb1b943ff4f299e5207327edc6e10df13f66042808109f13f5e2f282909e6708fc114434b843636e20c4c189030e0d2c7994fd580f612427e9c2e306213f461c786be9f9f0e0435f4fcd8e061b727e5c20b0c0616227e4c07b09f13f1e2de8ed69f8b095416f83448d7719f427086bb0f7e14f27e1c25d06993f0617186609f7f17cc3328ed69f7b09747614fbb813202f27dcc1ff05191a8624b86a09d2710747494fb787da11aa7d5c3791f19398e73184ff0b7a170c7d54fb18cde1fba350c6670d42398c27f88111f613ed63b987909f67395c27f8fb18b861ada7d7c02905d93eb63d985009f571adc7d4c8110da63b5a7d3c7450d453e9630e85a29f47079410640d184ca034415f4fa18482088a7cfcf0309fd3e761b386a29db7199c76d4f9b87721dc40344f998c020f142c14f9784c60b0a7cac7b30fb53d862ff8f609f2709342da4f91857e0b0413082268e971d2c36f4f8f82d204d27c6c263069933c62fa8cf09f17082c18746a19e061b4c3504f718d9a1bda7b6c70d0da13d8633885829e6b0b4c16880869dc3105c3ee4edb8bf23b5a764c25706c21a8c79b83429d43105c27f4e938a2a142a743c2d705aa021a72ec7990f5d394624d850a99e30edc2b8480f84ae0d1a401c24b0b6911b62ed846c8ffb0e8c1f745bb8d1e16ea3fdc4171d251a8634786a083a306340e847f98d3639423fbc03d1d411fd61b98e868fe7066c7b647f18d2a33c23f5c0471d911f9e2ae8f60855b014415647e58d223dc23eec6931e691f663088ee08f9b0dc476d47c18d221f021a1c695068515c62ad8570825700dc095458d8aba16320fdc03903f507de01c81f683f300e40fc41f5807207d21ddc03b07750ee601d83b8877b00ec1de40b5806a02d2058c035016102ce01a80b2816f00d405b413d808e04f2097c037025d032e02280ca819f011406740cd808a033210ec04904390efe01d83be825b00dc09647c78d2a39721eac04b07a90f5e02583d687a7012c1e943db80960f6a1ecc04b07b11aee34886ba8e37200c38d47c390061f1a372c80f0dc91e4e40787cc8ef71f743bd47358fba1cd2396c7dd0e591bbe3ee86ee8e931f743a446fb8fba1bea3c3c7dd0f251e163ee87868d9f1fdc36747798fee1de2399c7f70e651c463fb87108e0b1fdc38247738fee1e123aac7730ea91d3e3b9874e8e7f1dcc39f479d8f861e7238ec7c30e391f263f387d88f7b1f9c3f247998ff21e623bfc7f90f911dc63b8877e8f531dc43d447958ee21e523c4c7710f111dbe3de876e8e971ef43a547378f7a1cda397c7bd0e5d1b363fe86cc8eef1ff43bb47698ffa1da2365c7fb0d951ede3fd87b68e631fec39846418fea19023edc7f30c811b9e3f886408dcb1fac32045cd8fb61732034c6e700d11b7e37280688dbb1b7c03446d18dba01a200cc6d100311b3e36780188d9b1b3400c4431876e17d4335843101520a4c0f785768ecf1d9c3b988190d79163e306855d0b1d0cfe34a833e868f1a541a343418d2a0d021a2c69506891a9e34786a68d7b1a4435e45038d26140a27fc69309fd140634985008a0b1a4c28245738ab615ca2bac55b0ae915de2ad85768dab17f436a4ee780a23b9a158c23d05613b3e11d8ece9da301447684f078ac63c1a77dc25d1df53b963118ee49cbf1a6c72f417b8d3605ea761c69d1d853ae611d8eb89d4f00fc7534ebd84823af2098c03f02613aae07f8eaa9d3303ec74c4e9f849a3a7a111c051044508960288224844f0144113422b80a208aa1f7c05307dd1afe34c86be84530144114420f8082083a72dc0511cb5143634d850c86ab1a741aa45138d36144a285c69b0a15144628c8510818700f406140bf807a02fa0f6c56903d90eb62b383ac826f00fc09b4133807e04ca2d4c5650b511e2e01f878a828f013c0a340c1807a0302062c03d018904d601f8134827300fc09c45858ac616122c3c5630b0d169e2b285a68b4b15942d245a38aca168a106c0410419085602082148423010410842138082084a1e4c04307910f1e02183c6879b010c1e643cb80860f2a1e7c043079d0d3634e834c869f1a741a743518d3a0d42737c68f1cdd16262b185888d5f1a5c35749b98d1e26e2782c0511e091b2e3658018814302842f34f8987de159c1d586609f0f178413482670cc23e1624e849f00653e0e2f085df014e3bda7c0cda91ba60c8465749b98d261a544dc4f7f8bee07cc13b4f7d80a6)) (q (ReplayFast.packedGroup 6 0x63454c476f872e1dba8c4c0e701de29028c2c6e10dba1bb480cc70320311dbe30385e10ede0e54146514788960f323b7c6070c8e1abc32d876f0a92451c22280ff20ba412428e4a6f806e00ec53751478bc20e54148476f872a1dba51ecb29147a06645364b29833646123b7d16d060a0bbc12291470aca15a413682270d3e2adc8be8b2715aa29dc0248153006e03bc5908b2907ea1dbc36f517b804201ac05f51478c0e191c35785e1228e45ec1ca828d22cb0c148b6514780a617842b285670a9210041f7908f05260a440208245020a451c8b28086a30f3ad4113517b872a45ea8c2c19d145945ee30386470d5e1784148828d048a45ea8c1cb270a722caa8c0cb2707fa2caa8becae904622b52594cb29161d45ee01e80530bae177c23880f3012a3bdc05f842b0a3645e48bd83f1156a45f2594c19b06d92ad65928aaf156a14cc5564b2596522c8c29a8b24965314e429b8b28a2ff29cc29c8a70a2fb29dc55b8153164e2c3c0cd8728a2f7014c32785650ace0fbc0a08086a2f305c420184f8a2ef1c4c09e5175917e278c0bb89a6a2e7059c09c513b896e44ea8b8c113026d45be37581cea2db158c2b48b1ea2d7009c05f5169829a04f28b3c04b008e2a1a8b2c16322c7193c32d84d6a2c30354238515f8ac615a41238210a2bb05dc8adc527093214028acc5630ace0f2a8abc43d080e0f228aac4991fd5454e1908a78a27f00fc89f5151958a29dc17b8af4a29f05a409c514d880e03fc2208490a11f03fc847514b8dc244aa8a3c171010e09248a35149862e0aea8a3c245051d45160c1817f1ded450e2eb91418bbe01340298474963f09141084a8f963e2ca425e8a8ea27f044c04b8ef686831ed44068340a27b19c43574fed8cea3fb24d6c52d0a5226b24dac9ab0a5626d239cc4050e71165e2cb84e2a2770ff429983d31f6a120a89cc5cf0baa0afa3d3c3f7073a129c1eb84e50f0a1e9a89bc317224a44d63018582a0c70594831513382ca132c20184f48e73090439c513187460f2a897c42308e144b626784d10cc144ae39181d2a25308fc11351278222057c0a3512583c20832891c0fd017944861088317048e169288fc2e904ce0d3288ec5a91f42168a88dc589048e160a675cceb1702064c61751198c020f0c2c451178c120a4a88ac16b0261444e5d38da304e23792888c04f009a0712887c1851dfe442a886c41d0a2a143a885c18522120d5277fc65f1dfd44262f2826704d21fe2883c67f1dd53e1e3458f86a20b0dec7f451039f4e1ada880c61f1e2d43fe0168222a1fb1e4c3ff50fb8f7a189a77fc51308523bfa87cc49b09a543de1f6868b09a53dbe33e8f6e9eaf1b847ab50f58c060a42879c09706a143c60c2834e9d5b159475650ef901a206477550ed8dda02c2875ceeb0b8a0cfa252c121094943a637386f50ae5439e3e486e6a1cb0b7437250e38f66438640486a6a1bf183c86ec5ef08f6189a86dc255067d224612a8890a1b30a3414982d7017d39962f68e64a18f0b1486350d78ca60c3a86ac5ed0d4d43461718e79061e05a40994ed78416180c1464e65a19a1a9c76b83690cc6199486888e5127e256c171825d0c063992869c7c30fc1434633489348fd3395c775473f8e7e1fa2867c295052207fc12f8032a19b0d8435350cb8f7a18a2864c66906b61a8a863c1ef05193fb63018fec9f0f1a747c350c58cce3b5a861ced304361f543aa8326828300b401381412069430676290a8a17f03840e650bd9d5a0fba85dc1472173047408d8660a1171064311908aa16f0f4c37fc7890dfd42d607280b30dda1dcc1e950b3894e42c6085812e88b7116c2e98452a15f113c21d85e68e5303bc3948482a15b0ba41338ef4a1570fcc1ce812d21120ee2854c1670265429e3c88482a14b058c11f83349fdf13bc27c80811fde16d22bcc03501d61b4221fc579087e0f22851c59909920fba850c0e7006a011c08586dd0e06427284fc16d01ea395284ec1990259426e086818d0259426620885b483e307c41de50978cea162284ac7890e2d11ce253839d077111b62368472a127186435f5091820a1242847c44509213dd630f8f74a11b24242708910a117182480350898ee21c2a843c70d0fd53bce2f68ef2a10b174c2f2828ca1070cc41cd50818c0e41fe33986ae888f10d422385e6a0fb0934808507b8a9e124283cc7d30dcd41de2c083caa0eb047c3305073821604b2838c48d09ed41be0f28210a0db150c278430b848e00b4762830b20d715fc1085069899213d2833c23b044541962c085b68e13150c27c46f180ca018403381f50e5e1c2437890198256003c058401580ca018400880152031418e2658146a0c3153c27c505f822604ca80cc0b1203204b282ec097017d416e3978708a0b3022c7b180b320af3d1c37b50558116032a829c57d07954146775904f9cda0cfa826c099209703fc05f50498846144a740cf85206a134c0a28e80a08f090c1084ef39de63b5a80ecf1120394116122820e8e23053481c810f0df21c4409e4e5580863952821c49b09ad4106335866d12f540fe7128e1b0a6e356a81ec6930d22283a81dc0e301c234fa81cc08f1ec52f4e07780e517a52f0e01b803b178540de4ce866f13e140d67c284d68fa319ec78687d10fcd40ce329865f09ad0aa612b82a88ffb0ffc3fe503184b6) (ReplayFast.packedGroup 6 0xf643c48717239d07c60b18caf045a00b40178ad915ba08446c4822f1b52089c2c5859b1d8a31240f89240a49b05c419a41f1873a019c25e83d70f061c0c3bb81f0a3ab45e46ee8163195e019c116802d1bce0cd4041817102d2378462484bd20d636241178da9044e162c2db856b0afa376c1ce84a707ae47541de522f8b3a089a8bcd22f22f23784031805f249e074c38f870d2499493e29a8de4a49b058c65781091bca12ec8b4524b844636a28bcc163195e018c02f822d0212008c00e8171080645e404384f50a62077425992499a7245a47a5cf4b03a5491e0339245873a0f4a0f8c06700c642cc25381f0a487064c90e52419bb648fe20583caa47b10141f7523b841a44d4108523983262e3491bc0fb246b112c05f522b82e20c5e20884f482c708b418b8dd302c648aa808c0fb017d0c5e6f3822d005a08cc6d482270b3a377401782371b122b6456e859b21720c5c83b8ddb073a0bbc2c581111892019c031810920223784253812f0e021e041eb9233896e3792808c2371b12379c56c8add045a00b41198da9044e166c85c857f202148b60c68d38a4570cd40b18de705de0444624811919ee08b40848023003a48ac916808703b234e2905d20b17c948c607d80bca45f0e5c69c522d80c6017c0c690a782561c0c853522b80ce018c084802700fe10142078411081637746ef8de11bb6129c09787070ef611cc215842d245302fc5c65227823a00b485c82ff20d548962539223878e376a910c3a307fe0f1a90fc40909e1487604680b2a4371a247fa5219872e374a90bc3f507a548561268086a427377c908c46317c9483e2e98474a41b022c06f8f62a4170ad46ec52098232051a903c10b008e00dc69c807d240e04bc17781d30e461b8419583351ba5481e381872103a5481604a80f3017d480e2318ddd073a480626183d2a3ff091c75151fd846608bc6e983051b1147ee04b87f6a3f3044c8e451f7803a008c04351f583ca0bb28f9c01b0042021a183cec502650bfe18382ff0cc147c61fa8482a0333d1c80c51ef80f601fc27c51ed808e3ca28f5c3a5079147a622583c69f37012c1ce8f9aa3cf103c2a48490a3cb0bfc10851e3826a0c041848660a137054c84d409b8132026c2f351e18b020f2283bc40b20ed449611d912486db00dc1b651df806e055c1fe836ca3bb022c21680b4a3b703cc05e51d9807a03ec043445f88be11942f3507b881a41ea8ebc3f3073a0f4c1dc91d58eee1e0a8e9c46708d2179a8e8c3f100fe1dd4239842b017d473e25e813c886b03fc21a809b0181473608682f70255472e13880b4a0cb102c83243178afe0c5a8e4c16b0265471e11781df03f1471612682450b09470e3c28f27000a0f4a8a5c0ed22953b2e0e78ecb02593a460828e90a38300ec1fd8f26a37f101c8dec43d078d46ee04780ca96830c248a747f38fe62d040c88b4aa37319cc3388210a36f17842b18569235202fc03e80fd04220a323e1c5730f861f3a8dacb2b0a6a2cca8d9c09d1ded1c460708710a35317848d451b194c62aec57682f914d146b60708a58a3530a4c8238290a28729840ab8aae9ecb0a641664eb585e605540954aef962e0fe45934a739eca2b123b7c2f9205d1d660ad815314e50db67938707025902c630385e104da1a7c3b78aef232202c43ac828d23562bd40ac8b0f15d203b45378a911d6a0db43b490a78e42073275ac2ef05e61e2c53b4a6f8aca0c8474d8ad48eb302c48c88aef23561dbc058919115ea0b548d440b18bc2181c05887590526090c14847598c0e17840588eb5045a020403e806f0ace158c32386af0eb20f2c8c88aef20ba44fc215851b088a29bc27c8b2715aa46048c180ef009229dc0a98fdf8dc2429a058d1430c0e1dbc8cb919115de17843b6869f01623f7c587819b2359421e84386d08163181c3b785630c8e464457785e10eda19742b4826d05260844177831102263bdc04480b1235f2c3c594c19d149102c60588b0e8edb010401e82928eb34644577876f0c0e191c2f0865d0ac615a434f807100f2020c0428759232e2ca47ef82930422417c18840b18d3e0db43b686ef1492039c0584fdf84da0a0c04b913f1dee042458791ad15ea054c5318fdf06d92ca6587819b235a417c59451ada27e29da8cbc5e10cba158c2b4864705220a3489f91968eb34644577875923572c3c0c88a9e8eb302148c8876f0eb22bd48d4d19115de1dbc136869f0cba178477a85630ad22c3c54f91a904222b1417888a3071e0ce458a51a9961e19742b185690c8e0bbc187836d205a1db452486ef0ed7039c04680b08eb31784042919115de1dbc30385630ad209b434f828d04220bbc57a8159161e2ba411c836d0ed61d6419750478ac615a482351a782d613e28d2c1330621468e1cc8ab6a34303c40718a58a33f10241e5519786220842577d19707320e4432e85e10c0e0a342b285630b5a1dbc3238aef06220c5c2b285630b5a467657a85650ac616b458a919b86362b52577c6070bc20a343b785650ad246548cc82271522466c564832315dd466e1908ad4a333057c0888132a32f15942b18a6d8b5a2ada531d19714da0bc4531519785e60bdc55f51958102081409c51938a92423a3b7c76f232315948c7c5630b5946361ce913aa317111405f4f4183be3d0252fd18b0336064452f518b94da))) (q (q (ReplayFast.packedGroup 6 0x16c084802d02de05b46f08dd3061a0bdc09787070e5a02ac0fa902f002e36a414a922f1bb90a561fb92468157016c05580af1e4e47041fe8ddb1bbe10f44bb428b8516175414a4eb78296362402d8109004e008c01691d901f602f40b687f704da374c12c82f7025e1c1c396902f24951396011811919ee06340c98d39171a05848ec430b80fe0fc4202840f0822102c6ee8ddf1bc2376c0ab8163195e0464185922d19ed058e2088de10816376c2028ddd073a103c6ef83f1097a058c3c09216861700dc02d8027023233dc0c98b8d035a02fc5f2842b20e104fe624803700b6009c01184e5195e046467b8ebb027e34e40b08eb720120c2c0c98b8d1bc6476407d81ad017e111491c840517ca10ac6ef8ddb1bba41c60728f9aa013058401790771bb6129c6f08de308223b2e2a384f8861731242728caf1d6e07c409f8d3902c23aec02d8109004e008c00e830b06da376c06e80871d46103c6ee8ddf215603ac21592289d6f2b6456e815702aa37846e992270e13133491541f1805a3b2a09fc02f03e213946578023003a1c2475b8ddf081e04fc0434ecb809601246ee922f1b513ade2728caf023233dc62480ef1d9637840b284111d6d3b2e077818d02a60424765470998921394657811919ee06340a98ebb021201fc03d80dd0e12377c75b8de11d97129c29c8eca9d6f31240a984e5195e2b6456e8ebb0236312401b805b005a44cc27a8ddd0966133402590b9244e1b448358eb70f02162c1ec470981ba01ec03f811919ee06340a9805b021203e45f2804506da129c6f087091bc53aee2728caf07e247446ee830b1bb60fec1fc8de11bbe0594265907123ed139662491d51bba0c2c6ed84e507f2377c908814b07f6378400e8109005e0fe46ef840509d234e475d8ea30f461c4c37d870f21460184013802d15b22b7475e8b8d1d56117423090390bce33dc1408121023e0834804820e9d7b022c1d84ebb87f2377c030814b01f203fc5f28b8d01160ec437b8f62876306640308f470e0602cc1d8909c89d305bc08191f689cb47546ee830b1bb61014624814b008e00dc02d8023005a00bc27290a309d201ec06e86d10dc21c343768ebd0afe34e48ec810301ea2e346ef8be523ba09b4106820f05ce3aea75ec027004600740168ad915ba48ac7c282ff066913a60a58047006e016c00e8ea30f461c4c2748f268f4705bc69c81710aff042409d916909663af47c044e982de482a272d1d51bba0c2c6ed8405189200b46f0924d0ad615fc10684e90af615ac25384050296011c01b805b004e00bc56c8add24aa0efc3bb87a30dba484c14080bf217a12cc2725213971a03ac06f9212a4ab009c21580bf171a10b46f191e71bbd13a6253814b008e00dc02d810900460374034836d0f521dc41df92511a7206645c680ff1bbe14e4274525380f60cd2928c07b23b2040c5c6842d1bbd15fe926857f0ad631248ea8ddd0616376c253814b008e00dc02d8027003a0bbc173820b21660c44383877b1e4e0efc06e842b1d4603040b68b8d01ce34e2926d1d51bba0c2c6ed84051892052c023813b006e016c016821105de0b9c85987071e4e493475b859d1f01493600e80dd1d4605b4905cd3901de038490951d5989200bc8e891d51bc2482c0f8524981d6377a905c4bd029600b41ce84a7248e42cc17782110ad60ef49058774a48f12f4380920b8f020f4a8ead1d1189210441858ddb23aa47f609d8023003a00b406e808702e205bc6e98f811a720c7411180e1241547561ce84110296011c01b805b005a1b4437087810e4647548fb84f90a6207740e98d38a3ab04ec0b88f81044e162c1ea51d187e60c2c6ed507d888a378a80cc7130f0a0f4a3d3d09507ad0c2e017907683e341dc6ed41638296011c02d8027081e102c6ef8ddb0af247445c6405b82c632bc0f88dd31bce016c2028411081637746f08ddb061631241959018861707c46e98de7046e36241198da9045a00b456c8add0615016e0f88dd31bce08dc6c482331b5208b40168ad915ba016c185d1d50615016e0f88dd3046636a4116802d044e00bc0f88dd3046e36246f390771bb631241198da902c632bc031858b0b3a377402d8de1097a1e9a02dc02f03e2374c11b8d891bce41dc6ed82331b5216746ee839d005a08b483e859b0b1641ac624805b15b22b748fe84f509de05bc2988d39249219840909246a49307c46e9805b023e491e67b832b03a147f60b18caf00ce018c08484b307ae1e2438b813ca2f305bc8ec507d805e07c46e982371b12379c83b8ddb189208cc6d48163195e0bbc17383111d6e190c324859d1bba40646f084dd09de15146f14309850242bc05f41f182c632bc031805f045a042401791791bba07c417782e71bce0c24624907d062a41dc6ed90191bc205c49158411096613e48fb853103ba492283ec3091892379c0f882ef22f237740b18caf005e19d491f8ddb203241f46f043099bce07c4173822d005a2b6456e8117061247f433092419b5247562cd8226a03312f403190b30e021e0492341d583aa406439042198896378a0f8cde723aa45e46ee8163195e019c116802d005e49346f084bd03e215ac92082271b5208bc6c490771bb60e749288c49094e0ef43ba878104320f5a928c169066949060b18caf1bba08b49268de1097a019c03181090b16) (ReplayFast.packedGroup 6 0x3adc6ef8f811bc2044465787911a7205340898cf701ce063c7a5924f039d3e06011801d02d610340434f4b9e96376c01d80ab022232bc3c88d39029a011c02d87230e4a1b848e083f11bc205ac8fb4f4b9d6e377c765c02f237e378a75dc403010d3ade6f3802f0156045408b87a30f2234e40778111195e0534023805b02123aec368870d1d6e04f46ee84b3239e37840b583169d7700bc01d80391bb641dc6c44eb7880a016c055811319ee044465787911a7200bc08a81170f463adc5c680ef004600b47a7922f1f023afc81c80f317c91e8e1f883f51bce1e8c6ee4eb7831e00d4077814d23d91e8e56c8add07f20ff46ed8ebb1bc11e460558117022a008c0178ad915ba059c3c88ddf0f4647dc8ec8b8d1d6e0fe41fe83f51bce376c6f08ddd1d77414c85186609d6f044c67b8111195e03d45f2808d006a0374023805b1ec61be46f186e102a237842a391a68f471e8c6f084111bcd1e8e3d18ddd080a379a3d1c0ab0f22377c3d18ddb0816379a3d1c39d022232bc25e81510212473c84a92168f2302ac0b38023003a040c043840f1bcd02ae0558de68e7310ac90e470980963d5a379c6f30f2a120a2bfcddf01de039469c81ad17c915f62538ddb1bc60ffc91081f5087a49245c644e9887a378a272c441017d11ce91a8de2877f2f9402282b59fb640e210cc3c70856110482c8b8c83e306645c68de3027f03fc8c5412781163d8a055cc490046049c055815302ae34e42728de08157049c0f880ab027e3624624803700b6008c00e82191bc210442728d39056a021c27a80dd01e603fc2598be51bbe0ecc3f58caf0232132c67b8ddd011e0fd47ed8f6287671c3438f81cf0a6213e215ac411021200b40b28171195e374c17b812b0e023d3c18e8dd91f0247f41118297056a03345f24219824e07c40558c4900b6042400e802f052a04b4383877b076613a421582191bb60fec8e08473077e37742b58ea30e72482c0b0816d1f0113a662480ab03e2049c017829522d60ece02d810901ba03fc8ef8dde852b129c6ed8de3081647a2093cc49015607c45c68127052a13a46f081570e120424096870700b615fc2be91f71bc2055c07380eb01be34e46ef83b317c91c2602d810907e2103c924836c8aff04240ab812d0e0e07c402d80dd0afb47046ed857d0b6d13a60f8805b0212008c00e802f0822414c6ed857f195e052c09687010e1a1c2404384f501ba12cc1b683f91bbe13a48b48d388e13052c02d816f0f4634e46ee83f3214115fe20881f100b60424011801d02ca021c06e857f06da0fcc8998ddc8aff046467b808d003a10440118165010e01940a981551a72374c274925101ea48ac6ef8be50966132c6ee839d21690a566248ad915ba0a540a5815702aa32bc6f08dd30e1242e214acb8d024e02ac624810900460074096829501ba039c07580df1a72377c5f2840f09d2021c6f083b382c2058c65787010e1a04248e74295971a049c0558109189207c409f8d8900b600bc1b683f1052a10ac1d983fb24450ece624813f1b1202ac5c68127052a10ac0f8810900b60db41f8812d0e021c340178de124460fc4084802f15b22b741f983f91bba377c85184e9217234e4657857f22d212cc915430b88560fc42b583b30792376a14ac1f10212016c1b683f1025a1c1c39686ef004600740178ad915ba02cc0088013011a022c67b8be50232048408f8caf0cc20a546f090a31bba0fd46ef80f9010e05c46e982f703f215ac2db42958212016c09691df052a377c0b1c4631bb9049e0f880ab027e3624624803700b60424011802f024e37840ab84a71bb6378c20583c7085610f46ef80eb07fa3c9c36e86e10e0e3d1c3c8812b01660bdc0458dd317ca427c69c85390905049e055813f1b1231246f18411005e2b6456e8127195e059427a84f91f3644cc26685310a8634e46ee90b91bbe054c82983f51bb610b439441278296104401b81091f3634e4073816302560bdc6e9817109f2049c2988f4a82c7011c208805b021200bc38087070e1a3c9c09387a31bba0fcc1fa8ddb237a377a093cf9b1a723b2c27a40ab827e362462480ab024e04a41858eb7171a064c67b8de30232048408f8caf02c63aec6f08f9b8a8e05bc27c4ebb82c6011c01b805b005a00bc56c8add094e48946ed843d0796377c2b5857d01d60ff433086dd0e56471c9204eb7804e008c07d80bf09ca378425382191bb5139620891788617049c01b805b0212009c0178d39031a066467b8b8d1bc6046475b8caf008e058c0fa8de123d2376c1858ddf07f23c9c392871322d212cc277853103a50c2e07f8445209a1fda0fac4a7244a112c6ed40ab827e362462480270616139465780ab1a7206340cc8cf7171a378c0fa8de11d6e3aec1fe83fb1bbe376c21e904a9d77052c023803700b63c9c392924f03a53ade06e80ef20ba11146ef41f59a72052c01b805b004e00bc8f48ddb1d6e377475d80bf00f607d2765c4b322d13aee1f9842b088a3e6c0778dde9d6f052c08481f50f4605c43878dd30e060bdc09741f5805e47a46ed814b23ee13e406e80ff0a62377c1fc92068157312418584e5195e04fc6c48de3015647dc0fa8ecb1bc107d60818ddf01ba052c023803700b604241fe8f270e0e04bc17b92188157312409f830b09ca32bc75b8b8d1bc6052c0238d89006e)) (q (ReplayFast.packedGroup 6 0x13ba04fcbfb07fa331c1f88ccd214601940308a85150613143308ccb1f36325c25a853720b22f1c04f8121191645bc921409f80a611a42f381eb013e00ca2bec3fd198e2a14541816b060d15e617280328adb4884274c43d199112e60f09066896b063c0cc8c8b17f633248fc8cc707f60fdc1fe8cc119863314233c3a3237d116e0b08f4288a71a747e043bf9de218aa1d9cf9d05ba3f72160c0e122550ae616085dd05710e962ff913c873f192c35743199d8619cc185c5d50d5d0c2612c82cf22720a4208ac11508a10ad622984570c0244c2151c5eb0ae10a7e321865306210a5607d8219812e02f20fac0b902c7097c053411b84ae1fd208ac609017a116a067c14b20e502ae23687fd2442106430d847080b70f1c91083a508d5005e05580850102005c2598219002e045465781111892046467b80ab010a00bc067805b09d248942708ddf0856378c0fa8b8d01d61bcc92140cf87ee046c6ee405b802e016c9198ddc80b7058c08a8caf0222312401b811919ee016c06783bf019e02ac0b18115195e0444624805b02120a541b6804907650a5608a8caf0222312408c8cf7031a06b469c40cf822a32bc2bf80171bca12d425c846317ca379c0178115195e046467b808f00ae02ac042801709660fbc0b18111189200dc0848adb15ae2b6456e8241048e09342cc8da91b12374c85c81df05ee198c09784670e021c1c6ed8f4f0d961cb4067839f238e0a8c14f83190ada439a00bc163022a32bc0888c49006e02ac042805b0212005c6ee811b1bce0904123824d056a36a46c48dd31bc2012417b8295025e1c1c3858f270f52138c6f285331bbe378c8c98b8d08c6037c5f242958156379c1208da90092005c6ee82b51bc2046c0b18115195e04446248037023233dc042805b005e15f414a92250dba2e342158f472485046e6f3802f022a32bc08e811b0f46377c03081630222312408c8cf7015601f402d8109004e0904123824d1b5236246e982f7056a3784274812f0e0e1bbc396902f238e09b4185924307f62e346ed844101810ad608a9133195d005e08a8caf01560204042802f15b22b7400b83f707e637846ed8de720a613d426690b8802f02ac1d9804b002e2f940b18115195e04446248037023233dc0558081010a016c0a281ad1bca34e40c68de3056a3c9c39281cf0a6214d42788de0856b34e4055807d004e03bc07383091bbd005e08a8caf023233dc04782b501c234e40d78dd9054215e40678017216d0ad608a8caf023233dc02581630222312401b805b056915e60258163022a32bc0888c49006e046467b80ab00fa016c013857907a60e746f38ddb048e09346c48dd308ce3c9c36f87070e5e473439c81931719119e055807d004e039406f84668af30454657811919ee023c02581630222312401b80ab00fa016c08480270f061e0436686d1073a039406f8ddb08cf377c2728b8c82c704546578111189202ac040808502ae37840a284f4822b04540558085096602040b1821989ea3782090c12120e907c6045821882c7045425d8de4822b07c42338de102a2042409e84671bc2054408a85791892044c0b18cf68af31c3c38180ab021213a409782f71e95058e0b18d39027615e45f281b10f0915e60ba80c70af11e1618e8dd889d302ac042802f094e48942748dda8af30e440e2446782c634e408a85511fb202aa184d18b1719086606f80b2822b377c08a814f03e3374c0f880aa822b0c2401782191892045408b87a3022633dc02380ab00fa016c084802715b22b743c28ddb027a1c4c38686fb1e4e470c2bc9039007237745c680bd017e2f946c4846908ce1134765c2810bcd1e16184804700b604243c89176861302ac18483b3876636a2184c10915ba03945f280eb171a2b6410c8c49027a1c4c3c287150e5e02ac03e8027017a09b4040805b1bc648d46ed84731bba11a41848d89205e0bbc09c4473873a485a10cc0470156016c01782190e5a11cc3c88ddb1bce0904123824d1b5236246e981df05ee07e42b5923e88e703ac5c682190e5a3b2c2398da89d9702ac7658f4b9b12091c6f34ecb815601f402d80270e7207c46e9473985ee40bc13680bc88e702ac1d9c2411bcd07c61268de682c7011c02d802f029a058c67b8121023e044c624803703e2377c07787a3210d086638987ea83e3058c67b8113189204248b4814d004e07c43898785006e011c0558081010a016c017847317ca038410c8f271bb60fec1d98de088e7118c6ee8ecb1bb60fcc39c4163821245a438987850e222f942398ddf02c6018439c8ecb1bb53ade22380be8e73480c6f2416388e6377c023814d021245a4389871117ca016c7658ddb00763c9c1f9816288e7011c0a6810922d21c4c239870f1e8e02ac042805b005e03bc6f187911bb647a45c68739078d1e4601d83f91e4d11ce055807d00b6009c017818d031e31245c68de3022a045c23980bf1bb6111401d8ddf01de1e8c79340ab8f2234e4055811319ee3adc6f0816b1f023d2c5f28111195e1c4425984f49d6f1e4469c8f4b17ca038475b8ddf01560444657814d022633dc023805b005e378c8df8ddb00760fec15a4f818f2234e47a58be501c23adc6ef80ab022232bc0a6804700b60424200840d080e37746f08ddb239e47043894f4b9d6e377c07c8f4b171a41f49024f4b8156) (ReplayFast.packedGroup 6 0x16ee24a85baa4cf06141a852658c4611c28edc48723b5498e1c290da8b771a142dd47358e6a1c921a1ce890f56125c0bb8342a4c3126c738854521ed497e02880530b5149762f2828e8dbf1b7c0fc525b882e10ba92cc67508a5495e48c8a090fb3086c3ec525588fa039c31592518b8610ba927cf51039d49368cb8628a42315749084ec59d8a04da287c4230a1d492e2118f1ca49319ac2f791dd19e1491e33586f519e11f6e0698106895312a43cec79d0fb5490601883c321ad0d0e28285cb06853cc63118f30a473005c0c6819919ee2e34919c097031548be0bb91e2a45b35540cc8c5ca453188c235473f8e7e18aa913c1210315489604180810b6d488e88684a11d15434e8698626a43334048b88c56a427082c7f6802b21b145de12c919322ee379c14652118d021fba85cc2e52171186630c86870b4942e612d90b8a40f010401e828a8b0b425c9038584a4170e9c9034fed9cb23fb4903c40b078d115e20c8456a00719d480152038c7a1f2213cc0af0bfa09e2625c0fd01812e3e6258cf903262e3a8fecc63174a06646ae51ed833e35728f4c16920bd479e0ca8cdaa3cb09741718ef4a213098c1a84effa2123bfc77a4e738cea39ca226c3550bba179435f86510a2510e621c844d0bcd478e24b91e088631bd43c6843096af066c0ce8b56a3c3105c28251df813602fa8eed0d30c51476e20c8f1ca3b303f406251d58b9e176c228430b86163bd2739c6010b0639cc2c251d1840600ca8e5d1cb1a71473e86b90f3078d473666c819716dd472e5c6818f19ed470e1fe8fdea37b014c1f58032a36f176c2894edf9dbe14128d4c0ff04314696869900ea32f1e4c3ef51938522481415c518b892e14128bbc291240a402a8b7c04f009a070a89ed2210b0644c62029116a25716d42c25117a23616d42c150f3a1ae0214205820d0b0943be34984970fd9436e06d81c09ce7080c73950d78b12446c1064f1d8c463c723fdc263070a0d522e6c4170b9a1f2440687b10ff53e7e7b784990a5a3e7c40847a3812e030a28dc51b0f45411617190d7022639e48228310a1af0b8c868820f010209148d2475384ae0b8410d8325054a1d0c3a950c98c86435a7dcc25b1f71430e06a846ca17f17cc3328572a17b10742874f018cbe0b9c78085128a1b143428784a3085200ca250c4a1084e142a85cc1ff03d942d612e828c8e83086c3a08ed2a16709342db50ab84a63dfa851c49b1d254286348861704ae0dd43e487630f620d1c31f8504a13f00a412d90d8a13b02bc1b18b808133030c04c90f28f8717ac3e18ed29f4f3e9c775500da1923cdc806509985be0d5c86d4fef88223fba80ec5652039062634e8188998317b466050018c02400275ec1531d79424e0b491e2a10f17448cb50298c0a40a235dc52b0d753e260298f889bbb19fc6ee4c8b8cea322a4dac07b20bd26b64d689b4a0fb17448db414180ea050283ac159217d41ce1269098a0e31a0c86141d1806e0742661c2e1198541ae30791068f0b0fdc3c2445b809e116a834c1552399419e0729038a0cb03a48e5505981ca3d8a82ac151239d414e07291dc8edf08bc3b7504b82a6427281dc151216540be20890688de7091c379443f881e10fa816c24720d507d620f81f4a01309148f24ff9848e41927e5c40b23c13f26120922e9f83108c2854fa98ba246a23b5c18f0ed53e7606f90549f03090c8164f4b81ca40ea5e9c0f117a51fae0a587ea8fcf19ec3f342ad847a0ab23e6c6950f993d0e04a91da9de3059c82f4ecf87fe44c275cc40922b13a4634390929cb319d47e54de783c23b3a6f2c0411d71377e31180db058537761b990ef0d71330e12a8373067d33067d491068af30b9c2bc4c978332313a645c20b1f96112c88b4bfb901a202c3524be582ee140a5acce850d792d060bb87f48b7316e42df905095bb104427c4adb8492396256cc24304192a1612585b68f1f05a43c747a981fe03123d1c6050d5d1e3e5a083068f0b12dc1e94783841a3fe410747498026032a15bc265056e028239cc5d308e11c9e311846e8de7160410846f182ba1b822bec1330272009c8fb8205017912d607e821887631e3c24141278bba179423a409f813e33041fd8cc707f233142a783b116b212d404f8cc107f6331c03283f109f205bc64b8ec70e3e3d3c04f8cc107e6330c1fc8cc500c2118c0938bc6802b005437843b1813e33041fc8cc5076215f464544b58762322c04f8cc107f6331c1fc8cc50de605bc64b84b516b215f666484e981fe111482e43b1813e330427483b117f60fec66383f1234d13a604f8cc107f6331c1fc84e919890ec604f8cc107f6331c1fc8cc509d2027c66083f9198a0fc466483b1211e2d621d8c09f19821c9c64b810d00ca0fcc66183f9198a018404683b10dee15f2393c09f19820fec663816f0de7027c66083fb198e0fc427c44e98a86332204fc09f19860fd466283f7198e153c27446ef8b9e177414646df8e5e1c9a2bfc7490e4913a604f8cc3199a0fd466283f7198e0fc42748cc91f92479a274c09f19860fd42748cc48afb118c7b18bc68adb092c74840a3814a028c2f344e5820a092c16c44c58206124204fc56d013d112607f84e4813f48841d183f1013e47a4664409f88560e8c1f88cc507fa331c66690532146010c5ac8cc9086e11242be809f0a8a)))) (q (q (q (ReplayFast.packedGroup 6 0x3f1a853c10d02a6429a7e3cfc70cea283c4f88fbf100e1ffc3d592a5139248bc7e38a0f13e219d47df8807254a272424b86751f7e201434786630c920b849728feb0d0a28845008ffd25994a963e9888d1116192c3218ff106f60d3488f834f12ce1774134817d00663b4c51083e922393f1e9ba86730cc619243648ed90ffe3a24824937302ea06144b387cd139119d633a8fc713820b849b3866326ea287433f8373254a23527e3c6750c963f1c8788a069f8f19d47f8895b13d64d9c331864b0c860dec761834f0bba05d47e388111e2a1afc50e53798cfe16e29bbc66325914dd632193549dab05d476a5373a49615247e05371880a091c2db52cda02643dc9669300a3c717b48624ed5a3c63b5476d46398c2e095c1ba83610c7244aa9b7c04b00924a8a878c37b21e14db676c936b8ffe395c78a536987ce1372949cedb0ffe4a4c9814f0f8bda3c3a9b3c6750ce6286a5acc52d16b21f929b2c47b0a7548562079214a6c7108c993527b87a249ea9b0c52b0cfa3c8a9afc0db1e3a3a3424583eea6bb19f473150dd8f7a43729adc2611e611a8629486a08fdb0b7433787eca6b305bc0438403081a11b29abc3e108d94d561c18ff4a6a700a4016818a9e83036c2118e8b07ce3a32117c22f1e814d4633081210a0e062a098c16702614d3e264846ca69b030c3d182691de94d2e2998df49e5f098c79753498c1a1632928d2510c4d3d7e85f8f5f1f7d4d1e20b87c8a53f197494f53458712443a895c667225547b60cc91eca4831804920414180da050283ac19120e93ffe34d8ffea4b3158c92c45778cd615da951c67b2545401e34b900699e319ac678500f8bee403a804c1e520114d0e7518087009a11b21d9c66907654cee198933aa68301f42db533f86b20d7447b489184ae224299ec7af0f6a1fbc40685c906894cee123830ca6730d5c496533783ce08aa99acf07045149560769254a66714947e053318a4e05dc802532f8a324cb6302907ea3a317fc8e8532b840a0a32994cf370f8d168e30d85a2a64f036c74653259e6e3da2991c371127143f687e8fbea6430e0c748531f8706486a7b4c2e11ed14c7612b833ea6031a2c9804ea18c763a8298dc47b0bde18aa98cc60f0c4d240e2f78902a60f14c43644f318d363cc297cc373259147160cd8c02a233471419a4c8b9916082c97c825f22320e549834f3985c21a5429484971e7135966b2819d17594c5e0ba9048a5fb1a5c97e531581b60dfc989c2cf0c46402a981c1db2605262e4c5817711554c4606d82bca59f0dfc967530f8c7614128f0c17723c14c061f684dca5ff095496945b985c20dcc2dc86a325fe4c02986cb971a8e063c67d530b84b20af2929c07d24a50a1634583e509a509f613e82850bcd4c262ae9079a0f23b4a254c55b076e12a2983c5791f15046e30b811aa60b0f4493d862aa6070dfc86d50f584ba43d226dc18509b617941a843eb89361a6c3458fff07d6134a2c2c6750b094c062dc8fa6a5ff1ffc2e28e890d714bf63119006a5f709cc0ce88969fff15947ff52f984163964225828aa5ef20443698fbea5eb0b841a352f1a5e23f0a979c12906c6318a978c6531fe94bbe1638ef2a5db01ec16c52eb85c60c5408990d0a5d33c0c24b85050b8e43ba973c1850a394b962ad8fdd1f7d4b8e1f383aca5c313e426c52df8d3a098c7984ed7859e3b5a96ec60722ed0fae1728f0107d63a2a7ffc49b1ffd4b6e20e8519251e4b66324850aa5af1e8c7304cc386ba330a8bbc2cf22ed4b561ae92d38c1e3772968c2551bb94b3e06d92ce81a701f40698f908b470fb42d150fda1fa3b4a967c62320260fb4746812708da106415f840f2121168e345849b09ba134c2d192cd82862b727a4c7cd1e923b4a952c361254a44aa2ddc3610b754b2e15c82411f214b263078cc09daf096476b52c782ea1fd279ccf391fee204c2e087eea58b45c409b82eb069d3dbe12082289d0b1f947428f6ea587028c0c54ff78d261adc4098ff710214b061f684d4a4070d7412a85f124053dfe28c8e708e7717ac163900f0e763dfa95fc2c715d1404604b9010a57b084c73a47cb83e6403c3e582fca51f181494752bb84264ae60f98363185d41461ba861704ae414295bc2c70c514ad63c38482a5671fbc3d784fea563036c3118f1d255f179415f51a5858e18448d28628a55b3a243e252ab8e3e074a954c5dd05214a9e1e183aca54b1ffc72b8e8921d54a8e30985909f8f3c0c3698fc723154a8612b8344a2570d8435250f3841a43cc895529f8c8e158c6f2830e8b0b47442c2527189361a6c26b81b524e2397a94ec18d18c14a6e020803f06294a660578b9ca52f0fb4345861b22394a5632986bea5271eac0ba91e2a523036c15c528f8a321aba7fbc7ef1e063fda946c52d0d414a2e30b8eeaa513183c2f68fa68fd31fa43ff528781b6070a05ac08b01be02d2942c40909f14a0e32484dc889b0e240c2844ca5031a2478b527f8832115293ec407079d3db67b6813ca44f028c9134b61833e2d828ded1bd2239401e30380b1200d49ee23b846ca4f31a247e752778bfe16228e8c043008216222c2d1d10b0948be4ee922f11bd49d63a7880aa4e7026c06152719e0249be2ef86608b770b8433385baa407480c1a24f0185ca3c02936c1770a0949ae2bc8660a4d3199c34784952421) (ReplayFast.packedGroup 6 0x194c1d09101142d0e8619282f5142a19a40d0891d06ca17ec1b7887110da19fc1bb895704c6377c772823d1cb64b3c307910313ee14b48878a028697109c1d6432586de21c443683252216280a195c4990a5a4d72192c2f5142a068448e8e6f100e1ef43e985fb06de0c9431b849913ee0cac50b837712ae098c96780db1bbe3b945098217058a184c98285908657126498f89f6864b0b7417a8a15034224744688e6f100a19a43478feb14260c9433f9321142d0c9634781a1123a39bc402866905ba3fac50987ff0f5617ec1b783b30b8e3a442828a1702ea0ddc3fd895685eb1b0c50b82f506ee255a17ac36f223e068448e887110da098c7f28f8d1e3e263c32582eb03020614468803306c60bd44ea8099015e14745d242f591a2263c0d0891d2482279c81092bd142106868b08a1503421b0c50b8377236d06868018a1122c2285433886031f6a263c12e869d10e221b4437886b064a1b0c50b82dd06560cb4348867f0c1e3bb440a881310221f4c3de875106960bd491491e513aa17bc0d082c5071e0b3c315911f069a255c23c847d05d61b4480e87811426086c7f592a3064e0e842609216834348a41928fb5131e0d2c1799161142a1b0c50b867f1dda204438d832911a2097473d80a923e206821a5c34b245305d4735434ba0062844301825d0d3a21c4436922905aa0e3c88f834d05d6407450982cf04460d2c4ab5229a2c2285419286c3142e19fc77688110e360ca4468825d1cf602a40d191f1838e45de1bd839a864b458450a825d06f60d440ba834d05d60b6c88f9003142219c43018fb5131e1a74438886d0d86285c33f8eed102620443a8832523ca45dc4ab821b203a284a8f2d28f13ce280c33792e8a04304dc8b89020a2c323448b08a171f6a263c1b386690d4a1ffc72b8f15236f4c544ab51619f6a263c16e83670cd21a3c438886d268a280c352880522021a2434389f722aa284a801d003142e3ed44c7866d04ba0b7433f8e8f06f6280c1a88175262a255c78a881125d2279a801c37d25e13f1e12e837b06993efe8f282e3200647a47c54fb586f63ef2354c097006518fe31f863706ea1d9c40746818d02157417086a90926126450184230a2605d4367c6cf0d451aa6170868f0dca1aa27d9ca1709c228027cfc1bf013a070a189c473008200fc1894f878912458279cc47305c64a6c7c3478f88e60c3c3c783149e27080c382cde50b524dc42d246cf9e6e0d121a1c3610685016638286cf00b204aa117c049045d3be68db86be9db73cdc7b94e938c224ada6edc1e304d533c61ca830c9983186c1f69301036611d2444d22d173d213e1bb8f1290671eac7d947e3882e3e7a3e2c3e708d51e4e324864309a519d630484508ce705dc2948ef88cc709543e3464584e2376a2d1c36111a1163e1b9893e8ae3125c1db84ae88e73f1c239860f0ae219fc33a867313de4bdc77545719f8e11cc1bb8373254a251a239c47310663f1c2b8895306ee163c9bb8fc68ae320cc239858f1f8e198c96483731fe226da239cfc70c1e19d42c786490f2610747df87ff1cae144c749864508e619f4775818506e626f2239c6451f8e183c33a858f0c921e4c7df88070f7a1f4c37a8e93085617cc33189f70b46284c77985710c4e1f9c07884731f6a47c2322cf391f8e14ac33a858f0c921e4c20e8fbf0ffe3a2428986470c8a06143e289b1118e18e44a6908b198624423e2c6490f26107428981851f8e183c33a858f1f7e201c74985f30cc6168c9aa87e319811e4e3c98fc70d6219cc98347938cea163c7df88070dea1f142598fc719e21e4a3f1c37313891f162c786750f8a48bc76d47c58b1e3f1c34886750cc619244e8867d092a108c289818525ca0b844d147938cc62754426884f25920dbc1b9910f2519163e79c88331f8e19cc5069367142a19cc3248e9313b619d42c7877fa48e20522c7ce9313b6183c44388890b1e27fc33e8eeb06de443c4e3837526e625922c7c4230c1e17ac9308cf12492287c3e2877f0cf63c343c987e30b1e1f9c313829907a211dc9148964a6cf19d433985eb106628347e386490a6214ac4ff90490b46061450f89c726aa20541b98f0ca6ab183c32486430fa61ef43f3862707a211dc26e92f9836611b2966c4e113fd4a4e1ba894c9e733f1c35886730d9219cc4198f39141a3f1c307867525ee3c647e34f399e723f1a946c9b12146268a79cc60f0cea19cc3248f19102a204437a86d31d263efc9aa48339f8e20cc33984f29cc719fc79c4d658cfa4a32419cfc70cea19cc33192cd1aca20cc952936d128d20ce6b284970cc619cc33a8fc7259a192c33f92f906de0ddc9498419090e476c419893f10623b0c1a78e63223e1774134817d0a5a11ac01983e712994a4e9b3893f2526268a9b3cff1069e3b544a152f99f8e4ddc6b2c6630ce619d47e392cd0c96271c307867f1fe225941bb8d6513b61064243888711120dec761834f223e1774134817502fa00cc2358b5907ce27fa6b2c4fb08560dec0ed88dd0a463ef470980991ac94b36348855b259a4be44f784970c1e19fc1b982e10fde1b9440987c50d7a14b44ff8ffd26ab33c44ed52cda5f21a442ad89ef143e125c33f82e10dca4c243e2896519e2476c4ed52a59fe2269a3a0c2c70e8148be92388069f8f19cc3218fc726aa28927e3c64326aa)) (q (ReplayFast.packedGroup 6 0xc3c56085651d362284511c5d70bc24c424b1c5650c8e20dc32e830f1d3607bc2eb85e1016208143ea90871dea4c444b4894106c222823eac0b10ac6159416282cf12ba25a42f989630fa928662b28e9b0bae17842b1856900de013441c820f059e0af24ccd15315411f568ee90be864b07cc55d40c9819215942b482970456158c3ea832504362b3c1bd89c321fa272a192c0c90aca27141bd8324924f2a0c1908acc864b15942b18a190bc219742b48ec31f862664493821306491f562b28569052e08ac2b180b10b5a2b5458a821b071e4afc49340c9906e19742b185650c8e032451180b1124e36842d6830f058e2b0457440c984ae0b842b28569052e08ac41b861504363b4c5648acf0f9e1f541c783910ebe1b645638aa1159a0d1c15580ed20ea023c064871e94470b842b285631432288c7b38edb263936862b185651432249c6d089989ecf15941b088da9eb30dc4594c9c50436250241bc65d0bc20e341a685d7072a3bcc15d83972322159456a8b0f15d22adc58a88850532250441b833906462a7c54881191dee025c59488a09e7f288410d89669e271e2c5484ef98ac6159c8ab4ef38aca15a48944ed79cde1fea75dd1f702652216442821b107139be0be81811ded299e5338ae49b534c8c4ba4da1a01e4ab484c45b3849616ca560c5630ad22b0267ecf5906ca0d7c4ba4cc18ba217841468ae90c8e19741878af5158a2c3c178826f11ed2b7e22083c892c71844306896294cf299c2538ade991301fc03e85b097f718343328ef2968304447c14ac18486083a50bc1192365285617982f71b411cee129873a9427237c4ce812913e12846073815303320732501c40d1e7d1ce62e7873880b7102c02d47db83b21f6a4fbc5cf241d27564ea884500a601342a7846c93cf187c20c847493ab14c4036807109f126f678e833f264d14362508e8b0a19263e1b38fe324ea0bf24abc04123fd24766448cdb035e33f2468c2e321e121c63018201213d21be027805309b921b67b88f6290d746648fc84d4851f0b3c147444d830a1134329865f1df11dfe0298eba8ebb494c1cd4751a51e192c1a647498c0e1aba3a0ce13175a067c63644a98cd612a239fc49b08463302353c2dd22a91a0603486e10f121be43a483d48c2707fc78942778c2a09da279c6170c250cee0cc8b9c854b1064932425f8bde1844163873f04f106861528a1503421b0c50b41a1834226f41b9833b14060a9450a825f251e0cec501825f083a0a9450a851925b1097e2798a170c1e0cec50181a1137a21c44368681123a1d0421186a704b6097c3fa81750ff11a9e19d8a0313aa23441528a150d02247430389e7034226f42798a170c1e1d043538359131e108c058869b2426179c508861b14261dfc78647418676280c1528a150c0e02c40d089bd04a2095c79889568d4f13cc50b81a11bba26f2340c4f3142e183c46881a1137a18b612a835d1bb913ce152862c867f10041f742a5834226f427982e10d0224742fd825511a20d8435387ff1d120a9419f4681a36e23440d089bd0c670d842f693250d4d16fe239869b0bbe10a493545a38d3649bc289433b8c66285c30781a1137a168c19d8b4111a10cee3198a17034226f42df85cb04aa0cec340891c8b4706844de85a304ae09544ab93151239168e0d089bd0c66168a38dc4971f611ae621280d708e918ce23c862d8d86285223cc1a1137a18b4319898f06b619a416f88d102ee2fec23c87b3034226f41a285bf0b96095c340850512ae285c24c927913ed18b648e88d1034226f40bb85fb06be095431687c68d0311e43d981a1137a141431d90a1236d18ce27988d1034226f41b0869f09f60e0c3198a111dae147c4ab83711c2518ce3328383034226f434a931f1fea27dc33c849905c24b922d9c5650ac616ca2d1d2d3142d13ce46884f30bf624748db81a1137a285c31c89e689e706844de85a3142e06844de837309e5171637a900e89e7285c0d089bd09e6171435c862d901a202c35344f3942e13cc3ff8e57220d184e3ae86130c66413a309ceeb0c5a1d72279c8d1034243344de447d86e641aa23cc1a1137a11e450a85a308f228542f690e088f31b0c50b81a1137a0dcc3618a17102e41aa17ac67f21d50a961b781a1137a3a443618371142a255c98a891d04aa0d7c2f8836f243627dc0d089bd14261b0c50a86810cce279a13bc3711ed2086c7b382a483430bd4882847906f6263c17a8f1f12ae284c10d90ad045609dc0d0891d08fa36e2260c4730972088c11f830e88f30dec23c8a1105ea42b413b81a1123a0d3c1a8865305c61774890898f03e6366423ec36311a111e617a8f1f034221c4436837b069e0b8c856834f06a2192c32982eb0baa177413490d7223a0e8c01943b385d2099c1aa43a1841e0c3a17ac2f5030a280a17ac2f5142e13ec3618a1503422474468836906fa09dc28f8e1285eb13ec17a852d13ee0e8428e841910da21c40be818104ee068448e837b223e00cc7c2860f07ce33049938a1312ae094c3a043a189e6234413b81a1123a0dec18c898f06c6384a192c1f315810bd613b87c110223c0c0ba900513cd09de192898f1fe2255c0d0891d058e0dbc761826704a20b8c23982f5142a17ec468836906ee285c8808687142608ac10d86a71b52201c1ca873d061e07bc13b4325864a) (ReplayFast.packedGroup 6 0x298c1928ef923021c243758a650742056c19483251df2010c2b1856722b20f3403880830896462451c86dd00d23d1c3ca84831632290455d8ad11536066405981f11d2a296425e8a1715112aee0c7921c947300dc01c8035147228b2532cef3158d0db60c6836c943303745479189012a48d2384c32514c6158c2b38a190e12451c524436d821a0db250cc22d0aca15a457a8233044e2b52384ca6507422aec1928a631df2460450c83a101ce00d419285631d9e1c245904a1987420c940cc818f14ee286454f4ad194e2417c54d4a6587420c945318ef923051bae5328324816f1bac05b4acf846a08e4562916515e928e651a916514712506027894094c7298c59847cb8cda1f2a2bfc57f05992b2607680e7146d2a2e0ad814d15152b1e025804915a12aee0ad8a9982b22bca547c0ef235911262eb85df08d50e865318b31151e11245318325072e0e6432380430bc219742b185d10ad2159c54c914722b245cc148808507412a6632e864706222ae48d88a9914ed2ae62f085630ba215a4109873705212a665878ae90bc217441468ac51e8609bc524819f11251126531844914b9298e5318324951f0c942b38563247e2ada543c42b07992956555866515420c8c53c4a45849a3afa39bc5690ace013404a80330cb619740d681a902451bf639b86fc8de30fdc378444988920c945228a5494cb158c7674a55818e177c2eb8a5508de101c8ac4a558bc2177c05380430c9e15942b480530ffa3ae47404a45818e0c942eb85df08e2158c2b3840715bd112606383250bae177c52a8a65148a025c224847095070e4435f4a75965a2c742618a8c948b031c19285d70bbe159454181a708ea1ff42598a75148a2a343f5808b01be1c4c37d8f629507031c19285d70bbe3be42384a7f951e29fc25b84bb150d29fe58d84c31515299606383250bae177c53284708d53013c08c86a894cb3be45584a638ac6159c91f4a55864a28660898a18949f175c2384a19a2b2020c09949c3809a3fca4aec16b081a13da4a0c1111ded24e622287a8924f03ec05e80272151221632386ae91070134493433f8aca159c19f483d881a469a41bc4450a391f56088803f009e3bdc2eb85df012a11c23e1c5d70bc215942b481ab03520afc11546a98ad2159c01e86a88ccb08f41578f04866f19743238311208d0cb61f885b315dd0c968c88b1685870b0c4b182be862703840768a50819315942b4832d066e03241928acd044e0c4c03b887b0fa90c9619682970cca295450c8cfc81930cdc196866514aa03241b788370bae178432e821706460c6c161832514fe06cc1aa43378cca295450c80c9106e0cdc56787c306362bb23e1ca551432199419b883701922b3c56689630bae0cb42f0836f057e0dbc1cd8aed035a0c74541432d8ad229542b18665042603242b2822b107a2ae43e1833706e20cb46d4483d8ad229542b186650426032441b831b157624e42b2888501920dbc2f0865d1eb2086c1aa88831cdd1f0e2b28569045629542b18665042603241b788370bc219745648ab9063a29ec02787c306aa1e2c7378a6505ee20f23e1cda912ba07cc47f466594aa03241b788370cba15942b48fc3262a08ac6d489c312822ca4564831d14f61f0c3328ab905e22b324e1c0c9262a0dc44b3495d93860dc44ae47d581920dbc52a87d5106e2a644ba4939865a24e23eac5d70bc2159474d904705751f0e56380c906de20dc14e8a4f035a0e6a332c1ef143203242b1856515821f541b889cb138a270c33287c294ab15948c78837019215942b48a6304562952531c0c906de20dc2eb85e10cba15943238a6305763a6c1874a6381920dbc41b82cf14c52a6657a9151063a3c4a192c8ff0ac6270c41b856904260c944ba4a638bae178432e8647253e0c3c56082ba943302c406488370ac6159450c85ad253e29568cd8af4943315a405885630426032441b85650b5a2bd418d8ad51982258e2b28569047a089a43dc96300a221ea4ccc999154921ee2eb85e1070a21ec4b1c65d1dad249e01f85690ace02740898032865b25740f988e6862715942b48241044d0326064896315f220dc57689270bc219741968ef5062639a47374313906e0c4c32e8fab12710c4e32e85e11dea2bb449383131cdd0cb641b8aed124e193c2eb865b0bc219742b2864714322a0c1968313061e0c4474d8111036a06bc0dc8ef71532168c5548a5514c602240ac80e1057a032c4a089551e9e05dc38f81cc865b0cb41bf893894c719742b185690c8e0c4c18783111f022d0250cc83715da15942b48321159a089c1208b0e865b15942b4832d159a0dfc115432d906e2bb419682ef0ac615a41908a831b422864040815f0422298a6d0c2ef106e2bb40888a6322be2c3a50cc1b5035e06e454c8aa914aa03848dd8f4f0e3e073409a8a5e924f013c028892692c7258c064865d143236847d588e1133e25d41b088ac91c323841b3835913952386470835b116536864b4893906ce228267ec65d159e3eac473889f06c624e2567ccfd13964ce44cf4a19906e158c2b285690162084c2d68b15071e33024b1c0c9106e1974323830f1432159432388370cba0c3c74d896315822b3c6d0835d1446239a6d0c8370cba0c4c2f08da1128239bc77a4da18c8e20dc32e830f1582159474d8a22959f258c32388370cba))) (q (q (ReplayFast.packedGroup 6 0x17ec35187ff0f56201434886a108f2125c3f793030b8e05d48c540558036215c33383810cfe00742dc88471fe220ec16e837904c617ec35188090e3a0d540ba88210252263c0d281f3015e21dc42685630c024b7c43386a123b611e200ec01b06ca0d7c41d8ff1108d006e00d801d00aa20a200ec01b071600f4020885110560964304828e8037221c1c5856f109a006c41d81f3003620ec00e855986c6208200ec857007e01042ac8c2e80370e0401f801d003601047f8932f10420c34423818b10ce0d741c6837302ee34121c5c381007e010444388570afe0edc02a88290be63fc4423830d06e60e2c322c35d10410e2e01e80410086366c7068b9f071619122f9c83b0daa20822bfc8870adf015c43b4559825220822aac73f1cc1154e31b8f228a03156c7a944f183e6427225fc2731b190d061a0850087030e044454451969630740c78c0a8893056462a43878d12410a1c0c38710ae211c34a82e107021b0c93c888710be199c8f18495100a4844748887e870f0e1c44543d38be617ec4134059859e481a02bc67123a1015612c86070ed9002e2bf81d280130154006800b0012001c02b82f9033e016487643cd82fa0bac3fd433d85360b32192ced12016088a0ead02508e60c1a0e8c2f718cd02ce3419308812702440598a7901262a24078839914f9024e0e88091016629e4049864f0cb6197432381d509d2111480f80b10b461482189c5d1110907560598a8c83a302440598a790126003c1d785df0ba2155454480e5149648142a68450816702cc0e885550126074419287a9088a3d0c0ea8312864b0cf40e8832507422cc2192c0b3067a0c940e8809301ba0c4c2e885e1051a00f432e8647079a0c4455c43cda40a059c242857c867b02c40e880930cb613a422290490a410c961cb80b286272b9c0718a5a83a307440eac399016507460e880b3012600f439b81d483bf3e2423541d1812602cc0e881df0226037401380bd016217442ef800f075e02fc228854d0c9e196c32e86470b46147a0efc1670cba158c2b48647015a04d40ea8f81061d0746059809303a202b41c981d5a34229440728ae283a34594059809301ba178401383930fed02ce04880b303a22ab407280f1149a2a8c0db8a5483a3024c059809109d22ac2059c093012202cc0e880ad149a038c0ef41d1816602440498027027e2ac2059c0910126196c32e85630ad22ab407280f1149a2a8c33280ad1f02048c05980910cca2a8432e8647061e0c8c1c58aaa8167453c4cc40ad807a15a42b389c28127024c07481d103aa458c19f831315c229f40748ae5097a003c1ce80df14a202b444180b3152902b6074800f075e299c45d80ad23ad0c4e0ea83a10122468a0eac1d50125074604981d103ab03ac0488aad01d20e6457141d18626024c07480df14a2118c0ea816f081a0744327865b09ba13c2189c39903ab024c0748091154602440ea41d1812602440e883130aa2150c558431381d602442a98aac83a3193c32d84d70126074407480910aaa077e55181d587422ada0e8c449012603ac048833f03b62ab2049c093147e024451981d11456038c0ea41d1812228cc23181de812728bc0e88a2d0216291c261800f073a024a0e8ca2f03a2130c52341df948203c40eac399146d07460e88a4101e228dc0488399146507460ea8a2b01c6074451b41d5801e0e745178883146202ce08780928123039c0598091231207461d08a4882f31e9c3f54091816603bc2b185650ad200f47c08091151e2b0c02680950cca2c045698b2702f2077c54d81d5128206e45388b1105f2074418d8af120e62c920efc5690ac63e04561913f14e21dbc13684b483ab03bc04880b3164e2a3c026803d012a3bdc06e865b0cba048c125803d0c9e196c2b28567089248f4751816b09ad05e607780910ad202cc2b18f8115862a3c3328ad3009a00f404a8ef702120174396870702f22a24191832116220e2c5784179960200f4354894114be29c417c812a81270174030831281230384059809107422972048c09109d20134354803d012a3bdc08481d515190246192804d007a025477b8109016619941d085690ac63e0402b805d00c2017c007803b0c9e175c2ac846316662c845488ad5153e2b14514839d128206e40ef8a770d7e2c540c680c90d661ad41e6812b0e021c1c3c087190d961cb41e9809301223a748e384bf0a5a1f242b78179067a1b9a1e6ca770ad2158c7c08ac505f22c3a1d0c40f0b650c9604a804d007a3bdc084813f03a90c4e80c813c83ab04ec02e8061001e118c53a8b1d027a0e7480c40b381da03bc1898ac915c6025409f8ae680c70fd4793400f864a3ae419285630ace48fc00740138ac615a48be8f8114e5003e059800f00c6017c1168709064a298c77c83a10ac615a48c18a77002645b410782ef04da2c3c0cd83cd03aa29221e6c709001e004c2b185691f023bcc8be40b3801e1c248b280139de629ca007cb2b064a298c77c83a114320e843ca8709064a298c77c91810dd629940ad85630ace28e401b86dd00d23d1c3818789079a0c945318ef90dd60e8429c8b190856112c52081990166003c009904b09c20f4a51cc3a10f2a14e4384832514c63be48c086eb14ca056c19485630ace45fc8a38169079a2b4451c8a4108561b747a38aba8f2b0c942b18567150e) (ReplayFast.packedGroup 6 0x287441f8517104a04a417786c30d2e19c42ff81a108f62a848108aab06c63a3c4954ab99e0e088a558cc410722305a555c0c908461f6c2f3861b1e7e4cd461f4aa184a20974131892b12ce0d8c12f4825830a1b0c4128a18952b2a5454dc6c311bd2a562b58519107e0bbc36180c90d2e04a454a8e8f120a43c4325865305d23b1495d4a959d1e2a52151d0d305452a5641f86d5151f1b0c495483f8d86234441f8574951b18143038a8d0f521ab470e4a8d8d5a2e92544c0831fa9198e0ba86628bf317e48718ee0950f41044c9866f13d51dae138876a94fb102c1d383ca94eb36a41b98377125d29ce1248245051529c618782e504450f1e22083c694cf03fc140809b1d6d015e0a884e71eb6015a532c53f031e496a2e0c5c30b824aca531ca590a523eb252dc16b243d1fb608784bb027917d61ba85f48d7b090c18745c78cfe29643d985290d22125c27f85c30b8e1af43f6881094b314a440b87c094ab0b840bb834694a322644549099115d293620784909497166c74d4a4783b2075c0434a418d264d1a51fc41b075928e606180c5004e405251bc6010d3a179c7588269248200ca501c035007200ec01b8c39168a112c619479d895a19bc3ce48bb8bda408c9b0479d892a1e7217ec5eb05f91d3601c803b006e30d42c08c728aeb0dec45642fd807200ec2ba427b85fa1d3413d44398c121a6c20e8515206222ea1e4c03103c610e41e4401b8036280a50bc01b142d21ee00d887a9463006c73745bf803616fa3bfc01b0efd143600d850c945f006c7a04a2d80364d62515c01b268528a600d91bc87d7006c1f54a1980363bfa4e1c01b1915266600d8e8a931f006c9384941803639ca45dc01b244522b600d910e9117006c780445b8036116a2bcc01b0af1221e00d8ada8adb006c2b648858036451243fc01b219d21e600d8e8090ef006c81a487380363e12433c01b1e69062600d818890bf006c7c1485780363a1a428c01b1e790d4e00d8352909b006c788484780363bf23fcc01b0ff120ee00d8ea89063006c757482b80363a8a019c01b0065021e00d80868fdf185c3f74829846208e46d9482784e609bc59b482184e609bc5c1458f86ee163a40dc01b081a3b72400c5ef24a91fee0cd923880c7012c031471b8d261c6a008c23500211bc602586f0845f00e411747ef8cfa2d623e5c5f70f951f6e34e8f2e85a70b4c3ed463f8c2e18fa3e4c4191f0d15c633585708257052c09546a1821a1a823d3c3f32489010e2128042801309d4004444d871211323cac49d25c51db62398fd288a711cc229430f88e60c3a18ac47306290c4623983108cef11cc33b475388e640b23a5c69524051d1612c91928e7f11cc822473788e64baa396c47321a11c6600d841104963d12384d0590a6e493a380c239229504ae085812a8dd70a0c25a406381de018a1bcc42d06f11b9e4ce8a131256237c95c8a1c8d730da41b288ac8d6b181475644ad8cde12b2359c06d00a6013c03886430c924b8219ec2310e960cf2351d1e30e8a4d82350c1951d6919067a684e68c63006c90a401184e2419400881f689fb125c33f860f06e643bc32090e71022203435e84fd068d186601a80df0da117360b592848ab301fc03e85b4870b036c31183851f2d13ce00d86230d160fb42d493270d7208847888f85028a1372258c67b141112ae334880088f3443490243d3881a42421bcc0e715750ca61fc8e3c83ab05ac0ea40d9853a0a6c6e3407997d22f8c14c8bf280ef00ac017818a80eb006c329865f10de4b8c019407388e60b9c18a405782a204f2021c26501b2029a020c4b10c6212aa01fc38d1f8500f600d804f1eb9007e07280cc80370104279801f06be006a00fc01b008200fc2798361007a206a00dc041003e13cc7b987ff1d12006c7b4883080830de4423403f8b9a00fc020830c803f0de442385cd00ae006c03a8073007e007c020804300ee01e423c83d31cb221e49038223061a0b141b8832921661864308855910e50f4e41483d309e60d7c23c86a10fc23a4a350c75f1ed10f4e27985cd0082010c2f4909707a50de61bc85cc8d0f2f6c14d8d36807b00f40208395051519162f284548bf70b1c85545cd80ae222c279861f107617b42e6801b106215bc42345cd907619a4347801b1e2e0e24940844d0cf21a1c42f886710fe20c424c855d05ba41e22bfc5ed0adf0dc480645598d061d4a279c4f3110d09de12b827689e71b0c02b888a83a307446fe82f918b107ce34985cc80af13cc0f9857f1076181c3b6825d108e015c1ac882080af11e427981f30c0e1db412e884706ea015c43b85eb240e0b142bf883b0c2e1fc4865876283e720a423c82c70afe20ec41484f30ade01cc00d807705b201040f985591b1115fe1bc857f08f2185c41488470c8a4b42279c4f3110d17ce17c82f7172d171616f90508b7314240c5457f807e0104678920683a30bc40e844f388f20ddc964866710ad11e600d88308717199c964438186ea095c2794379807e01041aac4731cf10a3e16e8500834b3c8c3a28ed880b320543de931880ab183c314401d8b8a201a00dc01b00b220a200dc01b10ae199c1c080410086007433f85b9108e3fc441d80550c96197c0d28867030a144c41085d3083a162442686d510ed069600d88570cce0e0433f801d0b72211c7f8883b05ba)) (q (ReplayFast.packedGroup 6 0x1340298a3721ae43cc21e874a946f01c4029804d0d3a09747569117087a11b221bc37b0cda0e94012851b0ce217fc2b18437108e2b4473e8fc30302197c01992a70786145c7b044378cda158c92090d7086e28dc01985dd03020d42012c3a50d8e0094747851c804b0dec012497f892e298a416d25712a51fce228819d0fe500962ff8671223e20b436391cf004a0e9450c851c905b0e9436392e68a370dec88f44fd832a065c5a1445196e6114217fca9b12fe20543de86c703420bfc86f88b485ff13f41d285ff15c62a6c4bf88150a36226456f88110ebe20b40ba85f110461ef43a186590ca6197432f82ff05ca0b9c4238ae71ff24c6402a8e9308ee0b1444f845506fe188c04d923107352b9e10488990f0625042258f770086177444f84b90b4a1f6446c44fd95c62a6c4bf88150a36226436381a10be2095434a82db11aa156c57288b5265e13f2572c7bd21bd25fe54d847d15c513f645f88cd0cd613f228dc64b15c607bc54d820b0a35230e29488c28a37235423e88150dea25fc28d8ae5116925fe23e881503422b9c45a932f119a25fc45f4ae78dea2b962bb88be8b83125c29485c11fed2b8e17188ae95bf0b8c56f88ae95c3050c0b94adf95be194c1b78ff495bf0dcc46f4adb8c0e1b2243dc14703750d2e0c5834b00651f6e43d87da95a717bc87d4ad1908e3ac20b6c16d020618c2564c2590ac6180c2f342f59d12395c170837305e92b0e30787e09577187480347e184aa0d7c6ee47d78d2611ec20b862b0fc23c0c75087d68037013400d4ab9880e4242555c3f524012a8614081e304192a5608783fd00ad2a3e0ab815b02ba306a532d0670dfe0f5251cc037230926ee225905c856316048048a7d0cc101460f082b100a2102c2c08de504fa211c8f5498781024bb248dc1ed006514ee27093610a5614ea3dfc4e126c214ac9b246838c46261a337c66b0cde2292312c0290c49089e34187be83d307a4113491797b234bc14d8d3e921f340c60982f719dd232e35888ff1195243604284909197243c48b48c5918a14b446548ff91fe14a4295890c91ff246c29389148f7f1efc47f4277858e09da4d9c9b30a4e26ea515d0c3145505ce0eb817293d303dc04349d99f3e062a3a5c4190c3611ba312c02705d910be3d887b50f1a1cf4406842f04f218943a5499185ba19fc7fb498d80a20904043498781b63e42380c1590e01140e3c68f030dae140a4bfc66b1cc5256629d87c0928b04843308faf031520b612a92f490432084416493d833e0674614490f8a5a243a246c48d0916021a473c8e70a5214ac4be48e7930e14b44bf48d78a5214ac1bd837f1356046c4a548c19322263429389848b07444c25fc4bf04de09d45ca44bf897e2e1a19dc33b16ea354c0cf8c1e86770cec0cd8582917319ac2b9488d86ee227a36dc6db0f8d20fe5d38c650332357a16cc07f010a0b62416cd9d04e22e82413c271174520964138bdd04e22cea3e5c0db227107ce1ae81f28f7f0ddc471468386e61a0a3cfc79f137e0dc44ac479f86e60ddc49e479b82ee3a123a7c17714c51b968f991f7031507ce12a85fd03e51a0e1b888e6861711cc171830a8bb311ec3df45c586b217122dfcd991be60bdc62d433b8676316a281c4170bde11ec5328502841f0b9410745ab83d6179a257c4270b7d0bee3c7847301020914183831084c70d8c47f40b38d8e16ac215837b04c61b0c0598ff11fd23ef40ba892b141e12bc17d8966816702cc361899c8b5702cc361899d06f619b488f86c31fe20b8c18c8ec31fd23ef42ec86ad0bca09a449589dd111a259c2f882c70c221cdc39f82090b5628849268ed28cdb0bac0be834e8b5700cc4a083c30b5619b42728489010e075c199839a8cdb11547a183e908dd15c623d835281670dec05944af834211ec4ee431f98ca0bdc6d142fb882e0d4a059d11f01660e9433886c70bfe0bbc13186c30d2e40dc28e92c5141e40f44f888df1426125c17d839507320c7c12e82cf20022ae414184af0ae23ab479f4583983e06745a64571982e06745a344af98b6313c18d8c3e863f0b7417790d712560ebc1b184af18b629ac6278797063e1b9217dc6c304c602cc50789f1092e0bbc50988df0ce240f444692c5074a1b1c28e9037223e17fc06482fb223e19c41d285ff0d2e15c217dc2dd05de435c49583af08960d8c2578c5b14d631245a587970f3e1b94138874f063e0bea2b8c25d1f8639ec32f82eb10a202e4857844b0066160c1d685178b2a44c2218c181006502ce3618a1d0a2e181c12e82ef04c61b0c34b866d141e40f416e843113e2125c2b88efb059e259c75680b3144115c62f5849705ba19b40f785711d5a28822b8c55b0d0643a2218c6c313ba1b0c1318a0f082e181c12e89f108621e6c50985708e77184431345178d86287454782dd05de1b0c46f8a1306c61f2a288c6931dbd0d4e2f8869304a61844163862b0fc23c0c98787d684c73a3c36189f10d86145c41f82ef06a61444131902125e6237a1a9c82d030a0d4a288c3a505de1cec288917125e6235c44f85f723491cee39d88df02520d8c0578c6314722e9239dc8b913b225141b1873a8a2f145c36188250a3220fc3568e8f13d2273c23d88c10192242c1b18a9504be3cc44a4425f84a6097a54ac25104c6097c4a448258a321b0c4ee8a950d86) (ReplayFast.packedGroup 6 0x157416e871a8beb39b42fa41f183e2415c7ce4e5987ce00ca1c0c5ed070135462f683bf21a934de6a88d370636359a0bcc3f502f129961fa8a649c7b023c3844e2b873a0fcc1eb4e0d8a6e073a6ffcf4304320712508c72114212d0e5a1846c81c303840e7470981de1c22517ca2f1cc10bb679982ec988f05f4623444982a611222dcc0a50b711fb60ad87ec9bfb17c47494619808a18626f7c14b2161368607d8da08587175c16148e782a6239a1e3c407078d106e20d92a687a7153c1e94a17809a285a3cac4210f2937b630890ca9bd303847b1433d80920cf26ebc5ef24a128a63458a28938711cc4e1498f88e6263a1f5c47307d5370e0e1916f023200ca6dbd199037936d624e84dc9aeb190c94142cd82de13e403880851459033607180cd1eaa0b32655c46d1ed6293e2ef8a4e8df7000c8b440b58fd61c3c3898f470df602d41638f9c98d30c7418d8caa97130a6c5c4491f88324754235411588320452393c623255e1c9a2b9d0d30ae5232e46588ff123d310e2c78c4306e22722621c58f12cd234e7768eef00a90aee2e785d50575231646280ef01da37b2462cd4301e235d2096c1530259230e6268c691eca310a1dcc8c311a60ee446448c3918a0ee44614ce59c52348c0c88d7e984f36d46728c2703223042672cdb5033633926dacc631aba063468542ff861a0bfc1884db39612064454e42ed897208ac172830e83d747d417681eb051936c625a8bd09873318c62b82f1187136be2f585f11241083e10782149b5b00a40f387f69b5339f47dd83509b47044c0c54da1a2d642a261dc411222e16b20e8c411100504a60e881291875333e1008588916f17b42f788b6980330046674d638af20c5258cc00f1eae2ffc1f98b18988f0604174803296df2dbc6b14c2d83ce088a600cc01188e0bc46164d9d833e2da25bac193032a2e925b9cb7516e5365e0c8818d18cd361e329812281b308e4794407981b201e46c38de896df2eac0cc8c6896933cdc866464596de19145a4819d18912dbe69c8b6f033e3062322c19903362e3220fc5d50c89029e20f80a69b230b8c9a64b7f9b222dfc5d2818f1a152dfe0c88d9696af2d5c5bf420f841e0c4251bd11f0cda28da107c20f06190b0e2f082c29b0f0a846d64ce5832a3392609c579062107a674d81e9061d301684284709803333c17c82f31b0d2dde88f803296c31b1427747f39802304c6eb44fd9846067c5bb44518fe6114427e8b6118092d5e5ab8ba90332319a5a8c19b033a2d426cdc24b13d1365e0ce8b6c9b2335745bd819719c9300e5af8199180502de05b8ec681b3036403c4d8f82b21b8a149c5d10bc20a4a6c6cb77032e33826c4c383037d34be2e885e1052134b66c08bb7033a38aa695c115017d340e62f818d1a0d32166c08e2b0336321267ec5d31fad33c62e792a897a333c45e88c2699e347f40ce819b16a52f468f68b7a96ff3584615819f16fd2e1e5c38bd099df48240e141e383c6084a667cd891ba60bdc6244cb3996637cc1918db099830a247654cb98ba64972629c1531e5130de61b8c5318be0bdc6ce4ca782ca482261bcc5305e60bc461b49038bda17c44814c539b26314c17c8df497c3012c024804517c1328e2088f2498eb3d842088c32969f00dc01d8035169d2cfe59f8c7497a32f445fb814f183532361168229160130066098c0094db15945364c8b8092011c6494b3f81da2cfa63acb3f01e203a45bb4c73848a0cd2194c3f50651316662c8dff199e0c846e14c5998b232e418d8ca898b30c741918db298ab0c741918db4989700dc01d8c74986b08e41188d2c978b011c5e24c338b6a16b41239276985311b421083ee97ff00ec0778bfe97f3011c5fc4b7581da2dd2310ce910c423e425b9cb7316e92e1e0a98b8696e703c45b94c13846a08e46098d9698033004609c22d226e2c02600c2371b1d2ffe1fc8f5697f3012c0248ca6978b01240228bc497e70e0c1cd4be98a6e14e46f74be784060c525f1c5d504c209643c14449951e11225eec08b20b12f460aa8153029632524f4c04d13d12eee1198d2a972b0814198830c9723090c124830c967f2cfc07380ef17212cfe5b780eb1a7d2cd64268e8c81bf2cfc06f80eb01ca2cd206fcb7701be2f6259fc0e701de038459f4b8782b205345fc4b83809a03cc0434b759e962f4c5f34835906a046c4474b4582a62d12050c26501420af2467cc53119e2ffa0f6c5d503d92dce0718bd896b711047e54b5980a60ffc0434b4d83d23a6c18a4b478d163a6a3b5cb5b19461dac64641cd82a607325a2c15702963272473c14d02b63002467c31d18d11dee14c829d17751c1e07f8490877314ac29388ce86db054c84d836d0e0e00343bd83b89183239c4604b438806132c27bc16509ed2d06202846a967714c434c86970d912cde0d68470965b160c1134b2988564882592c4b316352c762e885df08a92c6e83386ff0f4d2c5e5bc819719c50c0e23983030cc12c561418c4a962301240228bd096032c0458882311b6d2c466eb8b01846608e46d74af983c23b32579cd4f046634d2578c2f305f23642577c77f08223e921ecc4bd20aa42541ec4aed855e2b9e11e822295bf03cc7a1825b0fed26164b6898506ea24ca51bcfe700651d2e33885ff22623d8221bc583211900961d280250a3619c42ff843700de))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1454886843904320ad22e4c42301ae172430d85650d3648143db81752092192432f865108a23b14309878e8f6f046c4b2471d8fa2287a36dc37312d1198e1ac835d11e917264cc87f88b77070c8938f78871727fc5128965141a28c40bb87ee8347068436281a3034227241b0838b13c244ac3ff8e891ed2254498a93030cc624521c5c38b23b64c5498181750b9216ea13cc2550db609e22e4c68505c20d8480b87ff1d121f1c2e482551912242a2ddc361139e2414895825526510e2e1b090d50ffe3a247b48949188616ea17ac1190315068e0d082f503461c744d289ab07160ddc49d91db26063b544d0471d8c6a0cac4db41a38342076c27d8d7f134a19fc333838b1db20dbc1bb88070ffe202449d878d0f7a395c38e91db262a4c0c9438f23134223e40ba92090a5e0da405781a302921edc40092aa9aff18d46bf83691db2365c98a88fa9b2f19f43ff8e5718863bb26bfc6350cfa076c30785ed0d4a4a24403836f0f7a45bc6bf80db24960b0c23b862b058a1f2c2a48d969aff18d433e8c43251118f63f189a285eb0d846bf82f50ffd18ee33e89b08c6b199c4d345058c7618d431e8d930a093736063813b038917d64cd896506b217d26e0d3791ed22522288c499082e14426d9d1970c4d36963048cc108a90ec607283b120713666334832a915b061488888ac9b2f4d6c2864d938d2a4cf26c5c49923c1085e10b92909aff0d8486a4c898d1e199c24a8fdd225516c664485b11056103c2364d7993324122673c1bf0382449c6734d3186f639da60acc15032206546154c15982a066c6744d0f9a1e365c6b04cef86fe4a1a5aaca5f15511fc622584508beb0dd42fa87f0927b194c85d431f863e37ea442c65b0c9e221241fc83f127a2df40cd8b5499cf3d0c2284ccb99de0702442c65d110a168a5dbcdfb19960c846e04447976e111c99b824e81a33b440684ce581b61e7a667c21f057131c66828c5b03262e725d8cc71033e2ec2502cb97189e064c67d49bf940a05dc4df4cbba62a188c7dd82be883b1a6c2e985db083a477a473c8e7168a3092350c0371f9a1a8258ec00f075e2c7264ad2cd13dd23ae4758dd898ff34bc181828a969700dc01a8b4a91d72e746f98e7f18b623ac6cc4c6f8cba2b0418a45f3969617cc5c04ac992f613844c04259959209648a44c4199ce14cc6704829846a08e441491251b252f5e205898c962b2c54141802915b1299e025804517ad030606086470ba21abc36440c18182068247fc88b062122c67a881d28e0b025c6d146cfa3320c42301c603199d173e1cd8a73066912fe1108dde87030d6c1c043cf8cd20b7c36740c1897e1b241e780c116fe0ee42e740c1988231bc2e783b9184e46640608e6f210223041ac889a8b9f33947268435917e138446340c191fe0304996878b118239bc1ab889a818310d407f8a890e0e406c060840108ea009c2e7907f02690f3e62086c9097e22c438283cf14ce31fc1dc4a67988231bc7218d7f1c9a06747248c94879f1c146208c6f074a101c1e783cb1c924cb4302803100ee2f44357837b0772192c7e18899042609d46d248b1988231bc36484bf01fe453453382190e92420432588b11b16390c7268c959906129c45f48b18772230445883591a2e3f1c4d64c7f9c922f425dac15117692ede6608b8981fe2e243d44bb582ba32525d9cd4b193a0c846984b8582b2053465d4827970a367c4138de097133eec2234b7b993e2e246a64ab39b662aca533c113012e46a40c5837b1f7a45c2458cc7f1af1226e4d689b28e0b2ed45d9853516f502de07380b68a1722c44558357113512fe28784bf0a16299c62091a923d22f42285cc4114ce1b241d284bf0d36108c8d492db18de142c1ca86490cbe194435785cf121a1e3c38288991d3e37c41398bb694cf12fc36483950c0e1d243248a669b1735fc0cd8c82897f31043648423097e0e6c6c58dcd01b63a3496d84012121373696d8dcc9b171b243a486491f8112fe21186c9074a362c8d492db06fe06dc2508c6f0a16373472486490ca22f4435788df0b9e11d420083ef09221c145c584bf0a56231a724d05f22e24cb45444d8b8e92181c324838f14cd2e661b9889491c323844ba8361133d016602c87c0972703fc82e4b8b80fe4d025aecb9916ba0c845c54b85970a2e4c13a8d8a970b09cc1378b848547183415144bf897e42347274cd799ae0c8c6e74e45829e32726edc94709c22532486ca8924a6243419a4dcd85b2424263fc19b18fd36162038401075935ce2f3809b1bb50af611082bc91d30da4474435f86be2262451c35f06ca228a533c69b0a1631042ed8a672109357683e80971f5134ce3078e84895312542544d179f66278466ac4e113e131be7118d5d0a6a38a2620cc6f188214d429b8e4498df35e46bf85331ae5310672485391c99299e5338cfc83ff07fc3c746199e9e1862518c96506ea271a4e5c5e10cba28c477a496992d20dc44e54baf9a2e31bc0c98bae9807300c64f4bcb9c1237341908cd497130c846994b3997962ce259ec2350462361259ccb3d05320a7459c4b3d97122cf25e5c77b03262f065e08299053a2f2a5e0cbcf053633ca3bdc77b18820a6c5e048eb85ee09c44754caba69e32aa739c60121ad39be1bd81be9643003c1f98b209cdb177c4428e5e9cd30134029846c8e37) (ReplayFast.packedGroup 6 0xb6e012837b0a364b1410989f91cea277a131c1a504c60f7c21783a7073e12c416d898909630d8c295867d123212644198797095a2422217c42f074e069413183df073e262416dc67d0d22183c699863d02ea00941bd834f13260b6c82085c112f510be1d381a504c60f7c1cf842f26c2204c3cc84ad13c645d4699442f873e00941bd851b04264d8440a88130e7a1e64256842f083218143ed89eb121217ec4a3442fa6c2205437a860f085e12c43f18901201e275a258c919140e13c44e9439f89ca0e7c96d861308730d8c1ac88fa873f14c4277852b073e2b24712439f89ca1a5c29585f526c2188c9b1924b1022205c19f847717121d7c36b853b0a7e2e9c4d38909031e3f121c0c99b06d223ca13dc36111d1098e0d283df133a02cc131827b074e283c4e4850512550aa624c82df02ee12c213dc3a704f64b6c983427b89ca0e9c29882a909de335413d897511ee25e499f80af07022e8a13dc4e504f5098e99f82628703407c3d4903e84f740dc4ee89c913e224ac50980af267e095416f84ad0daa17f413d8797143a07bc74485ff0ce23ba42c4834524164c5a154c3a7087214c4277852519aa388a0d2c5a9055210641d3839f034a4bf41c085a50b7614c4460897d12da24cc4c281770c7e298a2ddc9f30b7618dc31d92930e9d16ee4d885c5129916960588f091cd6182c0ba89f30a523c644088f03200a277a1c0c41925fa0e0430785f50c790e0629580b11e1239ac30581751e32204c40887991e061f944f184ad131106961cf85a9074e069498a85a5070226022d2d36110223c0c2d2852b0cfa25c42e48673131116969b088110da614ac33e8fe30b9106961cf85a905520e9c0d28e6b02ea183c2d28d33131116a61d3839f0b5228044ce89c9141e27c49988e5d09590e7e15492db07bd0aa61d385bb0c2a0e7c98a862f0cc626041ac89f313a225342f782a88cc714c44d6863b135626842818f228c5f183c317863d92e21e6c4c4462f8c1e19f431785c50f36254a317c63d136d0e7e29893070c0e0dec28e839f1f8518562dd83a708463a3c1ef92fd0c2a260421192fd1d1e26c44a6867f0b8918562fa861392f61efc4bb45f58cfa4d844098799095a269c2e28946870326c44ff8381129917262fa89c68b7716a41d3853109de345c4ce89c906b22774298847b1c362a2409c8a1318c116a605983dfa60e0e9a0d2c3a70a624c54304869d04ba0dec7358ead069a05d433f8ee7034a147c1ef45a58cfa14ac35b88110da6204c3cc84ad1fc63a144f2442f8f46407c21744bf85360332212c4bf084915de296866312e514b61b1835906ce23f2281c8151022140c40b41a58a620694460897d0f5a3c8a1efc9fd109e253a0d2c6691fc606943ff85291cae0f7a282c2df04aa05dc1a28f3b22b510e621c86b906ce23da272c37b115912c66c9915a894306d41c68cc91bf20c846df448b92aa086c50543cd98ae35340cc8b9a875747340c8819d16c50e9e0d086c705e90cae5cb8c971a8d0bee0df878b08a10bd60d086c5026b06840d1813506f6076c8b7866d1d8609a413380330bca17842ee85d505c63f0c8828ff10d3a130417a868d08a60bec1d383ab0e6e11ac3c1848b0b690bd68b783e90b52169c23a846b0ca2035427283ad21060e6c1998e548443157430a8a40826b068c0d0832b044228940ed837b115a0bd44b081351cd605d45068e8513fd0bd617a8134871717c41638ded102904d64b2837b141a24a44ff852d0716261c3368ce7026a12d441f438b858e14b41bb8dea844308841c2432b83460e2c1c284a1079a0cac2828980865719a47f1832b0ffe395c78a894c879b068c1c284a106f622b44c489530cd20d9c258837725110e161bd8ee5070a0b441e644a183460dec4568a0f133a280424c8fe3100a19a434782dd242228821e6ce5b1f190e2e0d081a304420e2c1e643df93ea3c544a543cd940225344c0936b1fc508861bd81db22de0f3406d838524c608840c08dc307d22cd21c5c1a103b6068c17a84a10716184428283df25de24aa282c4ab06550e2e4b38d9912690bd61bd916f0c3615947848e6b1f860bd432982e90716311a250c37b115a17b450789531312183c1b3866906ee128225fc36706d223b2252d027202e2402250c67d1f4d10e64cf8363125910be06180c51e86009c03d887a884b260c1b189128843187415f43e385ae1d721efc99d0cd228921c5d11d07be0ea4771912105160b5454282230b490bd6902905d00f6332a161d28705ea436a105c5f104aa05dc6c58417015e10ba0f9c41703e60d7410542bd80ee129215ac0db0c460dfc6e182c30145068e0d086c703450aa60bb84172142082e31785048347068c4e381a10d8a068c0d0820b03b6289415491db01b60ad4291931506fe1ea41b985ba856b0aa421182b526be1524250426184c20af215ad36307d2014c1bf93031332098425f42a981b63c749258421084a076c1bf930326a6370a105c1a10346082c1c58a250a92143c0ba87b68417068c1c581a10346076c51282b51ef6259436d85c51336082c88681750235082e7bd8eed102a1d0c37a861704ae27bc4ed83e3018e481415482ab058a0b1c21c828b03de082c2bb8a1a8873086c49243e388da0f4438e42b58c3644bc73484230aca11ac06a83e3056a0fa42e48a24856b)) (q (ReplayFast.packedGroup 6 0x146c7358f1f06a228dc1a7885103c61774134849d14523b9c2d6824f148e0f046c2841e82c7153400d81ad072244440ec816303273f645164163803a006c292854d034214740d6878b0d921aac356839107320e5c0c98433087a058c1b18297057244940fa843911e60d74331858283eb2d3c50283df070233ac11c81f50ce620944138271008a038c0ae8b67173e46ec1fd8fda83eb08e421785f305ee05740748c0b18ba2efc8dd83fb0c31058e888814510be1a5c73d81f504b607ac0b18873225a28fa1b1c01b035a1e2c1c88399072e153429285730f2e2ebc5c7875d0bb20d8c2fe88e28bb319cc163892e8ae7153428e843d086611dc00e801b0a4a06b41c89111028a217c3c586c90d561ab434b8399072e31c41c08227090a291c88d85d903de44940f18b390bce256c30590410bee15ca2ecc5d914e9064e00d854d0a3a06b4152839100361e2c292854d0342064c3c783990c6e1e5a3c7cbaf0f3614cc3c7463799e233f459b44d983261e7c638401b87224444292854d0d92075c00e81c50a3a006c51b834f09b21274329820788c6137200dc54d03ae07641cb839122e614740e285250d921ab41cc82071fb2006c942927e840f00740d081c509aa118c10380db03261e5c5d7879b0a6618da3cdcc6b032a344a3cbc797044d081e73d828b083e3b3c1038b588f2f0d8c53a478f9a22065c5d5477b8c1e3bac408875f0ef60d6452a89888ef71f444e2426b84d6474a3aec35906ba19ca360c6c11c591d3e6748c2b032a358239ec0970d711c766a5815502b2309238dc3f91c811c0e1fb83fb1c711b6e1fd8e3e8dab00dc01d8c788d83321c0cd8d828b4b16946ad46b9a6a621dc0a2818a8d4f14d463e45fb8bf637ca331c66312e91a4e41f85f50a6e14cc5bc819f18491a3e29c819b190119f60238045178d19ce47b88f10a5223ba338cd531a0a063462d46638a5225ba2fac3670a7240fa0b1c1c5028a058c01941938bea0f7c2998d091746064c630463f8a622f541d88cdc82af18fc60e81571ab518fe0ad815318c118f66818d588c774a7468445a98736494c2d482188c6f17d446781951b3914b682e83e30f4513f62968b5109f915be6fa856f198916a62d48fc28c67308c17c8d268c5f37dc66383211b7918560c78ba28c2730240c88c1a8bfb17f425c8bc1032a1dea2fec5fd053a17fe5788c3105e231422fec5fd05e60bc45dc45fd979a06545de45fb997e0c846dc44d9804a0d441a7841f0ca6197c9428ecf09b117d66838c5f03262e822ecc5f304e233aa296cc5f0a5a35622e2cc23193635a43f58d710b8a1c3a2e4c19518311716381903a8b8317046c68191033a2da22e0cba11a0e063c6ac45bb99ba2f546aa8b1b1aad16ae0f08dac8b53402485a4425816210922d2cc6103322e8a2b7c3211b7514fe29f81910336303a29fcce1032a308a296c1991741149698f801c8a0b3054687427784ee266a278c5ad16ad0a866df8e1305422fba258c6af17a2192c04b834d031512b62b280a302424d4451485b90b55126667d8c4f031a351a0a0c139026e40940a044438a6a14cc6ac442f98c20bdc6cf442584ba181c6788cfd0bcd0f7e6868c6503262e9a1cfc19318c50e066248b8d032633da1b3cd591abe14cc6ad4345a69637da1a0c40109890b7e29585d926c10aa670f85391abd098e1b088ba834b0b1c6a8401d834a1b0c00e8981003a0694154899b0706098c7488ff50cf226544b8855d05c232244bd426387063a4413184e5070a0e0449a899511e6262486a8611058e094c10d85f9100e35444bb874308ee0a9c0638f7485530e0c98a8e911fea194c3288fc304ee24dc4cb89731e9205d4824898a84ef24d43198970803b0694154801d13fe0e0c7488ff5003a19e41a082771d223fd432186511fc6201c37a84250c9e098c298861f0d32108c8248fc102ea0b7c92589bd0a4a490422185ed0bce09441e788f9201e26ba1a0c3831d223fd400e867909ca09de7f1880513f627cc38d89de803b0e0c13183450a5a007413b853109de147c64a8e2284ef00742968ff50ca2190c74882630a62108c7e08277137a13bc2928c95248216b471342778a5a271c494896504ee287a00ecff50cf23a44131868f0cd23f8c40287ff0f3212b41a082631fc620143cc84ad1fea19e432886431d2214c42118fc106ce4c9c4de87fd006214947398909003a27aa1b3c5ed1fc620143cc84ad073e15bc4a34345868a0e0c74884e51fea19e41318a0d143e1a4c16e855d0f3a27ba1a2c3831d2213947fa867904c61a3c3348fe3100a1ffc3cc84ad0683278c4f684990aba4392154c1a507064c547fa86530ca23f0c17a82a913fe26c416f817502ee41242bf894a85bf3f8c3ff8e8913620b7c950894c85534c541c18e911fea194c7e182f50cf2098c1a282f506ce0b7c1548a0d12ca1264293817706e20d021b3c9b9138a271c3348fe3100a1a9c4db42a98cd23f8c15487ff1d123da44a9434587063fd43298fc30c9e19e43288e9104c6187c34c8423209205d41b386090bce09441cf82df068a1d844068799101612b47f189ee873f27142ae89c7134e1a3c16e879c86cf0e0c7fa865104c614c499942f586ce0d644e342db89723a5c799828b20220e6a131c1a10d820bd20d2c1a504c60f7c4c08a0112220d8c16d92ff1361) (ReplayFast.packedGroup 6 0x7f420f839b06fe06e425c8523095a2dcc09f8531003a12cc215844b017614144ab8247010e0fc416985768b3f08c461e457797c212b45b9813f0b7614fc61a85739fbe15be01b803b184114fe2e48cd8895b14fc31e441f80ea006c005804f003a05140a18017246607f41cd81b9083d127637083bb009201145ef4449889235c41fd8d6888930ff41fc8d6a885f0ff438d41fd871a494c19a81c1048a025456f923503e904fe2248a8f0e39027e0fe8086802f002c0278075003a050c00d878b08a206d42e7885707c2006c005878b25f21142005c0750a4a1b242a2801b003a4b04005838f01be3e7c6d181be8017006c005839b06fe0dbc09f801d0a4a1b242a284d500a60f4400b93530e7a06dc919822b0cf20424089842f170e2dcc5e284d50a6212cc317856f07c2027c11685b51601027e1fe809f0856148a04fc09f1fbe074c01b8c1c883f1bbc60240178036002c1cd836f027e007429286c90a8a135402983d100ea14c425981bd07ce0f84902842b089e12740a08139026e193433c864f010205248e985b504a2005c3bd88e0802f042400b841f013e074c6b0409f8e3e1c943868787027a027c2418cc4893b035c06a8173010e10cc0fe8ade886721cc43c8d870065002e00d838d250e007400d85250d9215141c681bf26a613540298f9f0d721a2c894864f0cf2193409f925320ba113c21d818b229e070c1ca83d100ea09b429884b307c211a48e98f931982094400588e105ea29d43bd400b802e385c59e800b083f03c40768d588017055c6b081d300161c7c14c870d194a1fac61f413f80ea04fc1c78cf119fa107c0db8470883f04fc1c6838f06de007400d85250d92151426a83d100ea14c422881410c9a19e4345841f085f238417a8eed102a1f4c3f389c506c2265a20fc451003a09c413d828b19fa33c459f8fa90966148c8ca81371b4a04247338d6103a61c7c386813d199904fe00e801b0a4a1b242a284d500a601d47cf81bf0d72062c345811301be0e6c539833501063e4c5ab40df838613541ca82d502e60f844f440758a4a1b242a285310036007409f81450f1609ac0ab80751e8648cc0e0863d071e2f4c06f83fd0a4610ac31f82d383a64ad439240df8c76356a03ac01b027e1e2c29286c90a8a09ac0ab801d02860514027853108a206d40d99353031616e406f80890b4a2d2c20f839b06562b64217829705a6219c16883f10a4610ac03a83e5086608dc6178d2503322e02219c43303a61c7c3918f4f0de2032c5f644339ab2299c7ef407580ea115472a8b56885f006c09f878b08a206d400e8143028a107c1cd85b91f6e083220fc78b07030cd41268b56841b0b644018b56827f149436485450a62006c00e84d500a604fc1bf838f071a08347a181bd16e61e8c10c93530e7a10ac225844f00fa01ec4da86430c9a1a2c73981630b62083c5c3826b178a18bc2b78c8d1406470a106c13f071a0e3c1bf85250d92151400e85310036148c2158ffd167e09ac1069353036e45c4115867d0c8a2e1c2d28b4b065615bc11c91c2841b2cfc00e84b308a209c409c813704f6020c040802d0212005c2da820d1ac2074c38f87210e4a1c347a38787027a1dac04f848284f7056c5da42719ab61854684426b8aee0bd413d413f8a4a1b242a2801d09aa014c00d81c31f3e06fc7a186b926a6062c326864f0d16044c291807523b609aa03ac60109e1006e292854d03b20e6436486ad0d56006c03a84450e0e413409f87a9229a2934042828d005248ea03ac01b0a9a0e440ec801d0a3a112c21d82710a3636a43368097052a01d47e142718036153400e85250d921ab4355839904e205140d68380868b30dc18f8533085e0d121c0c697070202c41efc1eb01690e06918862508da293c89642718036153400e852507221b24355851d08961a5c0ec8dff016202e41c0818b02421a2c1ef801d0a4a1534364869700360e440ec8dff0d560e0428e80b903160e5c1cc849f03524c4c138811f034232ac0f183c106b30d640d043818a9a007429286c90d56006c28e844b1ff60e041efcc750e9613521c0c391038a14942a681a10702036c1ac83c192f626744b88989150e398a1acc3591886269c4e485c7136d0e0629283910b5a071406d8c431c2d093e8e980db07c20a0499b824f170502d6896846c8037153400e801b034e02d428d817d03020e0428e8129087a135402981f4870314942a686c9016a009400d81a70d5a0e440eb801d0a3a0c249428ecf09a90c2620f8455069a2144329865f10dd07d63ca8032816b006c0d381a9026214942a686c90d561ab41c88399072e00740fa851d085610f409484d5016a10041f6830905163a6c619838118862ec21c0cc430bf504a62068f9a816b4d4c86b82130d2e12cc26a916308020fb42308c33258602d421c88f306ba25c205ac017025223cc4128ba9199a02d46334129863e068437385290252278a0fac01b03520e640fa8cf119fa11c20fac39103ea0e6495841f58a4a153436486ad03ae07d49428363a4fe1472138d3530f8608ac345894483eb006c9a981a702ea14942a686c90d561ab434b8397003a13540d0816303c61e5c21c88f306ba25ac4b7897f12e9078e2b78bb70a6618ba0b1c22b0d16167c256401b8a4a1534364839107320e5c00e91110036051428e8163004a))) (q (q (ReplayFast.packedGroup 6 0xe3c8b8916f02860b562b68b5685a7007422882898f164094141c1bd03eb118c26a40b5803a00142a485250d921aac41b801b22e2147421e807526a61ab405a837f03ea4a5c61d8b5683eb006c00e80050a92149436486ab106e1ab48b880b5036a147421e84d508020fb40b9cc3316ad02d68b8801d22de0e6c05a81c308c6058c26a40b58736494c00e8143223218c480984f080eb00740028549106e006c1bd851b0cda45bc17d81810066147421e8794800b01d400286c70a3a02d47ec801b204a1ab400e927f1ff6102412740b5800a006c03a8173071e0bec05a81f50f160a0608989d883eb1b1c0fa40b5800a006c03a8173071e0bec8b786c7003a009428d866d030200cc43992c5016905ce03a80050d8e006c0b984510b8240940d082258bea0a2458b8c410a66065c5be417382e601d400286c700361494112838d1d4e13f40b1833b0d264ac43cf422582e64d4c03a801b000a1b1c356801d07360dfc11290251fb20d8c11184091e16093e2da8b56844b006c00280750d8e45c40fac4fd0d2606820b9c075000a1b1c00d801d004a0dec28d866d22de0e6c17d8f8f030221cc01980b502e24a143ca40b58d5a02d41d184d30d1613c205ac3090a3901d600286c70d561ab434b801b003a01d41ca838f01fa02d40068f43012a481413680b1059e0a0c13f92350b12474c7568225037e1e2c0d08e97095a05cc0e481f4844b001435586ad00ea03f400e801b071e02d40068095246a3d0c1418589059e1a5c902827f1d5a02c48e982d504da0e5436393530e0a06cc1128b87034205cc62c81f5839616b4194853703ea0c7c0cd8c8683eb16b46d3822f1ba105ce2d68d36816b45bc07e851b0cda36a404b89bb03e901d600286c700ea02d40b1c1711fb20cd205ac075204a007400d80050d5a1b1c355839b016a058c0de84ad01aa035c90292351ff6068461d874f0a6e1b020b1c01b000a0e6c0db801d0d5a002c03a9233023e1aac34b8caa8177025c8f780bc816b001436381b9168501d600e801b000a1ab400586c70d561a5c03a837f071a02d413680b10176135496081630e0a06f406a80d707c2474c91a8c3305024cdc031824f034205240b981cb051238840c88ced19ea33fc178822e851317d429b8539032234820b9cd831aee14cc6be4163803a006c00286ad01764b0426a80b5016201d41c686ab0d2e05cc0b181bd01aa035c1f0824f246a30ca0b1c01b00ea0e3400e80bb09aa0014356800b258202d4136837f0d8e1aac34b84b326a606dc91981630212083c4dd8559160206840f180cd03fa066c3538bca819b2ecc10a85331d322f6448b80cc841f2dcc09f874b0b5a06845808063041e07f45d98533042b32846a783211a69083e5e28c4b1e4e1c4c09e8bc919620cf465440bb800a02d40588075003a006c356800b0d561a5c0a281b907bd02d603a838d06fe007400d80050d5a002c36386ab0d2e14947a180b509aa06f49a987a302c6112c73981a103c610e41e040b580ea0e3400e801b000a1ab400586c7028a1e2c0da80b50176112c28e40bb8d8e1aac35685890a3a12b436381a103fa1d3c7fd85ac816b1e2c7a186ab0d2e47d405d8563016902ee107821300fa00a405e4075803a006c00286ad00161b1c259916f073600347a180f3012a481413692351ff6453c03a84d5037e1d2c9a992330b5a44a40d0810900c62c7c5018215051202ec46281cb06ce0b4c31985c485a703c42998d40851307245a288e702a22fda10acb3d1a522fa43fd8c4c817702ec0fe82150092011c65442158dc23c9c3a38713118604f40cd8cc483fb17d429b868e8177322c1b38f270dba1c4c395841f027a2fdc3b78c9080eb05140a181b303f900360e181c1028a48ca005c02506f616a41cd92531b51001600d8525003a1b242a2800b06f645bc03a800d028a050c00280fd0a3636a410c80971f86215c01983dd1d8100163648545001a14c40028576801b0dec8b781c31f3e3d0c7e1851b0ca621da002c37b22de272c34e81430f1600147e182890736192c88c9008800b44947a181c104321e8c03e92530856112c21d844f1542085409f85e70ad600140068037007631ea006c06316022dcc00681d31622351437086f91aee1a1c05d4063885e1b6c723400d8e421ddc39186e1001a1272002c13f16e615642c58595000a018c2b9848303a630d457982d31a7515ce4148dab04663752241c7250f0e019c241406397c204fc5b985731ade074c39280630e0638bc6e5831b1c0d018e3c8806307fa38ea002c0370076001462586d50e9a44ec63b457397c22dcc370872303a615cc5ec8d6d122e1a022bbc37b0736138e9298da9043209748fd447183a61c8c3708049008e32b220fcc930fd6305a169cd41231a34f203ac00b00ea06040be801b06f645bc00e85250d92151428d803305a60f9c26a42d3801601d41bd81b305a60d342ee85e508e10b4e292801b0d9215140058075003a0dec0c0916f0a36194c43c40178f4a1b840238c9d17ee005c64c42478b3a156205dc01f17b501d600d800b06f60bea00bc4a709c5002e29286c90a8a006c00e80750016013c0a28143002e48cc05d838f01fa0b3c141827f10ae070404a92051ffa0f8491a8e971d821e5448d40bb803a002c0a2801724661e2c0a1804f00ea149436485450036) (ReplayFast.packedGroup 6 0x38b4479809f104e14cc410409f995e0c746e9401b800600148b8801d013e006c2aa81d116ad006e0019171013e0e3c00e916f072a002c57081a105aa006a04fc09f0006001400b9171003a3dfc00591ef1fb241ec0b1839b036e155423683e1049d027e002801d002e000c8b886ab1efe002c0d0801b121a0e6c2aa81b509aa4884200817280371a4c27e40178016006a001c005003a000c07d801700c7397c2ef841c802f000c002800b0a4a404428c86c88007002c00e80050a4a1b247bf920522f639b4031800323de417400b40638f1645c40de4003800a0074730800500161494364801d09ca06847bf92d704da481435586ad096605fc274905d0a5a01f406e82d724a606d41bf81eb027e13547ff92210ab208a46468063041e2f140f180030da21c3404f8bcb0176326c20f83211a9102ee0cd86a6813f494c90281fd0199005e20e8e5e8017007400281db001605ec8b88bd103b60074002869b2146002c72885d30bb6177c0bd91710176005c04f84eb22f61074286807d10e216dc642409f8aae117426a4017800a1a6c00e90a303b6002c72885d30bb6177c0bd91710176013c0a181b3036a143400b84eb0a9e215c06f8cb9020e027a06fc01d2146076c296817a817749cc5e84017800a0074005817b22e2076c851855717262f42005c005003a002c8b88e608017007425980050a62428c0ed85450a92002c24d84d70d16135491080170d8e055c05d838f01bd02ee29881db0d8e15142a4800b003a001485184d5244212cc292849b09ae1a2c00b815708a21424272869b051633c405d8e9b032606dc19d825905ea29d20c9d30b05ea09da0abc01d000a135424d84d70d161394259826b01760e541c78ae10386083407b82d110562d5a05dc8890b4a055c5a78451167e191405d81b707362d5c2028f9281770fec0e1867d071a0cac11c87010b2e129c60e401789f648140de81c322e241741bf838f071a01f406e8559027e08a46468063002e11c40e9803700760b4c5fe4017978a04fc10a8bb30a5e1ee43dd8017238200dc610400b800a00742a285490d8e076c85185310d36013c0a2878b1cda002c72f84ad08a2174c2f285db084e10a423c841d24e64364019807f01ba0b5c929820103c207941e4813f171619dc580874f00c644b40e98be10e3e1c8c7a786e1000241645e1400b800a00742a28549214606cc00580bb244211b205dc1db009e00740a181b5214614b42e7885703060514272849b017643e43c9834b08261a2c30185ac8177013c00e814303b606d4851852d0b9e0f8442b400b83b6152400e8005214606d4296878b0286002c92585550419002e3c58381073500160029173001502d68888a3706a20f9c09340a7806621cc9b4400d9cd239642364005800a002c00685250d92076405380b507220e640eb801d09f22b747ec8071081a0f842049013145a1a0c6ba891f035248143a48d310e821e5c10340b5809e06b40c940a7803a001400685250d92002c1d28391073202d402781a7035a02ec767846d13ee049c93e8441080e1abc05383cb0c8600c443c40b583b2007426a80b507c21abc3a486050f96031426287410e7206a4698879709b102ee00e8005001a1494364800b07220e641cb81ad049a09fc262840113ee02ea13fc1ad074a0c4c34b81d90c0a106424286af08b2116c32186491976134c87b84610b5a111a126c00d0a4a1b24002800b034e34c40d6804f074a0c4c34b83910732076400e92b108da1ce41f683e10b5a291c79582071c9609346218740849b068480f91df0dde08ec1ac807908f624c2103cc431c2502ee3c986ae816b190c32484d680eb2e941cf8d0a801b076c005c01d001600341448005184e00368b8800b000a2f448d4801d0a4a01d405a9315172611043ca800d06f64d4c94b822b036a0e340ba84a116f6066c1268c4506424862006d1a922de02ec919800d028a127c10340bb988e3f0a05ac6430e921b2203ac4871725002e002800b00ea309c3c5838f037d01d600280b5222a2f4400580fd20ba36c4143827f012e0e3c03a85250d920e94258802f233e045205ac005016a45c45e840b5801612d414380fd20ba025c03a80050a4a007436483a50d5e190c32484d31d9e0452005c00500162f448b88b7e801701d400285250016309c3648137027200bc01680270106020403d80bf017a0e943a482110169006e29286c88017025c03a80050a4a1b241d2800b003601dc9a980bb0e9247bc7ec919f1a5646e4842401b86f60e6c0b8801a8017001403a85250d92007417d86070e92002c32186b30e790bee00280750a4a1b2400e87a304321814035800b0d5e190c39e407580ea00142ab902517a10bc62648f6a80eb00740028557204a01d4613855709d613b425a838f22de215a169c0470e3e1c8c38686fb0dc102d6842902880eb00142ab9025184e00740028557204a14c4259807506fe0dec1c681b5036e48cc5c38b73021202d40e9871f0e1a45a4126d1c5199102d69a98d811f422dea03ac01d000a155c27684eb204a0e6c00d800d17060934642401b98e6138a002c01d003600142a4883705a602d403a838f26a645c4178840d09f2050c0e1846315da11947f78b5685e3001400d8549003a20dc16980b5071e0bc40fac1f503850bc600e80050a9220dc00d82d3016a)) (q (ReplayFast.packedGroup 6 0x9648a7413986b60f3a091c35d041503a62988d168027020c00940c98a8620f2058c61d04c102b62f787d68127056c32040919b86070200ac2bb0e89004e0428aee801f0fdc1ec40098aca158c2d68b310bae45040498399232202b404980090c9e197400a80b11582004c1ca893905a60c3c5998141067e258c17a8b2106562adc048800f00761b843918f2903a614d41444013815a004c55a81a08127158c00a80b101d246441cb839101263794511813881270054074801300121b0c064816713960e5c05891910126193c32e8b33061e2c3c0a0833481d3005405880e9127202b48c88013024646d455b412395d22adc52492fb161d03a605691910012004c0a88ab6815b0024009864f0cb613bc8d3840323321372049c0090bbe196c056401580260d5c28f400980120e640048015016203a48c8809315d22c3c192865d0162024c18a800304e903a6058865d0ac615a414a83970622084c8c88ae9161e2b1453b8a9f04de065413a40158012004c32785d715061b22004c009002a03a4100812301622b04637822e82470054100800901d219742b18123066e0c448d88293114a224c4558b0f04223d7a091c395001103a62eb85df07422d042d940158012158c2b48f812322197418a800f075e005425a8939050e0cb41ca91b1103a09ca00ac013001202c432785d71fa21b22004c5e10ac617448c88123052208040748093156e2ba4587832512420c940078ac514ee292481582350012054c51c83b5002909d68158892824746440918275012602c40098bf30d9109d68c88ab70bc21744146801312722ba45998b0f164e2b1453b826f0a6e066c44b4123a322004c32785d70246024c05886c9071a1afa091d1910cba2adc18a809102460a1c5878a77153e40ac8534123812e048a139cb0f156e2bd45628a77153e024418d82370d4108be1ca91b111262c3c562821184ea29220efc105081a221a0a8c151235644fc8d74151801e2ba45938b2b23062b3c0ad881f17fd04e62b285690456467205bc411234d024e32e85630ad2024c10940138a92004a056d05f0a25004e2a2801281270c2418840138d8e153404991990126004c58e85df0cb615a42b3820105aa148c2898a17023200cc0449191156e2c9c599870914b9024e0098093067a2c74327865b0cba191c2d185228127004c58e85df0cb608042918513012646440568ac1072a0d02056c20102a2003c5878ab7164e29245748273085a02da049cb1d0cba34bc6ae83950621004e00987d500260b5c007803b0c9e196c2f0865d0caa158c2e885650ad2191c049815109ae02b40ef85ad1f020e54187918705520cac368870d027204dc04181091f1229fc55b91691521077e00980ad0bc21744146916523222a445378af4815b3d0c52740138c9e196c32e85630ad2191c05686a9050e168c291842b00260b147c08315072a46c419440138d520b5c00783af0cba191c17d8013062246443f981de80270bec35482d7001e3bcc8c8801303bf2cac55b8a7706262a7a056c2d505ae178432e85630ba215942b48093015a077c16285ad1f0212d418a826d072a46c48c3822f068a0ca20efc65b0c9e02b426b809705aa14c42eb85df0cba19542b185650ad2191c8c8835906220d8c108808503bd0d8e00783af0cba0c4432387f3012600ec32785e10caa15943fb807f1f122c3c55b8a7722ce066c58c4359a322024c16a82d70a62003c01d85630aca15a489482a900261b8439181d314d90d5e3238884824717848b68122868b2adc0cd8a768247494c3fb40ad8cb6197409180ad149d0d0632e8315236222a219ec883149d0cd646088cb06ae26b2195caf504662b52194c5630aca22944538bfb11550c96137827314690c6e0a9815914d10bd617a8665158d0c4e253836c81d3024455180e914650c2600783af0ba215a4122878285f7024455680f1154508be55f822f15990546545815085a70b4c54c8aae85eb012c0228a5685af003c1fc83fb16450b563ac914285130a24557412f894e04ba169c15d02b62a920a8caaf02a229e2154c049008e29ea144ca43033a2c12143cb5514be2a4c0ca8a6084ff01c4035849084f733046b9427989121214372427784722eea138c02300da04ca12cc16906623aea127d1e907350936412822684530ae42d08726841f11cc49e411f8cb2047c961420d8756472a00ec01d2619080651e8a331552067c53041fd8106021419a41eb83d614fc0c8819b180d07ae69c8c49031a33da0f2c27b170a39146a541e384e22c5c0ce819116d507462188a368357072c0e48f6c813f027c24c419384ba3eea0abc1570bf505ee48c82c712a505ce1ae827882c72ddc0c5415799660c7418d8ca482633cb4709412998aa31a465e4107872e2f4206fc23f064903366fc8d01032e2e6a05dce6d26b628ba00ec0bb003a2dc205dc191033a2d9204fc6130336479a00ec19719b5006e81f84430551005e7d084b91b59001611c859e8007001400e8e71003a0014730801b0732006c0d4800b03ae076400181291fb21dfc2364003800a005c005801d0036069c7bf81a9000613541a0809f19e244ba04fc00b0036001400e80171efe069c26a8341072e1aac910849b09ae1a2c356913d0b5a14940c281ab034204c42848003013e2ec478e8796813f078c74d834511d6) (ReplayFast.packedGroup 6 0x2941c1931f1d221b141b089c5136226dc10d85270a3e373a06ac00307063fd43298e91263e1b14052869905da05fc06a912702ae0e5c1408d8881ab000c1888315072e0ccc198916f1996035c06a8259010e3aac2428521020d05fe1c18e9100060bb47fa8653263e187c36280a50d3217542f2817f06220c541cb8333066209ec5e8845104f214820bfc00307061a648938157072e3624089827c82af194c864815703de07b41b08f8b1ebe2702052c61f0712113488092811d22194c32886790d8a0e147e18193034205fc3e480a50bda3f0c44f88cd118e236444c86110436094c163834f02ea456c3d887430fa61ef415385910c56031c93d40a5814a000a0c3d12702ad05fe30f92812202194c1c486c5034211340c98fc31d220e14290817f1d863fa412881750442099c2f6835308f60d640c3826b12450d664a988e506d217e21a9c90113a60da42938e2884d718342ae847b030e144448c418786d2061a133c9d113e6253448884170ae108862f6889f04ce1ec446688b5044223620bfc0031f8605fc3ff87ab069e05d4133c8cd22b6231a0c9c61f25020e2436291010ca606847e18e91070a2374001826b0c3e1f2494083890d8a44043298fc31d221944052cec31fd2175413381930cda147c20c84590ffa11d402680a508361cfa135c52113b63fa40ba847b141a105c135894f06a6244a135c52704d50d5e29487b1102a154c27f4355800622a21a5c44b1b410d1604d804286873c2c8098b8b13190d062c08a7d0551084e0888213028d0cfe1829124867b42dc81c43378006227a19ac4bb0a662a52196c2ef0005084e26684c704250cae207898c8653054c0c68e3c864b00ac1d48d2a82430484919431b8a72382a189c5370a6a381a185c61b1e1608047838c2c861319fc52c87b317ca172c2e1876714a909ae4ed88dd05c63f0c6c88f211251058e135816285b708f416d4307881a4182181c04f1ef90bee7df802485eb17ac33d88d3218e22e2179c49b095e397a169c2d302690bc6005855685b712e453842d78dfa3e7216ac67f0d0a2322169c0030616068a161ce9124360fba0b1c1630a150aee44688a106e222ca15bc69f04d6058a019c84d0f8a00ca0d2d1270621061e30881a480171b1c005411f8f7a061a005c54900150026004811e841f002410742b180120bc2154c00906050a7e004935a83ff00240ff429380122e2213dc00904f50a460048cc085130024913428780122b42050c00901410146004805084fb0024961427580120ac2139c00904f9075600481d481470024051426f8012422a130c009056d026e004809a84b3002422f412180120482117c009060d084e004909284170024896420380124302100c0090bcd06260048660830f17b498c403f86620ccc246400b8d8a00fc46e803f001622fc33388df23b62234964417d9e8649fa01fc6c50016145401f8a0d007e061c005817d23b625944e38177023500fe00581870a2a05f401f8811002b1b4c00a417d801605f40c44187830e28920bec17d000507f61ce83d6830f002c28a8a0f0016062400181871db21ffc744817d03fa27248ed8c43068507f64d491db06c237020bec2e30a3644141bd817d1f86054439f83c30f29061e33389f080171b1400581fd0a46080446f922111ba061c3ff8e570cfe108c925846b0c16084477542018aea148a0bfc17f094907f6362800b0a4614c409a92210936135497c904883e705dc0f941ed86c20da447d41d1805600c421387f882ff22641b288a882c7228c44a835b1125054688f81d0814b0dec882818102c500fe835836f0b1e0b0c98180a51e39002e01f800b00ab1b1446f403f8016148c272867f11ba061c3ff8e571dda00361b988ae801700348cc85230a6200fc2ba800b0346126c1c384d709aa0fac512867907a2005440387d32692288201fc00d2332148c29886b10aea002c09a83eb0936135c26a867907a200fc50f89c706e61f4201fc0150ffe395c776924b0b1d005686a81511db1003600686c511be003400a805511ba061c3ff8e57007e11f44574015801a1b1446f8523001a0052062c2f318d5005646e84ab25920dcc2ba88ae801b015429185310aea002c0d183eb018a2d5c90292d70382005416d818302fe42e400640c5871a0a7c4c74015859e2e545a68014818703148ec807d018500fe1718355062209141c6803f1d86447c2ea8782826f12ac76c40d18846499202ac52300aa07f40f686c50a46237c33f860f026e034410541fda332126c26b84d50d1610142da8e610102417a0f6c6c5031314c409a415186c218d2068c00908e61a6c50c82e30e6e0344283905f0a121984912868d0af6164c0c44137826e45c4251904880ab148c10981510d8a148c46f88dd116e183c0c388070ffe1ef472b8055058a492c73087950aaa3dbc0c1817f133216b4883836f03fa16142bc820303d907f610081fd073505462ba800b07d616b424d933b02a216d40c1817f080a3b045f3834a8427148c2ba853103461b1429188df0cfe183c105c8dd04161fa40c34211915e0dd444f420ba496310a0a8c00908e6126c44584510a263ffc0a842019f26200c1cd40d19432141c28480d0830f3b6433388be81a30024741818708a6447c019868d0b320eb2061d2050186031415c802901a105462ac841c8283)))) (q (q (q (ReplayFast.packedGroup 6 0x57617881a082b715842af814702120566365871f039d021e57f816508122c341258d9b010e294c07e8a3b09ea157c25984cb15fa2f7437f9216820b04040b081050046092c586410588162c32049cb0315fe14e407781b316162a5c25b818d012500f62038105007905561fd814e82a715842ad82f703f1053e2af855b094e0ef20a6c0ef1c19052e206906c829303bc0768aff15ae08f4138406584622b5c1318b0c80bb0174553814d1502054c535815915d6056c5818149144e084a02ec05d034e2a040a58ef114d5017602e80650abe2a5c1cb8aeb02ba05540a78b0314d62a0489381ad0966132c529833d15f9066e18c8191033630321a7c66d02a10bee24b926c809f0d3c027856b0a360d5c45f404f869e278c363804f06a62732027c34f01661b1c28d8361004a0bec4f181a10a5219fc79188150f7a1d0c28d8ff1128e24241bb87d906f619b40a89105009e0f0c0ba835914c6124c6fe9259075a16644834361917a0d5e1bd836286a702cc0d0860f08f6105c5698356869f02cc1bd866d02a200ac36381a1069e0e9401282fb1fe2441428e817503da19fc1b08529119a14ac294835313e50d8630786b7102a20443de8f03200a24646fe8952869f1b1c0d0837b223e0d9c1b080b30a52183c001866f069e0d521b3c37b223e23341b1c00306c33ef439f910486b306040f6873e86a70dec336815100061cb47fc8794869f125c4c880b2864f016c87b431b886a068218cccdf032a307a18acf0d11b10c4e6a185331a7d00860108d4b1a9214cc6a7406d80060ee202ac6c511be1b1c02a88bf09da13ac46e866700da4b2202ac05b11b21b1c45f88dd0cce01540068f0e80db22340368ee480b70fb402d430382ca09c209cc5490a9a15141784015802a04e2178c01505e10bce00a82f280670054019403f802a00fa005c0150015074600a81d082a300540a842d1802a23fa0efc01503bd05b600a816c8177005405d42b7802a10ca053c015014d0ace00a8a46854f00546bc42a5802a304a14bc0151ac50a4e00a8a36850f005459a4281802a0a1a13fc015091909c600a881a84d700542794267802a45e2131c0150e31096600a8a4484a700542574221802a3ce210bc015145d07be00a89c283db00544a041c1802a15e2093c015110d02b600a856c814b005443f4087802a3952038c01510f101be00a887280db0054433406b802a215a029c0151099013e00a8846809b00543fc4023802a021a010c3130636382200ac04d00a611b4036806b00de01c405680150042013c13f8f7f222207043724021802a02b44118003014a09fc093932d002a09fc0568023004214640c59110824f208c0568126814b000c29881a30a920c6200ac015009f02b40ed916e802b029400a804f109209fc20c80ad00a60134746911102ea20d2027c0a5002a11dc029804f03da2754425884509aa210c29d884083db208c1b080ad08ee435440486d722de07bc0e381a103da1502052c0a50d910706411812780a6013400181271d8502b623b806d00d601bc0388221038209fc10b80ad1046000c20c8053264e05d41b7818503de4cbc41181a104a6223c425883910ba17b43338ec884a7208c129885310b6098c4204253904614ec421882f0c72218a0e0c5310442208c011802106f6062c0d181c1060508861c8827110461144613844522f5085e1bd86e483e30e240d141ef80da014c027807109f213520f6c85909c221820e0c5431ce1016e0e0805b2602059456e901280b7404c56e849f0c92404c785868b0c36497c0f6846b1ff6016c2e9884d03c2162491241ed8cae19248098f0b0c36489454484190c0211d410082b30615070680984111e160904345861b24be13b42468a2a832727640df41878d8600520abd3250d4904e6239857903110346304825b040102b602680531cd2279c13f40158d8a06841c18ff50c863a4430f931f0d8a029434c8015052e4c5406d8157030e02b406881390d064b2c0699291010a08fc74d84910856432414982b700062ea40f88bf082730e0c98f8e9101a2036c7fa86530d8a0e541cc82d1250e0704665912702ea020c544831113ce3a946ef825102720d52068c0db1e3a4ac461483990106332a056d31f07063a4400a931501b6055c50f89ff1252183412a819301a20a949588a0d13b60b1429380ac83274c7c1c18e911fea190c98a80db030e19e436281931512332c1cc84c5010a1a0a0c9c4770c1a279c1e88db30b19061e2f489031b5e0a9424289e70ffa445a0bfc601222d055e00a80a5138e4c5447d85ed07063a444e2860d01b63fd433c861f263e26c40ab90d5100e1ffc3e987bd0f5605fc4db912f26c611dc1e8862b0b220b1410b417f81b60e0c748931f0fba456c20a8175137a07040e2802f03ae051a0abc369115d0056052801512ca0e0c748895f263e24fc4a682e102ae2014934894682af17b4866889e81ab0b841b882570db21d541558dcd064d005698f8b6107063a44052801511b222bc46e821b0afe0dc41aa82ed086a371200ac3831fea194474880a501aa41240ba81570bda05fc4e28ed3002a1f3a0bfcb490f99055e4e38f49143d035600183831d224c7c05280d5138e283450f89ff06e2149c10d82ed1b9103561c18003263e2d847fa86531d220bb406a815700360e5c0c3831082af) (ReplayFast.packedGroup 6 0x2a0418e832315d62b2c4188b0c80a308e4575922b161900660038aa70ee21c2c0008a8100ba0064535810b025e129c196812c803315740008a810eea1e040678afd00761dc40038aa700322a5c3be872f008e0174028807b02d22bac586806500d208dc1198239157a2b2c56b81e10b3a0ab418e8af6819f12f471540658ac2156c02f80ed01ce2b5c51d82190dd609b40fb8abc80a31dd40038aa70032417c54b40198e1a000454087ed1615001e01d801900a22c0c2538a6b02ce417c8b98007152d014602587790dda1dc43ba803b00022a04023805d0ac2157c0288aff019e037408080f501f601a456b8a531476019411c823520a6022c5658aeb157a09b4365833f021629aa067c05115fe05bc02587750f0200ec2af855d0126032e1ea8afc81271dc40008a81008e0174201877f045a01a407280f114a62b5c6cd8b0c80a305bc206855109f1012e0008a8107f60fe45818aff161a05bc081832b02da0116565801f86422baa00cc7710e160004540801914d6033c1968dee80331dd4386803b00022a04023805d0ac2157c0b390a90212044c3658a97011e294c07a81b1027a2c2c57b84c3063a0c8c25d8afd15d62b2c581823f0efd001e17787750efa1cbc0008a81008e15842af855b021e1b2c047808d14a628ec7a1826d036207ec57b8abd063a0c145754001800e000453581112151000600381a7152e05840008afb007615842af810d035a294c022808f0d961b343ba86f702aa2c0c58380190296419c57f401980022bec2af803b000e069c54b810d035a294c0228561011e1b2c3ba8155160600643c4855d0966132c7158afc800f2c2c00f80070a622a9c29b853515fe2c0c20684f6803f001c2988aa702862c2c29a801f1605001e0258a9700a229ac89380930966001c57e405180962a5c0d98a5300022bec0288b0307f62a9c02e814f0eee1c84070808702b9012e0008afb00a22c0c1fd8aa7009629ac253814f2112426a025c00115f6014458183fb00ba157489384b301262bf402581fc81272a9c04980ed01de2b5c0a88afe8127449c26784d1154e017451385610ab61e2c17784730552082c55e830115d608dc36f81d280a3059401ecb070a8a007e56e8b0c800f000457d83f30aba07f43b98aa700ba06cc1608a52800300f456b800115fe03c402e800700a2069c0d981b5154e294c57b801b053a22c400f405196162a5c0008aff000e2c0c1fe853300a22bf404981ad14a62ca41d84093952e014457e800115fe001c581853307fa00f456b80f100ba2a9c17880930372294c194808f14d63d8c89386f909661e94273409387460ffc57b829325620b0c3cf405180022bfc0038b030a660ff402e855f0f0a12dc025c7810f42139a003c04b152e001c049404b80022bfc01e8ad70abe04640da8ca70366418c57b84b314a62bf414e92170dfe007a003c03700a22a9c2048165007a2b5c0008aff01e201740c6804b000e023c0468a5314762e0c1168f2907ea032a025c10d00a22a9c0c6803700022bfc02e85610abe2c2c0a6871f0d96012c065d13315f901460008aff007a2b5c2b0855f0aba069c0d781ad152e2bdc5298a65053a01140478afd003e418c37b810902221b3401b8a6a800300f456b840700022a9c22d81a7045a2a5c0d781ad15ee294c14e80e3011e032c37c8733020a2b2c1208b0c8003014429880011606059494240518126012457e804b007a2b5c07680011606059402e8037010e073c38f878100a2051c904815b005e2a5c1e3808d147501462af855d09660f6a024c467160d00e62318a5280032c340288aa7007a2b5c513804900022b2c0af8afd0072080411c823515d62af40f08753149609d201cca270aba00dc01c887d03ce29ac55e859b00620d043794201809603b402e855f0aba3c9c36887250f020f5c259912714d607e604381cc83cf00e401a8abd16b628ea0afc3a308c210fc0af400184620002024c03d15ae014455380ed00ba289c03383f715fa0e8c230843f161614d40af8acb009204120afcfc903ce117410041058ac2157410e829905362bdc0dc8a52800303b402e85610aba000452981b916162bdc29a8299043a012639a81d2800301242b0855d0536087439887330da21be400080ca80a3101c22d8103034e2a5c1168161007a2b5c2b0855d035e06b457b8a5301c60a748dd86f90e6608745658bd7161900f6028803d154e0584082403d80a200f4575815f224e29ac04381f916060c0c653822d04862a5c55e906920b6054a0fcc051038e2c1c26f843d00162ae201ec2490079057e0288b0d028602b20acc00b160d05460af8105815a2c32049d19914d5021e0cc818d14762a5c2748b0680a30414553808700a212cc049919914d606640c68a3b152e2c1c07e89ba81272a9c57f8b030a720ff40778b03154e01743204051820a2a9c57f8087160614e4077805d0ac2157c8938a6b006e024c529804500a2042408c8a97031a023c0ac40518126294c022912714d600dc0828aa715fe021c581853907fa03bc1ca8aeb00ba014439181cf00061db40d1405180ba289c3708b0d046e08cc55e80511595024e8938a6b020a2a9c57f8087160614e41fe80ef072a2bac0dc8af703f2051c041809315fa0bc41d182c302a233920fcc037005a04645768a9715960634024823318a5)) (q (ReplayFast.packedGroup 6 0x3e001800b1e86481430480f3036206e41bf8ab3184e1064007801f0cea3fec17690b9005e1354235816b081217742be806b051900be90284191e86182404a80f308d23acc14880330282001a00fd20508c6121c24291a709a9003e90281b10832309c1c1809501e6003c29880c114b62574695400b96fe002c0d881ad1a2a323c18e801e805b0cc418e8d00803f0e5c680400b80162dfa008c557056211aa007c1f105a5002e1c8800f072e003c0d680cd0022002c0cb831d1c2500666e3812919a20c84701400f801e007c8cc8018803f04ec0df401996be063c64f401196be065c664400f801e01d45ba819716a5003e6088b6d024a02a40cf807480172d7c5d6831d1735001e173830e8003001c57e80011502003c535855f0aba2c2c26183db0f121c5c3f54007800e2bec024800a801f003c0b5803c801f002c0038afb00022a0402e8b0300ae2c1c23391bf15fa00bc1fb800f21521e0455387a1003e139a005c00715f6289c2ae800b16061024008803710fa29ac0b581d50d1613d2008caff00222a9c077800b1606001c57d8001150201742af802d14762c2c29b801914d6042c0cc81cf0e3e1c843c0870d0e562aac8b48afd096600e200cc035003100b600c802d000e2bec07989bb160d00e61d1922108561ca40338b0d20ee48ac028402d80322bfc0008a8114a600d4535810b0096022c51d8b0715fe001c57d80011502112c9108afd005a130c5854035801647e4581401995fe00045408a97021e0064529808f0095006654b80190112023451d80f3000e00d457d401980222a9c0008a81021e001c57d804700ba15842af86cd0e42006451d80f3012a00d691a8b068033063c7634011800e2bec0058b0308122bfc0008a81008e01742b0855f02de004454b810f003228ec01a80eb011a1b3436586e9008a294c07a8023045a00e436e8a6b07ea490c5948afc808b0004540810f009500e60038afb00162c0c204807d008a2c3200cc00715f6002c5818b07089600e2008c00715f6004425981a9015500460008a81000e2bec7788a6b021600dc57f80470ac2157c3f5870f0e261b3400c802d15fa3b3c91086010022115c0038afb00162c0c7788a6b006e102457f80011502011c02e8267035208b452980e51e4d00460038afb00022a0457f800b16063bc4535802d15fa488421583a30fd61c3c7a387150e5e15842ad8067161a098c83b8ad7157a07dc008826d052a28ea016c55f0aba05e200cc02d0352294a005c00b154e2bfc0038afb00022a04023805d0ac2157c00c8a6b160e3bc41a590a9152e28ec0848035011a1b34387813d00af000454084bb1615012e07280011502011c025401980322c2a025c5610abe21b2016c00715f602240459237147500660008a8102160ff425d853300ad002e57f802d09be002a007c55f0aba12f41eb400b838e0562003c55f0ab6001c00c8b0307f605541dd8a6b08562c1c0078aff085a28ec6d08aa7001600b629c81a0801f001c00c8b0302aa29ac00781670ab6157c1fd8b07077610ac0058a88803f14d4585400f800e0064581815514d6157c2ad83fb077610ac583801f154e0004540905f152e043c2ae800f15fa118c5298b0b09761c4200fd0a90a961474017802d022e0a9a00cc0070abe156c00f8aff081a0064553855100960eec21584c4809700640258aa680a32bac0a98abc8033007c57f80190a862c1a00cc01f15fe103400c8aeb02e213e200ccb070abe156c003805f1476014421583bb07e62bf400f8aff003229ac0008a8102160182028c0e7003e2bfc0008a81003229ac085803b00a20fcc57e806188c6294c75e8a1080bf007c57f840d211d014604380011502011c02e80d907a62b5a00fc55f0ab6001c1fc83bb085a28ec583842b003e2a9c01cc0fb0a8e404428e806309dd007e2af855b000e0fe41dd842d147600645358b07007610ac0008a810216011c2b0855f240a294c00f80bf01121b3437b8de8803f15148f74019961a05ac00c830715fd006600f8afd0ab6157c0038019077610ac0b5842d1476417c54b920514a62c9418b401f82d6289c81781d48033019c1fc83f315fe2bf401c816b015a2b5c20880011502007c2b0855d01fe28ec1238acb05360b5c10e40078eea1ddc7a78721000e2a9c00c83f100c20fec1fc8b0315fe2c340fc8a6b008a03e407f8a53241a28ea022c001150205ac00fc259131a011200cc007154e0004540801916060144535816b00be03b4077814915ae2bfc56581df003d017e0288a6b00761dc400c8b0300022a04023805d00d2017c56b8239046208d45758acb161a2af4418830524a5017e0008a81008e01743b8803b00d208b400c8b0300a229ac0b5827115fe0064581805114d605ac0038aa70ef21bb43ba87810076017c57e809301fa28ec1bc91f9152d017e2af855d07a9014601d8771000e2a9c00c8b030eee1c843ba870d0f020004540804700ba15842af855d02161b2c3f584b300be01a4032805114a62b5c0458a3b01fa033c57581270806032a067c001150208dc119831d157a2b2c57c8af680bf001c55387710e161df439780011502017c07680e701de2b5c51d8aff010e077c0958aeb05de2c1c0a98445162a2af2032c00115021fac259804700ba01a40288ad700ca2bdc0db8a97031a0732032c0f70002) (ReplayFast.packedGroup 6 0x76c7bf86c8802b001c02d81870026000c1cb839103b6005c00f88ad223e0054290822b0031007e44f81a1057622d402e85ef0e761f7c72b831511bd005e003805b0722076c1cc868325620214262401589b6013a009c1870026007c03280170722001c1cc8029004e007c032801703b606841cb8391000e0bb46218015035201447028cd306423722028c529136e023c4a94015872e0e4400381c51de20054188403184ae00bc155821b11b100be02282571ca62822014c065002e007c1cb8391000e0e6446f89c91442283c0bb8027002a0bb462189670622086c7788cf2802b001c0ed81d90ca6197c17282e709ae005416640278d064a443e5862301b601d400481c4803f019434b8473072e075c345822f0622197c193401791a2013a00ac0d7014d004e73080070936060c34d801309ba0f9c00a4013872e194c7788310800f004c0d681af0732001c15c8017034e007c0c380b50575008e36182bb09ca013a00fc1ad035e0e6400382b9002e069c0019105003e1b0c621401f830e0192009c1d7028e004c00181ad035e0e6400382b9002e19b40c382ba8027075c1cb801e800f06bc0d3839903b2004c25c8023000e3a44799822b05da16ac1d983550f161b0c1458163063d001e01180130972005c0d781a703b60e640eb81d9004e08ac111823f00520aec0018075061a196432f802f003e001c8648c7f0dde28a456d809a805f12e41868227124e160a014c3510cda17741348a29028d009e25c85ab07660a2c5964023830e004c25c8017035e06b41cc81d9004600e414585ab01be466418680030575008e0098017035e06b40d381db0732075c0ec84b9004608fc8528223006200a48cc8296804712e48cc830d00060d5444f8c01053a008c115929700dd008e25c85ab07660932009c1af035a0e640eb81d90026008c41d821f0476009c016c1450c460a1c15f84cb09a209940384027835e06b498981a72212005c0ed839903ae051c00f8027023a48c40c38003005e160c824806c802706bc0d693130732069c884801703b6075c0428621072e00b400183550f160144009806f80da051c08e90488027021434184210bc6004a028d125121e0c7c19c88ae805f2e6444e402d810a188400f86c90d2e07a4009d1390c3a02c434583e500ce004c03784d2802f0e5c00b800303ae007c0d681af073200b40d38017038e00bc0c3800305e60ae4882813b00a2022c679891d19f22f045e78239127e0d7425f408b8006441417980510572065404580931e16271410d91991561024e00191050572022c0bb8a0f011f185c78a867f1032035410d808d9e162822045c93f02ee254a028c2b91a0a2fac6f98dd91b720a6c11c893f02ee3c2c24592ff097d00be00b80030ca61b3a016c017000600b40178b47219100be016801700064664188830d0cbe08ec25c8e9b0566004c142402d802e000c0eb801e802f06bc0d681a707320e5c0288017005e449c168802c805f397c24d802d0bca176c12982bf09724322016c3550f16023401693130971007e01781a4802f01440d781ad03b60e640ec808b003e4c4c25c828b002e38da00fc1af00a238541cb808d23320bfc188801f15c502361aa878b224a00b2045c1870342022604588de80a3076c0d081af035a069c09d83990572227c028818701120ee478580b5011622cc46d82e120e1022e29488cc8113069c0d781db072e466416883551cc20c6c2778e01018a3842043c2170f960a7a03cc3330662008a039c11300e609141884075847e08ec187406b84921af2033c2650142098415f4061942a365417c8df880730974033803d04ba40440ed837b24ce3f0c01c851f00c1019e1c8835080c30b8c17482eb01f609741a49011035247ec14093131bce01e419b405f976618bc0ce8b5c807b018402f803d00cb076c364406180c245da031c1390d91018612e90f5051640241c6834c80bf33c41be92951f85017623d88b480b70fb402d84d480af0b241658f2680a337246f5829b17e9012e0cd86708093028c1a240458a520c2201ec69d084900e63a8804e806b1a5c35a402f8cb2083a009c07f002500660948018805b17fc2df401f86be2372007c0af16cd002e007800b1e86481404a80f3000611cc01a802f037e007c68a8e1319a238d40ca8c6d005a0acc19882052192080a016c485022a38c420483351c65007e0058f43001e000c0178187037e075c0ed8e7d003e323c69180db012a03cc902879f005a2e0c24281151a3610242998d1e803f002c0078003005e06fc01c809501e6481400f8cc91c5200f41598331063a37e201ec485022a387420483351c4500e685e9204803f0ce4005800f005e3d0c73e801f01b60ddc49f402f835a4664613401f801e06fc19c8195006a000c0058f43001e39f49028609005e068c01c803d1f72007c1c982da807b3d0c73e802f007211cc01e8203172a320c1118fcf136500f632980db098100e60c389b319ad00be7a18e7d012a00bc01c8db5007900e634489c8805f118c239809501e600e40e082b11e86481420c846901a200bc15b403d838200540ff806e80730e8c19240358006002c7a1800f1cfa481430480f30d321a6c54e8b1315662c2419c81ad03b6075c01a8b3b137d00d6597869b0cae19342f189ad09ba135c3bf83992655007e7dc82af2171))) (q (q (ReplayFast.packedGroup 6 0x1b1c0d081c903961b0c1968355265e013c621932d001e1144014804b087611fc29c8537071a0e3c00487c1061a027c0f5861b102a204c25c80050fa61e641978505004e1d6c65180210f2200dc0208854803b007c361832d06aa4cbc027801b18864cb400786c70342106400e84ef0cfe3bb440a87d30012186c176802308a200a4025844b071a0e3c04f856f004e09dc23f8020804f4dbc4404023865a0d5400d801d0d864cbc027801f18861064004861b0d1a11cc34b8121004d0086014804b09020e3409f86e3013d0026997804f0c0a1a5c004838d00960cec03b809704f60a5a004c697061a0c4413d800908a100761968355003e106430284730d2e0074010830b0686050c02d4021803a1b1c361800f065a0d54997804f265a006c00f8c43034200842d680230f2a009c6b3867f1dda20543a1838d054a360c05c85291059009e361832d06aa4cbc0278c43001e19fc77688150e86181436381a108a20cec41f838d071e14a4188882d19e20022011c44b16ad008633f8eed102a1d0c23981ef02fe20b42258529107d00761968355265a18142428ffb26ae00740f783c502f90076196835500364cb42d6801d090a4d5c1f084d5082606cc3f8401d803e1b0c1968355265e013c621800f0cfe3bb440b86d7102a1d0c042808300fe183c36381a109be0c1c3bf853d0a5211b400b8953018e00ba00dc01f065a0d54997804f0c0a003c23986c703421b0c34b9199003a008c00d84df09de47bc7ec91a7016e07548e485cd02d61dfc25983f11f3219e4345810921fe2fe46218eed037e06f440a8817083249fc235838d071e3d0c37a86d70bba323401080270a7a33a42949175140e0bd40464027839607240d58d8f00d232dc65a87890f4d008617e88748037008c00e832d06aa4cb48cc801f265e013c00786c703421b0c34f8027089600c47a1826d188606fc00d838d071e079401080350076064469085371a3100ee67184491af635ac64e8d411ae214ac01d8047021e08e42408f6c806b00d4224831304720cbc3ab875b0ed20dac022886910ca015c4a940358a6a14e40c88d1c8063008c6db40278046007436381a1044a1702011c01d065a0d549969199003e4cbc0278605001e1b1c0d0869726a601dc08991f923d2417c382818b04fa16e4041808108aa02741e581ef130e3b4402f80230a5214d4299891712a5008e10a8539179500761968355265a466400f932f009e181400786c703421b0c34b8477088a032400e817500ee044c13e861b08c2064c26a8c43071e0af446b868d12b202941548436803b0cb41aa932d0192111421e9199003e4cbc027800f0d8e0684361869f03c606fc242836f071a0e3c0f2801d041a08e419787570eb61da4141867f1bb63bb416582c7102a42343a181ef19e20a2c25c91950b6e06f41b7860f0342031c23185a717f200c48e0889b06d6386200fc32d06aa4cb4302869706fe007c01180268053114422284ac804f1064137862301b601240dd919908a2111489180bd08de1414948859d01a5008e1bf832d06aa4cb430284730d861a5c1cc8013072e09bc06d92910046188c1018067061a0c441528e9b1bca197c1f4841a8047194c864868d006a08a45258075087a2f8a00fc32d06aa4cbc027807706fe181423986970c4609f405182890012044c03982a5072a0ccc06d868304f208a2007c32d06aa003c99780b3003e01dc9a986c31392283c0bb932d13e21b1c0d0860508e61a5c0118a1d03de24ac1ae82550f8e1d8c3b287430f66457417d8a01082a001c0138a21056a310c3ec8966804f09ac18540238d860cb41aa800f265e02cc00f807726a6283c4f889c902ee1b1c0d086050d2e1a5424b82e10ab619ac0118a01000e0ad44b392971e92288200fc6c3065a0d54007932f141e4cb44f88497016627240bb86c703421a5434b82e1003e24ac0f78a1d0ab619ac0118a01004e0bec2e5826f18860d1c3b08feb14424a5c12d8034804f1b0c05989c905c21a543d787b51fd6203451087cd12ce2aec167843b19f9008e3428f9522b5007e36180b313920cb41aa800f265e283c0bb932d13e21b1c0d0835d04aa1f1c3b287b322ba4014500800719ba14dc29a8d071a1211140648450801f1b0c05989c9065a0d5436381a113ba11ec007817502ee283c00f892b06ba02bc12f8a8d12ce0dfc0618423053e010c026401f93ba1a54170801f143a07447f6401f93e211ec2f7866b076e0a8c510801f0d160bca00fc9f1140203a434284a8801f007c36189dd0166272436381a10046259c1bf92dd1256030c1ae800e803f1b0c4ee80b313921b1c0d0801f06fe259c011c611004d007e36189dd003e283c05989c90d8e068401181f312564b744b380278f9a43743b140238d86277405989c90c2218344b38a2125ba09ac49581231401007e36381a10d86277423d80b31392007c1b78c4325ba1e8c495835d015e05cc5d082c515120c1c4f880871f662e8a00fc6c30166272417086c70342277423d85ef003e259c308880f21f61d8a00fc6c313ba02cc4e4837f25ba1e8c495835d2531005e02789b6802b00345284007830e076c00980030722001c1cc81d9002a068402d80870d064c54948823b1bfe22640448582802b076c009800306aa061c0d080150d92008c46688df0b8e22fa00ac015030e) (ReplayFast.packedGroup 6 0x1ec5c180fb001e025c0018015000e002603b935301220e341524007801e04e41bd813103b6001c00a853106de061c88f834f0cda00ac0028003004e11cc7f48ec31f7a175439f87370032082400981ec800f14c41b78187000a000c1108026800b061c46f8007002200147f8889f1f6a3c5440a87bd1bfa2262003c8df002e00340048055000e0bc423b88df0cfe183c0128eeb023e205200bc009000a001c02a82f106f6005c01f839a800b0074002801b06aa00947f087ff1cae008444f8f150042227c1aa801b004a3f8440387bd030e37f444e4021803a005c772401b803a0d54012800506ca2262009c0130b69005601881870036061400a400b8272002a002c37b223e3f0c73e81871f6a09740018021000a0d3c1f1839b007a47ec122905d05d6197c329864b1f6a097434e860905020a34837841b0786145c017401d8046000c00b801c8047000c1aa88af06b6009200ec003004a0d5400180230cd222bc0088157113e036c135837f0d0600a46774015802a0042000c37f0001006604c801d227a21ac5e84017830e00161ca8005071e00cc008866d002e00dc008838f223e051c5738018802f00cc00880350eda0d541c7911f059e2b6400b4037806600441c7911f07322b9c01b8039018100de0198011071e447c57380350cda00dc1c7839905e200e60b28018806f0e3c00889870eda0d5488f869d058a11dc029801704e6182c01285ed077e04da01ac38f0cda4b140998fe51f6a261a019c38f073200cc0d0805505e200d48cc81f4806b00cc0d0805507320bc4570827f04862e4400b8354806714c40044023800e0042010c3990071006e2988015004d0046463801b115e004444f8021023605d409c80230a1e2332011c0251aca22fa010c1a1004a1a8c45f4011a62a061c0088898803f03fc5c9848f00f1000600089090002239401185ed218a1ffc72b81871e2a24aa000c001003e0b1c44f401f8002061c44f88df0be219fc1bb88d28023237c0128ac3115d00060c385f1000611cc00f82c712ce008430783691cca1f84403893f0d3a0dec27282e31d860004004895304a217742f281390a62076c52083a70022121c4a1401f8006061c2f8801f12ce00843078e650fc20024403893f0a621ef41bd91050a363b0c33680270c5606042ee84770065007e1368187003e002409c8035071e378a01ac20700060b8c28d84c11bc60a8416c898700d627a200fc369003e0e2c78a40318272143a017c189226a3e8c2c3402d8a620e9a014cccf005900160028062804f001409a4025800a2372011c005125100860028964803f0014512401d800a148a00dc18711bd005e0308c38802b04e473840138822103c178400f830e002636480058d86001446f86910012001436381a10d8622fc00782d5118e4d843df8495102622d4997851906aa0e9416e850111a9003e007800511320024211855525fa004c3ef8e57062a0dbc45682108027001400988b50d8e437c0d040139efe0022007c00f000a09b4307800909ca22bc00e8e6111224b1a007c0050cfe09b434880090d8e06844639361102620443af800f265e0d5445f8495051e23540128014801f001436381a1118e22d43df88be8013003c004804f000a0032007c00515350026361800511be013c0028009119a001436381a1001e22bc45a88bf0b8e398c1aa866b210207bc46a400f8c1e1b1c0d0800f0a5229643d9849709fe16f43e088150f7a189c23b8629082a001444c82c71e3a227a007c005117d002636381a10bde11ec004852900b1002646680058d8e06841968355001e00140048013009e006c00b851d2101006e4e980451345005e004800f0d8e068483580170a52140a00bc6c70342003c3078009002641ac40a87bd263611ec0028017123205ec1bf801a80270024002800f065a0d5436381a111a2004c01192dd004e007c0d0835511a20084013c9a3139a250c33f82e1023641440ba81910d76274400381bf2332012a011c32d06aa23440048005001e1b1c0d0837f0046268c4e689430cfe0b8408d905102ea064435d8e6113a1008e1bf832d06aa234400786c70342008c00fc93f003e3c52011c6c70342003c010c47d003f2b9440a4013865a0d544688009000a003c30786c70342007c1bf8013004216bc96a87f51bba05d40c882df1cc22442010c60f11f624fc33f82c725163bbc98d401f865a0d544688009000a003c30786c70342004c23d801f11f619fc0578eed102a1e343de8dd6803f1b1c0d0800f0c1e0014196835511a2004c23d8009003611f440a87bd26360b1400f89090f7e244496b800716de093c2e0401f865a0d540028009001e183c46880130d8e068423d801b15121ea448487bf1222001c730905f0675006e057835d173a1ea47074013934618b4480400980260cb41aa800f000a2344004836f0d86004c19683550d8e003c00288d118864b7400d801d9ce21ab405d401b80360dcc4d8401b83424d843df88110ebe242466189a68027013c002800f0d8e068400985290012140c78d4013801e0dcc00b400986e6268a002c32d06aa4cbc027800f0d8e0684361801f000a071c0098c43001201144d386bb136100264f186bb13e5001600f832d06aa4cbc027800f0d8e0684361801b1886007400281750012005c08d8952801301144bf89a6800b)) (q (ReplayFast.packedGroup 2 0xe340008f8b061e4dc46964007801e076c0078139184e001c0078139005a00240d981b70006005400680770022300c7bc8107063a0f32008c09d054a007c03c84eb05e100260078015000600440038013012e0022009c00f0272309a006c00f03ba0034008c00f02722f42006c00f027203ec613807f00fa) (ReplayFast.packedGroup 1 0x1400781db0002001c6db80010016003a000c00f0d8a14c401380072332003c0ed800723f20bc42438003001e076c09c82f109aa40cc5c984630386))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29597 : (runProg 6 (evenMask 217) (s29597,get4 s29597 0) p29597).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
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
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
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
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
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
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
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
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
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
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h27 h46 h52 h56 h60 h64 h78 h79 h91 h94 h96 h103 h106 h111 h124 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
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
  have u53 := Z2719
  have u117 := Z2720
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s29597 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3874,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z897,(R (R Z5815 u60 60) u124 124),Z897,Z897⟩,⟨(R u68 Z1851 68),Z7048,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2785 117),Z7700,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z171 68),(R (R Z4699 u60 60) u124 124),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1108,(R Z6193 u94 94),Z1108,Z1108⟩,⟨(R u56 Z2050 56),(R Z7164 u111 111),(R u56 Z2050 56),(R u56 Z2050 56)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u68 Z377 68),(R (R Z5135 u60 60) u124 124),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1317,(R Z6546 u94 94),Z1317,Z1317⟩,⟨(R Z2318 u46 46),(R Z7349 u46 46),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3412⟩,⟨⟨(R u79 Z639 79),(R (R Z5387 u60 60) u124 124),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u96 Z1588 96),(R Z6796 u94 94),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2602,(R (R Z7484 u46 46) u52 52),Z2602,Z2602⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R (R Z4038 u60 60) u78 78) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z956,(R (R Z5867 u60 60) u124 124),Z956,Z956⟩,⟨(R u117 (R u103 Z1909 103) 117),Z7074,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2847 117),(R (R Z7757 u52 52) u94 94),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4783 u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1146,Z6298,Z1146,Z1146⟩,⟨(R u121 Z2126 121),(R Z7199 u111 111),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u65 Z431 65),(R (R Z5180 u60 60) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u27 Z1349 27),(R Z6646 u52 52),(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨(R Z2398 u78 78),(R Z7389 u111 111),(R Z2398 u78 78),(R Z2398 u78 78)⟩,Z3470⟩,⟨⟨(R Z674 u46 46),Z5523,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u1 Z1674 1),(R Z6842 u94 94),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2659,(R (R Z7527 u46 46) u94 94),Z2659,Z2659⟩,Z3725⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4384 u106 106),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1006 68),Z6006,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1963,Z7098,Z1963,Z1963⟩,⟨(R u57 Z2929 57),(R Z7810 u52 52),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z277,(R (R Z4867 u78 78) u106 106),Z277,Z277⟩,⟨Z1180,Z6366,Z1180,Z1180⟩,⟨Z2204,(R Z7249 u94 94),Z2204,Z2204⟩,(R u128 Z3293 128)⟩,⟨⟨Z523,Z5234,Z523,Z523⟩,⟨Z1470,Z6732,Z1470,Z1470⟩,⟨(R (R Z2480 u46 46) u64 64),Z7429,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3539⟩,⟨⟨(R (R u79 Z755 79) u111 111),(R (R Z5574 u60 60) u124 124),(R (R u79 Z755 79) u111 111),(R (R u79 Z755 79) u111 111)⟩,⟨Z1739,Z6892,Z1739,Z1739⟩,⟨(R u53 Z2726 53),(R (R Z7594 u94 94) u111 111),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3762⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4612 u60 60) u124 124),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1062 117),Z6110,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u103 Z2009 103),(R Z7132 u94 94),(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u4 Z339 4),(R Z4903 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z6466,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2243,Z7301,Z2243,Z2243⟩,Z3353⟩,⟨⟨(R u68 Z577 68),Z5305,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1510,Z6764,Z1510,Z1510⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z7451 u52 52) u94 94),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3593⟩,⟨⟨(R u65 Z840 65),(R Z5760 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u103 Z1796 103),Z6964,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u117 Z2748 117),(R Z7647 u94 94),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3878,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z905,(R (R Z5829 u60 60) u124 124),Z905,Z905⟩,⟨(R u68 Z1859 68),Z7057,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2789 117),(R Z7720 u111 111),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z175,(R (R Z4724 u60 60) u124 124),Z175,Z175⟩,⟨Z1121,Z6210,Z1121,Z1121⟩,⟨(R u103 Z2060 103),Z7177,(R u103 Z2060 103),(R u103 Z2060 103)⟩,(R u121 Z3037 121)⟩,⟨⟨Z387,(R (R (R Z5154 u60 60) u106 106) u124 124),Z387,Z387⟩,⟨Z1330,(R (R Z6556 u46 46) u94 94),Z1330,Z1330⟩,⟨Z2330,(R Z7357 u94 94),Z2330,Z2330⟩,Z3418⟩,⟨⟨Z645,(R (R Z5394 u60 60) u124 124),Z645,Z645⟩,⟨(R u79 Z1595 79),Z6809,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2611,(R Z7502 u94 94),Z2611,Z2611⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4178 u60 60) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z968 u91 91),(R Z5947 u52 52),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u117 Z1917 117),(R Z7079 u111 111),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R (R u56 (R Z2881 u52 52) 56) u64 64),(R (R (R Z7763 u46 46) u94 94) u111 111),(R (R u56 (R Z2881 u52 52) 56) u64 64),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩⟩,⟨⟨Z228,(R (R (R Z4796 u60 60) u78 78) u124 124),Z228,Z228⟩,⟨Z1153,(R Z6310 u94 94),Z1153,Z1153⟩,⟨(R Z2157 u46 46),Z7221,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R Z3183 u46 46)⟩,⟨⟨Z459,(R (R Z5190 u60 60) u124 124),Z459,Z459⟩,⟨Z1394,(R Z6678 u111 111),Z1394,Z1394⟩,⟨Z2404,(R Z7409 u52 52),Z2404,Z2404⟩,Z3475⟩,⟨⟨(R u79 Z733 79),(R Z5550 u106 106),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u65 Z1698 65),(R (R Z6846 u52 52) u94 94),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2665,(R Z7568 u94 94),Z2665,Z2665⟩,Z3732⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4416,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1013 68),(R Z6022 u52 52),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1967,(R Z7108 u94 94),Z1967,Z1967⟩,⟨(R u121 Z2933 121),(R (R Z7837 u46 46) u111 111),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),(R Z4875 u78 78),(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨(R u56 Z1189 56),Z6406,(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2223,(R (R Z7253 u46 46) u94 94),Z2223,Z2223⟩,(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩,⟨⟨Z546,(R Z5276 u106 106),Z546,Z546⟩,⟨Z1485,Z6736,Z1485,Z1485⟩,⟨(R u128 Z2494 128),Z7438,(R u128 Z2494 128),(R u128 Z2494 128)⟩,Z3548⟩,⟨⟨Z771,(R (R Z5585 u60 60) u124 124),Z771,Z771⟩,⟨Z1761,Z6911,Z1761,Z1761⟩,⟨(R u53 Z2732 53),(R Z7602 u111 111),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4639 u60 60) u124 124),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1069 117),Z6126,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u103 Z2022 103),Z7139,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u4 Z346 4),Z5074,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1279 121),(R Z6486 u52 52),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2268 u60 60),(R Z7305 u52 52),(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3372⟩,⟨⟨(R u68 Z586 68),Z5312,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1520,Z6773,Z1520,Z1520⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7462,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3599⟩,⟨⟨(R u65 Z851 65),(R Z5773 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u103 Z1803 103),(R Z6978 u46 46),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2753,(R Z7656 u46 46),Z2753,Z2753⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3882,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z914,(R (R Z5840 u60 60) u124 124),Z914,Z914⟩,⟨(R u68 Z1864 68),(R Z7064 u46 46),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u56 (R u53 Z2810 53) 56),(R Z7736 u94 94),(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩⟩,⟨⟨(R u1 Z192 1),(R Z4751 u78 78),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R Z1126 u94 94),(R Z6226 u52 52),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2082 u120 120),Z7188,(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u65 Z415 65),(R (R Z5162 u60 60) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1337 u94 94),Z6578,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2346,Z7364,Z2346,Z2346⟩,Z3425⟩,⟨⟨Z655,Z5402,Z655,Z655⟩,⟨(R u128 (R u96 Z1642 96) 128),Z6823,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2639,Z7513,Z2639,Z2639⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4242 u60 60) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z976 4),Z5966,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1949 u46 46),Z7086,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2917 57),(R Z7783 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z249,(R Z4824 u78 78),Z249,Z249⟩,⟨Z1162,(R Z6334 u46 46),Z1162,Z1162⟩,⟨(R Z2162 u46 46),Z7232,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3211⟩,⟨⟨(R Z487 u78 78),Z5196,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u96 Z1431 96),(R (R Z6694 u46 46) u52 52),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2454,Z7418,Z2454,Z2454⟩,Z3498⟩,⟨⟨(R u79 Z739 79),(R (R Z5556 u60 60) u124 124),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1723,(R Z6854 u52 52),Z1723,Z1723⟩,⟨(R Z2715 u120 120),(R Z7578 u94 94),(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3738⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4506,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1023,Z6054,Z1023,Z1023⟩,⟨Z1971,Z7119,Z1971,Z1971⟩,(R u121 Z2937 121)⟩,⟨⟨Z310,(R (R (R Z4886 u60 60) u78 78) u124 124),Z310,Z310⟩,⟨(R u96 Z1213 96),Z6422,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2235,(R Z7261 u46 46),Z2235,Z2235⟩,Z3327⟩,⟨⟨(R u4 Z555 4),Z5284,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1497 u94 94),Z6742,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2498,(R Z7442 u52 52),Z2498,Z2498⟩,Z3575⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R (R Z5677 u60 60) u124 124),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨Z1765,Z6933,Z1765,Z1765⟩,⟨(R u117 Z2738 117),(R (R Z7630 u52 52) u111 111),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3787⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4664 u60 60) u124 124),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1088,Z6146,Z1088,Z1088⟩,⟨(R (R u103 Z2027 103) u111 111),(R Z7143 u52 52),(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u4 Z353 4),Z5081,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1299,Z6510,Z1299,Z1299⟩,⟨(R Z2290 u106 106),Z7321,(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3378⟩,⟨⟨(R u68 Z592 68),(R (R Z5337 u60 60) u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u27 Z1564 27),Z6782,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2581 u52 52),Z7474,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3613⟩,⟨⟨Z879,(R (R (R Z5787 u60 60) u106 106) u124 124),Z879,Z879⟩,⟨Z1818,(R (R Z6999 u52 52) u94 94),Z1818,Z1818⟩,⟨(R u56 (R u53 Z2757 53) 56),(R (R Z7683 u46 46) u52 52),(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3886,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u27 Z926 27),Z5856,(R u27 Z926 27),(R u27 Z926 27)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z7070,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u117 Z2843 117),(R (R Z7745 u94 94) u111 111),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z207 65),(R (R (R Z4765 u60 60) u78 78) u124 124),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1134,(R Z6254 u94 94),Z1134,Z1134⟩,⟨(R u57 Z2095 57),Z7194,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u65 Z424 65),(R (R Z5169 u60 60) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u27 Z1343 27),Z6630,(R u27 Z1343 27),(R u27 Z1343 27)⟩,⟨Z2382,Z7383,Z2382,Z2382⟩,Z3441⟩,⟨⟨Z663,Z5411,Z663,Z663⟩,⟨(R u128 (R u96 Z1652 96) 128),Z6834,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2647,(R Z7522 u94 94),Z2647,Z2647⟩,Z3710⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4252,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z987 4),Z5986,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1957,(R Z7091 u46 46),Z1957,Z1957⟩,⟨(R u57 Z2922 57),Z7797,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z264,(R Z4848 u78 78),Z264,Z264⟩,⟨Z1176,Z6350,Z1176,Z1176⟩,⟨Z2195,Z7242,Z2195,Z2195⟩,(R Z3233 u64 64)⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z5207,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1450,Z6718,Z1450,Z1450⟩,⟨Z2472,(R Z7424 u94 94),Z2472,Z2472⟩,Z3527⟩,⟨⟨(R u79 Z748 79),Z5564,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1734,Z6887,Z1734,Z1734⟩,⟨(R u53 Z2721 53),(R Z7588 u94 94),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3753⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R (R Z4580 u60 60) u106 106) u124 124),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u117 Z1053 117),Z6078,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1975,(R Z7126 u52 52),Z1975,Z1975⟩,(R u121 Z2941 121)⟩,⟨⟨(R u103 Z323 103),(R (R (R Z4895 u60 60) u78 78) u124 124),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨(R Z1231 u120 120),(R Z6454 u94 94),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2239,Z7295,Z2239,Z2239⟩,Z3339⟩,⟨⟨(R u4 Z563 4),Z5297,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1506,(R Z6754 u94 94),Z1506,Z1506⟩,⟨Z2507,(R Z7447 u94 94),Z2507,Z2507⟩,Z3583⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z5697,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R Z1790 u39 39),Z6940,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u117 Z2743 117),(R Z7643 u94 94),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4690,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1100,Z6174,Z1100,Z1100⟩,⟨(R u56 Z2042 56),(R Z7149 u111 111),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z2999⟩,⟨⟨(R u68 Z367 68),Z5106,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1305,(R Z6534 u94 94),Z1305,Z1305⟩,⟨(R (R Z2294 u106 106) u124 124),Z7334,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3385⟩,⟨⟨(R Z622 u15 15),Z5362,(R Z622 u15 15),(R Z622 u15 15)⟩,⟨(R u96 Z1581 96),Z6788,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2598,(R Z7479 u46 46),Z2598,Z2598⟩,Z3635⟩,⟨⟨Z888,(R (R Z5804 u60 60) u124 124),Z888,Z888⟩,⟨(R u4 Z1831 4),Z7042,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2761 53),(R (R Z7693 u46 46) u94 94),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3875,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z899,(R (R Z5820 u60 60) u124 124),Z899,Z899⟩,⟨(R u68 Z1853 68),(R Z7049 u46 46),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2786 117),(R Z7701 u46 46),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z172 68),Z4706,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1114,(R Z6194 u94 94),Z1114,Z1114⟩,⟨(R Z2052 u39 39),(R (R Z7167 u46 46) u111 111),(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u68 Z378 68),Z5136,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1322,(R Z6549 u94 94),Z1322,Z1322⟩,⟨(R Z2319 u46 46),(R Z7350 u111 111),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3413⟩,⟨⟨(R u79 Z640 79),Z5388,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u96 (R u79 Z1589 79) 96),Z6800,(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨Z2607,(R (R Z7486 u52 52) u111 111),Z2607,Z2607⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4040 u60 60) u78 78) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z964 u91 91),Z5868,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z7076,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R (R Z7759 u46 46) u94 94),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4785 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1148,Z6302,Z1148,Z1148⟩,⟨(R u121 Z2128 121),Z7209,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z3180 u64 64)⟩,⟨⟨Z436,(R (R Z5184 u60 60) u124 124),Z436,Z436⟩,⟨(R u27 Z1358 27),Z6654,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R (R Z2399 u78 78) u106 106),(R (R Z7392 u46 46) u111 111),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,Z3471⟩,⟨⟨(R Z676 u46 46),(R (R Z5529 u60 60) u124 124),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u65 Z1689 65),(R Z6843 u94 94),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2660,(R (R Z7528 u94 94) u111 111),Z2660,Z2660⟩,Z3726⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4388,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1008 68),Z6010,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1964,Z7101,Z1964,Z1964⟩,⟨(R u121 Z2930 121),(R (R Z7812 u46 46) u111 111),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4868 u78 78),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1181,Z6378,Z1181,Z1181⟩,⟨Z2207,(R Z7250 u94 94),Z2207,Z2207⟩,(R u128 (R u96 Z3294 96) 128)⟩,⟨⟨(R u79 Z526 79),(R (R Z5255 u60 60) u124 124),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1471,Z6733,Z1471,Z1471⟩,⟨Z2491,(R Z7431 u111 111),Z2491,Z2491⟩,Z3540⟩,⟨⟨(R (R u79 Z756 79) u111 111),Z5576,(R (R u79 Z756 79) u111 111),(R (R u79 Z756 79) u111 111)⟩,⟨Z1744,Z6893,Z1744,Z1744⟩,⟨(R u53 Z2728 53),Z7599,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3763⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4616,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1064 117),Z6114,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u103 Z2010 103),(R (R Z7133 u46 46) u94 94),(R u103 Z2010 103),(R u103 Z2010 103)⟩,Z2946⟩,⟨⟨(R u4 Z340 4),Z5059,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1268 121),Z6470,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2264,Z7302,Z2264,Z2264⟩,Z3355⟩,⟨⟨(R u68 Z580 68),Z5306,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1517,Z6767,Z1517,Z1517⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7455,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3594⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5765 u60 60) u106 106) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u103 Z1797 103),(R Z6967 u46 46),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u117 Z2750 117),(R (R Z7648 u46 46) u94 94),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3879,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z908,Z5831,Z908,Z908⟩,⟨(R u68 Z1860 68),(R Z7058 u94 94),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2806,(R Z7724 u111 111),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4726 u60 60) u124 124),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1123 u94 94),Z6214,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u103 Z2061 103),(R Z7178 u94 94),(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u1 Z389 1),(R Z5156 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1334,(R (R Z6557 u94 94) u111 111),Z1334,Z1334⟩,⟨(R Z2342 u111 111),(R (R Z7358 u46 46) u94 94),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3420⟩,⟨⟨(R Z650 u78 78),Z5395,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u96 Z1637 96),Z6813,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2613,Z7507,Z2613,Z2613⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4182,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z969 u91 91),Z5954,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1924,(R Z7080 u52 52),Z1924,Z1924⟩,⟨(R (R u56 Z2883 56) u64 64),(R (R (R Z7764 u46 46) u52 52) u94 94),(R (R u56 Z2883 56) u64 64),(R (R u56 Z2883 56) u64 64)⟩⟩,⟨⟨Z242,(R Z4797 u78 78),Z242,Z242⟩,⟨Z1155,Z6314,Z1155,Z1155⟩,⟨(R Z2158 u46 46),(R Z7223 u46 46),(R Z2158 u46 46),(R Z2158 u46 46)⟩,(R u128 Z3196 128)⟩,⟨⟨Z461,(R (R Z5191 u60 60) u124 124),Z461,Z461⟩,⟨(R u27 Z1396 27),(R Z6682 u52 52),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2407,Z7411,Z2407,Z2407⟩,Z3489⟩,⟨⟨(R u79 Z734 79),Z5551,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u65 Z1700 65),Z6850,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2695,Z7572,Z2695,Z2695⟩,Z3733⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4420,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1015 68),Z6034,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1968,Z7109,Z1968,Z1968⟩,⟨(R u121 Z2934 121),(R (R Z7838 u46 46) u52 52),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z304 u39 39),(R Z4876 u78 78),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u56 Z1192 56),(R Z6409 u94 94),(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨Z2224,(R (R Z7254 u94 94) u111 111),Z2224,Z2224⟩,Z3317⟩,⟨⟨(R u4 Z548 4),Z5277,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1487,(R Z6738 u94 94),Z1487,Z1487⟩,⟨Z2495,Z7439,Z2495,Z2495⟩,Z3550⟩,⟨⟨Z773,Z5586,Z773,Z773⟩,⟨(R Z1762 u106 106),Z6919,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2735 53),Z7618,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4661 u60 60) u124 124),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1070,(R Z6129 u94 94),Z1070,Z1070⟩,⟨(R (R u103 Z2024 103) u111 111),Z7140,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u4 Z347 4),Z5076,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1280 121),(R Z6493 u94 94),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2273,(R Z7310 u94 94),Z2273,Z2273⟩,Z3373⟩,⟨⟨(R u68 Z587 68),(R Z5330 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1522 u32 32),Z6774,(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨Z2560,Z7463,Z2560,Z2560⟩,Z3601⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5776 u60 60) u106 106) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1805,(R Z6992 u94 94),Z1805,Z1805⟩,⟨(R u56 (R u53 Z2754 53) 56),(R Z7657 u111 111),(R u56 (R u53 Z2754 53) 56),(R u56 (R u53 Z2754 53) 56)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3883,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z915,(R (R Z5844 u60 60) u124 124),Z915,Z915⟩,⟨Z1865,(R Z7065 u111 111),Z1865,Z1865⟩,⟨(R u53 Z2817 53),(R (R Z7737 u46 46) u94 94),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z193 1),(R Z4752 u78 78),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R Z1127 u94 94),Z6234,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2083,Z7189,Z2083,Z2083⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u65 Z418 65),Z5163,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1338,(R Z6588 u46 46),Z1338,Z1338⟩,⟨(R Z2347 u111 111),Z7365,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3427⟩,⟨⟨Z657,(R (R Z5405 u60 60) u124 124),Z657,Z657⟩,⟨(R u96 Z1649 96),Z6824,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2644,Z7516,Z2644,Z2644⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4244 u60 60) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z978 4),Z5970,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1952,Z7087,Z1952,Z1952⟩,⟨(R u57 Z2918 57),(R Z7787 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z250,(R Z4825 u78 78),Z250,Z250⟩,⟨Z1167,(R Z6336 u46 46),Z1167,Z1167⟩,⟨Z2189,(R Z7238 u94 94),Z2189,Z2189⟩,Z3230⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z5199,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u96 Z1432 96),(R (R Z6702 u52 52) u111 111),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2459,(R Z7419 u46 46),Z2459,Z2459⟩,Z3501⟩,⟨⟨(R u79 Z742 79),Z5558,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1724,(R Z6874 u46 46),Z1724,Z1724⟩,⟨(R Z2716 u124 124),Z7582,(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4556 u106 106),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1027 53),(R Z6061 u94 94),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1972,Z7122,Z1972,Z1972⟩,(R u121 Z2938 121)⟩,⟨⟨(R u79 Z315 79),(R Z4888 u78 78),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R u96 Z1216 96),Z6426,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z2236 u111 111),(R Z7262 u111 111),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3331⟩,⟨⟨(R u4 Z557 4),(R (R Z5289 u60 60) u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1498 u94 94),(R Z6744 u46 46),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u128 Z2499 128),(R Z7444 u94 94),(R u128 Z2499 128),(R u128 Z2499 128)⟩,Z3577⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z5684 u60 60) u124 124),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R Z1787 u39 39),Z6934,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u117 Z2740 117),(R Z7633 u94 94),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4674,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1090,Z6150,Z1090,Z1090⟩,⟨(R (R u103 Z2028 103) u111 111),Z7145,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u68 Z361 68),(R (R Z5085 u60 60) u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1300,Z6514,Z1300,Z1300⟩,⟨(R (R Z2291 u106 106) u124 124),Z7323,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3380⟩,⟨⟨Z595,Z5338,Z595,Z595⟩,⟨(R u27 Z1566 27),(R Z6783 u94 94),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2582 u52 52),(R Z7475 u46 46),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3620⟩,⟨⟨Z882,(R (R Z5793 u60 60) u124 124),Z882,Z882⟩,⟨(R u4 Z1822 4),(R Z7005 u46 46),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2758 53),(R Z7688 u94 94),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3978 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u27 Z935 27),(R (R Z5860 u60 60) u124 124),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u117 Z1903 117),Z7071,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7754 u94 94),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4766 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1135,Z6270,Z1135,Z1135⟩,⟨(R u121 Z2121 121),Z7196,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u65 Z427 65),Z5171,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u27 Z1346 27),Z6634,(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨Z2388,(R Z7384 u46 46),Z2388,Z2388⟩,Z3452⟩,⟨⟨Z664,(R (R Z5415 u60 60) u124 124),Z664,Z664⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z6835 u46 46),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2648,(R Z7523 u94 94),Z2648,Z2648⟩,Z3712⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4302 u60 60) u124 124),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z999 68),(R Z5989 u94 94),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1959,(R Z7093 u52 52),Z1959,Z1959⟩,⟨(R u57 Z2926 57),Z7798,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z270,(R (R Z4859 u78 78) u106 106),Z270,Z270⟩,⟨Z1177,Z6358,Z1177,Z1177⟩,⟨Z2196,Z7243,Z2196,Z2196⟩,(R Z3234 u64 64)⟩,⟨⟨Z493,Z5226,Z493,Z493⟩,⟨Z1455,(R Z6721 u94 94),Z1455,Z1455⟩,⟨(R (R Z2475 u46 46) u64 64),Z7426,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3530⟩,⟨⟨(R u79 Z752 79),Z5565,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1735,Z6888,Z1735,Z1735⟩,⟨(R u53 Z2722 53),(R Z7591 u94 94),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3754⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z4584 u106 106),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u117 Z1056 117),(R Z6086 u46 46),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1976,(R Z7128 u94 94),Z1976,Z1976⟩,(R u121 Z2942 121)⟩,⟨⟨(R u103 (R u79 Z327 79) 103),(R Z4897 u78 78),(R u103 (R u79 Z327 79) 103),(R u103 (R u79 Z327 79) 103)⟩,⟨Z1235,(R Z6455 u94 94),Z1235,Z1235⟩,⟨(R Z2240 u111 111),Z7296,(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3341⟩,⟨⟨(R u4 Z564 4),(R (R Z5300 u60 60) u124 124),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1507,Z6758,Z1507,Z1507⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7448 u94 94),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3585⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R (R Z5705 u60 60) u124 124),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R Z1791 u39 39),(R Z6944 u52 52),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u117 Z2744 117),(R Z7644 u94 94),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3809⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4692,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1101,Z6182,Z1101,Z1101⟩,⟨(R u56 Z2044 56),(R Z7150 u52 52),(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u68 Z371 68),(R (R Z5112 u60 60) u124 124),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1310,(R Z6537 u94 94),Z1310,Z1310⟩,⟨Z2295,(R Z7343 u94 94),Z2295,Z2295⟩,Z3386⟩,⟨⟨(R Z623 u15 15),(R (R (R Z5379 u60 60) u106 106) u124 124),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u96 (R u79 Z1582 79) 96),(R Z6789 u46 46),(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨Z2599,(R Z7480 u111 111),Z2599,Z2599⟩,Z3637⟩,⟨⟨Z889,(R (R Z5808 u60 60) u124 124),Z889,Z889⟩,⟨(R u4 Z1833 4),(R Z7043 u94 94),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2762 53),(R (R Z7694 u94 94) u111 111),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3876,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z901,Z5822,Z901,Z901⟩,⟨(R u68 Z1854 68),Z7053,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2787 117),(R Z7702 u111 111),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z173 68),Z4708,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1115,(R Z6196 u94 94),Z1115,Z1115⟩,⟨(R u103 Z2057 103),(R (R Z7168 u46 46) u52 52),(R u103 Z2057 103),(R u103 Z2057 103)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u68 Z379 68),Z5137,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1328,(R Z6550 u94 94),Z1328,Z1328⟩,⟨(R Z2320 u46 46),(R Z7353 u94 94),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3415⟩,⟨⟨(R u79 Z641 79),Z5389,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u79 Z1593 79),Z6801,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2608,(R Z7499 u52 52),Z2608,Z2608⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4048 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z966,(R (R Z5872 u60 60) u124 124),Z966,Z966⟩,⟨(R u117 (R u103 Z1913 103) 117),Z7077,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u56 Z2869 56),(R (R Z7760 u94 94) u111 111),(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4793 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1151,Z6306,Z1151,Z1151⟩,⟨(R Z2131 u106 106),(R Z7217 u94 94),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨Z440,Z5185,Z440,Z440⟩,⟨(R u27 Z1363 27),(R Z6662 u111 111),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z7401 u94 94),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,Z3472⟩,⟨⟨(R Z677 u46 46),(R Z5542 u106 106),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u65 Z1692 65),(R (R Z6844 u46 46) u94 94),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2661,(R (R Z7561 u46 46) u111 111),Z2661,Z2661⟩,Z3727⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4396,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1010 68),(R Z6014 u46 46),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1965,(R Z7103 u46 46),Z1965,Z1965⟩,⟨(R u121 Z2931 121),(R Z7833 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4869 u78 78),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1182,(R Z6394 u52 52),Z1182,Z1182⟩,⟨Z2217,(R Z7251 u94 94),Z2217,Z2217⟩,(R u128 (R u96 Z3300 96) 128)⟩,⟨⟨(R u79 Z532 79),Z5257,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1472,Z6734,Z1472,Z1472⟩,⟨(R u128 Z2492 128),(R Z7432 u52 52),(R u128 Z2492 128),(R u128 Z2492 128)⟩,Z3543⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R Z5578 u60 60) u124 124),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1750,Z6904,Z1750,Z1750⟩,⟨(R u53 Z2729 53),Z7600,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3775⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4637 u60 60) u124 124),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1065 117),Z6118,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u103 Z2013 103),(R (R Z7134 u94 94) u111 111),(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u4 Z341 4),(R (R Z5070 u60 60) u124 124),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1270 121),Z6474,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2266 u60 60),(R Z7303 u46 46),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3357⟩,⟨⟨(R u68 Z581 68),(R (R Z5310 u60 60) u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1518,Z6768,Z1518,Z1518⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7457 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3595⟩,⟨⟨(R u65 Z845 65),(R Z5766 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1799,(R Z6972 u94 94),Z1799,Z1799⟩,⟨(R u117 Z2751 117),(R (R Z7649 u94 94) u111 111),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3880,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z911,(R (R Z5835 u60 60) u124 124),Z911,Z911⟩,⟨(R u68 Z1862 68),Z7059,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u56 (R u53 Z2807 53) 56),(R Z7733 u94 94),(R u56 (R u53 Z2807 53) 56),(R u56 (R u53 Z2807 53) 56)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4728 u60 60) u124 124),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1124 u94 94),(R Z6218 u46 46),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u103 Z2065 103),Z7182,(R u103 Z2065 103),(R u103 Z2065 103)⟩,(R (R Z3050 u91 91) u124 124)⟩,⟨⟨(R u1 Z392 1),Z5157,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1335 u94 94),(R (R Z6561 u52 52) u94 94),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R Z2344 u111 111),(R (R Z7359 u94 94) u111 111),(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3422⟩,⟨⟨Z653,Z5396,Z653,Z653⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z6819 u94 94),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R Z2634 u52 52),(R Z7509 u111 111),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4188,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z970,Z5958,Z970,Z970⟩,⟨Z1937,Z7083,Z1937,Z1937⟩,⟨(R u57 Z2914 57),(R (R (R Z7766 u52 52) u94 94) u111 111),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z243,(R Z4798 u78 78),Z243,Z243⟩,⟨Z1160,Z6326,Z1160,Z1160⟩,⟨(R Z2159 u46 46),(R Z7225 u52 52),(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u128 Z3198 128)⟩,⟨⟨Z462,Z5192,Z462,Z462⟩,⟨(R u27 Z1397 27),(R (R Z6690 u46 46) u111 111),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2413,Z7412,Z2413,Z2413⟩,Z3493⟩,⟨⟨(R u79 Z736 79),Z5552,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1706,(R Z6852 u46 46),Z1706,Z1706⟩,⟨(R (R Z2713 u120 120) u124 124),(R Z7574 u46 46),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4502 u60 60) u124 124),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1016 68),Z6042,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1969,Z7112,Z1969,Z1969⟩,⟨(R u121 Z2935 121),(R (R Z7843 u46 46) u111 111),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),(R (R (R Z4880 u60 60) u78 78) u124 124),(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨(R Z1203 u32 32),(R Z6410 u94 94),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2225,(R (R Z7255 u52 52) u94 94),Z2225,Z2225⟩,Z3319⟩,⟨⟨(R u4 Z551 4),(R (R Z5282 u60 60) u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1495 u94 94),Z6739,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u128 Z2496 128),(R Z7440 u46 46),(R u128 Z2496 128),(R u128 Z2496 128)⟩,Z3568⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R (R Z5669 u60 60) u106 106) u124 124),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R Z1763 u106 106),Z6921,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2736 53),(R Z7620 u111 111),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4662 u60 60) u124 124),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1076,(R Z6130 u94 94),Z1076,Z1076⟩,⟨(R (R u103 Z2025 103) u111 111),(R Z7141 u46 46),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u4 Z351 4),Z5079,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1282 u91 91),(R Z6494 u94 94),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2275,Z7314,Z2275,Z2275⟩,Z3375⟩,⟨⟨(R u68 Z589 68),Z5331,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1526 u32 32),(R Z6775 u46 46),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨Z2579,Z7468,Z2579,Z2579⟩,Z3602⟩,⟨⟨Z859,(R (R (R Z5780 u60 60) u106 106) u124 124),Z859,Z859⟩,⟨(R u103 Z1808 103),(R Z6994 u94 94),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u56 (R u53 Z2755 53) 56),(R Z7675 u111 111),(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3884,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z916,(R (R Z5850 u60 60) u124 124),Z916,Z916⟩,⟨Z1871,(R Z7066 u52 52),Z1871,Z1871⟩,⟨(R u53 Z2819 53),(R (R Z7738 u94 94) u111 111),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4754 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1128 u94 94),Z6246,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2086 57),Z7191,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u65 Z421 65),Z5164,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1339 u94 94),(R Z6594 u52 52),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2376,(R Z7366 u46 46),Z2376,Z2376⟩,Z3428⟩,⟨⟨Z658,(R (R Z5409 u60 60) u124 124),Z658,Z658⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z6826 u111 111),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2645,(R Z7518 u46 46),Z2645,Z2645⟩,Z3696⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4248,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z982 4),Z5974,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1954,Z7088,Z1954,Z1954⟩,⟨(R u57 Z2920 57),(R (R Z7791 u46 46) u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z251,(R (R (R Z4846 u60 60) u78 78) u124 124),Z251,Z251⟩,⟨Z1172,(R Z6338 u111 111),Z1172,Z1172⟩,⟨Z2190,Z7240,Z2190,Z2190⟩,Z3231⟩,⟨⟨(R Z490 u106 106),(R (R Z5205 u60 60) u124 124),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R (R Z1444 u91 91) u124 124),Z6716,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2461,(R Z7420 u111 111),Z2461,Z2461⟩,Z3503⟩,⟨⟨(R u79 Z743 79),Z5559,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1726,(R (R Z6878 u46 46) u111 111),Z1726,Z1726⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z7584 u46 46),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,Z3741⟩⟩,⟨⟨⟨(R u4 Z143 4),(R (R (R Z4577 u60 60) u106 106) u124 124),(R u4 Z143 4),(R u4 Z143 4)⟩,⟨(R u53 Z1032 53),(R Z6062 u94 94),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1973,Z7123,Z1973,Z1973⟩,(R u121 Z2939 121)⟩,⟨⟨(R u103 (R u79 Z316 79) 103),(R (R (R Z4891 u60 60) u78 78) u124 124),(R u103 (R u79 Z316 79) 103),(R u103 (R u79 Z316 79) 103)⟩,⟨(R u96 Z1219 96),(R Z6442 u52 52),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R Z2237 u111 111),(R Z7280 u111 111),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3333⟩,⟨⟨(R u4 Z560 4),Z5291,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1499,(R Z6745 u111 111),Z1499,Z1499⟩,⟨(R u128 Z2500 128),(R Z7445 u94 94),(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3579⟩,⟨⟨(R Z784 u32 32),(R (R Z5690 u60 60) u124 124),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R Z1788 u39 39),(R Z6936 u94 94),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u117 Z2741 117),Z7637,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3792⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4681 u60 60) u124 124),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1093,(R Z6154 u46 46),Z1093,Z1093⟩,⟨(R (R u103 Z2029 103) u111 111),Z7146,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u68 Z365 68),Z5086,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1301,(R Z6526 u52 52),Z1301,Z1301⟩,⟨(R (R Z2292 u106 106) u124 124),Z7326,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3382⟩,⟨⟨Z599,Z5339,Z599,Z599⟩,⟨Z1568,Z6784,Z1568,Z1568⟩,⟨(R Z2583 u52 52),(R Z7476 u111 111),(R Z2583 u52 52),(R Z2583 u52 52)⟩,Z3632⟩,⟨⟨Z885,Z5795,Z885,Z885⟩,⟨(R u4 Z1825 4),(R Z7006 u111 111),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2759 53),(R Z7691 u94 94),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3987 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z940,(R (R Z5861 u60 60) u124 124),Z940,Z940⟩,⟨(R u117 Z1905 117),(R Z7072 u94 94),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2845 117),(R (R Z7755 u46 46) u94 94),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4767 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1137,(R Z6280 u46 46),Z1137,Z1137⟩,⟨(R u121 Z2123 121),Z7197,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u65 Z428 65),(R (R Z5175 u60 60) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u27 Z1347 27),(R Z6638 u46 46),(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z7385 u111 111),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,Z3456⟩,⟨⟨Z666,(R (R Z5416 u60 60) u124 124),Z666,Z666⟩,⟨(R u1 Z1663 1),(R Z6839 u94 94),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2649,(R Z7525 u94 94),Z2649,Z2649⟩,Z3713⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4310,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1002 68),(R Z5990 u94 94),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1961,Z7096,Z1961,Z1961⟩,⟨(R u57 Z2927 57),(R Z7801 u52 52),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4862 u78 78) u106 106),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1178,(R Z6361 u94 94),Z1178,Z1178⟩,⟨Z2198,(R Z7244 u46 46),Z2198,Z2198⟩,Z3237⟩,⟨⟨(R Z515 u15 15),Z5228,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1459,Z6722,Z1459,Z1459⟩,⟨(R (R Z2477 u46 46) u64 64),Z7427,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3531⟩,⟨⟨(R (R u79 Z753 79) u111 111),(R (R Z5569 u60 60) u124 124),(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨Z1736,Z6890,Z1736,Z1736⟩,⟨(R u53 Z2724 53),(R Z7592 u94 94),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3756⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4588 u106 106),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1058 117),(R Z6094 u52 52),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u103 Z2004 103),(R Z7129 u94 94),(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R u121 Z2943 121)⟩,⟨⟨Z334,(R (R (R Z4901 u60 60) u78 78) u124 124),Z334,Z334⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z6456 u94 94),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R Z2241 u111 111),(R Z7297 u94 94),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3351⟩,⟨⟨(R u4 Z566 4),Z5302,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1508,Z6759,Z1508,Z1508⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7449 u46 46) u94 94),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3589⟩,⟨⟨(R u96 Z804 96),(R (R Z5706 u60 60) u124 124),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1793,(R Z6949 u94 94),Z1793,Z1793⟩,⟨(R u117 Z2745 117),(R Z7645 u94 94),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4697 u60 60) u124 124),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1103,Z6186,Z1103,Z1103⟩,⟨(R u56 Z2046 56),Z7158,(R u56 Z2046 56),(R u56 Z2046 56)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u68 Z372 68),Z5113,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1313,(R Z6541 u94 94),Z1313,Z1313⟩,⟨Z2310,Z7344,Z2310,Z2310⟩,Z3388⟩,⟨⟨(R u79 Z637 79),Z5382,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u96 Z1583 96),(R Z6790 u111 111),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2600,(R Z7481 u52 52),Z2600,Z2600⟩,Z3639⟩,⟨⟨Z891,Z5809,Z891,Z891⟩,⟨(R u4 Z1836 4),Z7045,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2763 53),(R (R Z7695 u52 52) u94 94),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3877,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z903,(R (R Z5825 u60 60) u124 124),Z903,Z903⟩,⟨(R u68 Z1857 68),Z7056,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2788 117),Z7718,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4722 u60 60) u124 124),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1118,Z6206,Z1118,Z1118⟩,⟨(R u103 Z2058 103),(R (R Z7170 u52 52) u111 111),(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u121 Z3036 121)⟩,⟨⟨Z384,(R Z5152 u106 106),Z384,Z384⟩,⟨Z1329,(R (R Z6553 u46 46) u94 94),Z1329,Z1329⟩,⟨Z2328,(R Z7356 u94 94),Z2328,Z2328⟩,Z3417⟩,⟨⟨Z644,Z5390,Z644,Z644⟩,⟨Z1594,(R Z6803 u111 111),Z1594,Z1594⟩,⟨Z2610,Z7501,Z2610,Z2610⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4166,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z967 u91 91),(R Z5914 u94 94),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 Z1914 117),(R Z7078 u46 46),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R u56 (R Z2880 u52 52) 56) u64 64),(R (R Z7761 u52 52) u94 94),(R (R u56 (R Z2880 u52 52) 56) u64 64),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩⟩,⟨⟨Z225,(R Z4794 u78 78),Z225,Z225⟩,⟨Z1152,(R Z6309 u94 94),Z1152,Z1152⟩,⟨Z2151,Z7220,Z2151,Z2151⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨Z453,Z5186,Z453,Z453⟩,⟨(R u27 Z1367 27),(R Z6666 u52 52),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2402,Z7405,Z2402,Z2402⟩,Z3473⟩,⟨⟨(R u79 Z732 79),(R (R (R Z5548 u60 60) u106 106) u124 124),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u65 Z1694 65),(R (R Z6845 u94 94) u111 111),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2662,(R (R Z7564 u52 52) u111 111),Z2662,Z2662⟩,Z3729⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4410 u60 60) u124 124),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1012 68),(R Z6018 u111 111),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1966,Z7107,Z1966,Z1966⟩,⟨(R u121 Z2932 121),(R Z7835 u52 52),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z281,(R (R (R Z4873 u60 60) u78 78) u124 124),Z281,Z281⟩,⟨(R u56 Z1186 56),Z6402,(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨Z2219,(R Z7252 u94 94),Z2219,Z2219⟩,(R u128 (R u96 Z3306 96) 128)⟩,⟨⟨(R Z543 u91 91),(R (R (R Z5274 u60 60) u106 106) u124 124),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1473,Z6735,Z1473,Z1473⟩,⟨Z2493,(R Z7434 u94 94),Z2493,Z2493⟩,Z3547⟩,⟨⟨Z758,(R (R Z5584 u60 60) u124 124),Z758,Z758⟩,⟨(R Z1760 u106 106),(R Z6907 u94 94),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2731 53),(R Z7601 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3776⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4638 u60 60) u124 124),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1067 117),Z6122,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u103 Z2016 103),(R (R Z7135 u52 52) u94 94),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u4 Z345 4),Z5072,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1271 121),(R Z6478 u46 46),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2267 u60 60),(R Z7304 u111 111),(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3359⟩,⟨⟨(R u68 Z583 68),(R (R Z5311 u60 60) u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1519,(R Z6769 u94 94),Z1519,Z1519⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7459 u52 52),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3596⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5771 u60 60) u106 106) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u103 Z1802 103),Z6976,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u117 Z2752 117),(R (R Z7650 u52 52) u94 94),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3881,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z913,(R (R Z5836 u60 60) u124 124),Z913,Z913⟩,⟨(R u68 Z1863 68),Z7062,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u56 (R u53 Z2808 53) 56),(R Z7735 u94 94),(R u56 (R u53 Z2808 53) 56),(R u56 (R u53 Z2808 53) 56)⟩⟩,⟨⟨(R u1 Z186 1),Z4732,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1125,(R Z6222 u111 111),Z1125,Z1125⟩,⟨Z2067,(R Z7184 u46 46),Z2067,Z2067⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u1 Z398 1),Z5158,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1336 u94 94),(R (R Z6562 u52 52) u94 94),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2345 u111 111),(R (R Z7360 u52 52) u94 94),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3424⟩,⟨⟨Z654,(R (R Z5400 u60 60) u124 124),Z654,Z654⟩,⟨(R u128 (R u96 Z1641 96) 128),Z6820,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R Z2635 u52 52),(R Z7510 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4220,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z973 4),Z5962,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1948 u46 46),(R Z7085 u94 94),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2916 57),Z7782,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z248,(R (R (R Z4823 u60 60) u78 78) u124 124),Z248,Z248⟩,⟨Z1161,Z6330,Z1161,Z1161⟩,⟨(R Z2161 u46 46),(R Z7228 u94 94),(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R Z3209 u94 94)⟩,⟨⟨Z464,Z5194,Z464,Z464⟩,⟨(R (R Z1420 u32 32) u60 60),(R (R Z6692 u46 46) u111 111),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R (R Z2423 u15 15) u39 39),Z7417,(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,Z3495⟩,⟨⟨(R u79 Z737 79),Z5553,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1712,(R Z6853 u111 111),Z1712,Z1712⟩,⟨(R (R Z2714 u120 120) u124 124),(R Z7576 u52 52),(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,Z3737⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4504 u60 60) u124 124),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1018,Z6050,Z1018,Z1018⟩,⟨Z1970,(R Z7118 u94 94),Z1970,Z1970⟩,⟨(R u121 Z2936 121),(R (R Z7846 u52 52) u111 111),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z307 u15 15) u39 39),(R Z4882 u78 78),(R (R Z307 u15 15) u39 39),(R (R Z307 u15 15) u39 39)⟩,⟨(R u96 Z1210 96),Z6414,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2230,Z7259,Z2230,Z2230⟩,Z3321⟩,⟨⟨(R u4 Z554 4),Z5283,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1496 u94 94),Z6740,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u128 Z2497 128),(R Z7441 u111 111),(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3570⟩,⟨⟨(R Z780 u15 15),(R Z5671 u106 106),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R Z1764 u106 106),Z6923,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u117 Z2737 117),(R (R Z7627 u46 46) u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3786⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4663 u60 60) u124 124),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1087,Z6138,Z1087,Z1087⟩,⟨(R u103 Z2026 103),(R Z7142 u111 111),(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u4 Z352 4),Z5080,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1288,Z6498,Z1288,Z1288⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z7317 u111 111),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,Z3376⟩,⟨⟨(R u68 Z590 68),Z5332,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1553,Z6781,Z1553,Z1553⟩,⟨Z2580,Z7469,Z2580,Z2580⟩,Z3603⟩,⟨⟨Z864,(R (R (R Z5786 u60 60) u106 106) u124 124),Z864,Z864⟩,⟨Z1815,(R (R Z6997 u46 46) u94 94),Z1815,Z1815⟩,⟨(R u56 (R u53 Z2756 53) 56),(R Z7679 u111 111),(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3885,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z917,(R (R Z5851 u60 60) u124 124),Z917,Z917⟩,⟨(R u53 Z1879 53),Z7069,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2821 53),(R (R Z7739 u52 52) u94 94),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4761 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1129,(R Z6253 u94 94),Z1129,Z1129⟩,⟨(R u57 Z2089 57),(R Z7192 u94 94),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u65 Z422 65),Z5165,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1340 u94 94),(R Z6622 u52 52),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2377,(R Z7367 u111 111),Z2377,Z2377⟩,Z3430⟩,⟨⟨Z660,Z5410,Z660,Z660⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z6829 u94 94),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2646,(R Z7520 u52 52),Z2646,Z2646⟩,Z3707⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4250,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z984 4),Z5982,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1955,Z7089,Z1955,Z1955⟩,⟨(R u57 Z2921 57),(R (R Z7794 u52 52) u111 111),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z254,(R Z4847 u78 78),Z254,Z254⟩,⟨Z1174,(R Z6342 u52 52),Z1174,Z1174⟩,⟨Z2194,Z7241,Z2194,Z2194⟩,(R Z3232 u64 64)⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z5206,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1447,Z6717,Z1447,Z1447⟩,⟨Z2463,(R Z7421 u52 52),Z2463,Z2463⟩,Z3505⟩,⟨⟨(R u79 Z745 79),(R (R Z5563 u60 60) u124 124),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1729,(R (R Z6879 u46 46) u52 52),Z1729,Z1729⟩,⟨(R (R Z2718 u120 120) u124 124),(R Z7586 u52 52),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,Z3750⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R (R Z4578 u60 60) u106 106) u124 124),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u53 Z1038 53),Z6074,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1974,(R Z7124 u46 46),Z1974,Z1974⟩,(R u121 Z2940 121)⟩,⟨⟨(R u103 (R u79 Z322 79) 103),(R Z4893 u78 78),(R u103 (R u79 Z322 79) 103),(R u103 (R u79 Z322 79) 103)⟩,⟨(R u96 Z1222 96),(R Z6453 u94 94),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2238 u111 111),(R (R Z7287 u46 46) u111 111),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3337⟩,⟨⟨(R u4 Z561 4),(R (R Z5295 u60 60) u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1505,(R Z6746 u52 52),Z1505,Z1505⟩,⟨(R Z2502 u111 111),(R Z7446 u94 94),(R Z2502 u111 111),(R Z2502 u111 111)⟩,Z3582⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R (R Z5695 u60 60) u124 124),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1789,Z6939,Z1789,Z1789⟩,⟨(R u117 Z2742 117),(R Z7641 u52 52),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4682 u60 60) u124 124),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1098,(R Z6162 u52 52),Z1098,Z1098⟩,⟨Z2030,Z7147,Z2030,Z2030⟩,(R (R Z2998 u106 106) u124 124)⟩,⟨⟨(R u68 Z366 68),Z5087,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1302,(R Z6533 u94 94),Z1302,Z1302⟩,⟨(R Z2293 u124 124),(R Z7333 u94 94),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3384⟩,⟨⟨Z609,(R (R Z5360 u60 60) u124 124),Z609,Z609⟩,⟨(R u27 Z1571 27),Z6787,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2585,(R Z7477 u52 52),Z2585,Z2585⟩,Z3633⟩,⟨⟨Z887,(R (R Z5799 u60 60) u124 124),Z887,Z887⟩,⟨(R u4 Z1827 4),Z7038,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2760 53),(R Z7692 u94 94),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4023 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z944,(R (R Z5866 u60 60) u124 124),Z944,Z944⟩,⟨(R u117 Z1907 117),Z7073,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R (R Z7756 u94 94) u111 111),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u65 Z213 65),(R (R (R Z4781 u60 60) u78 78) u124 124),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1141,(R Z6286 u52 52),Z1141,Z1141⟩,⟨(R u121 Z2125 121),(R Z7198 u46 46),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3158⟩,⟨⟨(R u65 Z430 65),Z5177,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u27 Z1348 27),(R Z6642 u111 111),(R u27 Z1348 27),(R u27 Z1348 27)⟩,⟨(R (R Z2397 u78 78) u106 106),(R Z7388 u46 46),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,Z3469⟩,⟨⟨Z669,Z5417,Z669,Z669⟩,⟨(R u1 Z1666 1),(R Z6840 u94 94),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2658,(R Z7526 u94 94),Z2658,Z2658⟩,Z3715⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4312,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1004 68),Z6002,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1962,(R Z7097 u94 94),Z1962,Z1962⟩,⟨(R u57 Z2928 57),(R Z7806 u52 52),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z276 u78 78),(R (R (R (R Z4865 u60 60) u78 78) u106 106) u124 124),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1179,(R Z6362 u94 94),Z1179,Z1179⟩,⟨Z2200,(R Z7248 u94 94),Z2200,Z2200⟩,(R Z3263 u111 111)⟩,⟨⟨(R u79 Z520 79),(R (R Z5232 u60 60) u124 124),(R u79 Z520 79),(R u79 Z520 79)⟩,⟨Z1469,Z6725,Z1469,Z1469⟩,⟨(R (R Z2478 u46 46) u64 64),Z7428,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3534⟩,⟨⟨(R (R u79 Z754 79) u111 111),Z5571,(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,⟨Z1738,(R Z6891 u94 94),Z1738,Z1738⟩,⟨(R u53 Z2725 53),(R (R Z7593 u46 46) u94 94),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3758⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4610 u60 60) u124 124),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1059 117),Z6106,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u103 Z2007 103),(R Z7131 u94 94),(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4902 u60 60) u78 78) u124 124),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1242 57),Z6462,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2242,Z7298,Z2242,Z2242⟩,Z3352⟩,⟨⟨(R u68 Z574 68),(R (R Z5304 u60 60) u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1509,(R Z6760 u46 46),Z1509,Z1509⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z7450 u94 94) u111 111),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3591⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5758 u60 60) u106 106) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1794,Z6963,Z1794,Z1794⟩,⟨(R u117 Z2747 117),(R Z7646 u94 94),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3826⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4698 u60 60) u124 124),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1105,Z6190,Z1105,Z1105⟩,⟨(R u56 Z2047 56),(R Z7163 u46 46),(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u68 Z373 68),Z5114,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1316,(R Z6545 u94 94),Z1316,Z1316⟩,⟨(R Z2316 u46 46),Z7347,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3390⟩,⟨⟨(R u79 Z638 79),Z5383,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u96 (R u79 Z1587 79) 96),(R Z6791 u52 52),(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨Z2601,(R (R Z7483 u46 46) u111 111),Z2601,Z2601⟩,Z3641⟩,⟨⟨Z895,(R (R Z5814 u60 60) u124 124),Z895,Z895⟩,⟨(R u68 Z1848 68),Z7047,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2784 117),Z7699,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3873⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29597 ok29597)
