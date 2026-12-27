import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s32554 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3375481) (lf 936849882932019256) (lf 155653)) (node (lf 3288670245) (lf 139653412601910) (lf 3288670245) (lf 3288670245)) (node (lf 16174948553) (lf 82470016352278) (lf 16174948553) (lf 16174948553)) (node (lf 16175177901) (lf 8560117990604973473806) (lf 16175177901) (lf 16175177901))) (node (node (lf 13624254603) (lf 1035945570965700694) (lf 13624254603) (lf 13624254603)) (node (lf 1369121227708629008) (lf 1080980466318344268) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 135804250415303) (lf 1022431476434206768) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443416757) (lf 7969930269934786052116) (lf 16443416757) (lf 16443416757))) (node (node (lf 954846693886673028) (lf 8412553061706957799468) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1531963) (lf 139652204789844) (lf 1531963) (lf 1531963)) (node (lf 53332690034775) (lf 8190993956846249820172) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293455) (lf 6789122479731647971354) (lf 3293455) (lf 3293455))) (node (node (lf 4228128795) (lf 1144030865664933940) (lf 4228128795) (lf 4228128795)) (node (lf 98531217821732469624815622) (lf 139653412749414) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892455) (lf 999876089398919180) (lf 1892455) (lf 1892455)) (node (lf 3375437) (lf 7969822190140798730272) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1597579) (lf 954857687928700972) (lf 1044942872669356092) (lf 1597579)) (node (lf 8560118009301034123428) (lf 7896161328929044070458) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14698602707) (lf 124804905009178) (lf 14698602707) (lf 14698602707)) (node (lf 16175177905) (lf 990874391325884436) (lf 16175177905) (lf 16175177905))) (node (node (lf 94567664820356) (lf 139653010202720) (lf 94567664820356) (lf 94567664820356)) (node (lf 3691405347) (lf 1035951066443415628) (lf 3691405347) (lf 3691405347)) (node (lf 66526426882133) (lf 124807857881148) (lf 66526426882133) (lf 66526426882133)) (node (lf 1024123) (lf 8559982887014198624278) (lf 1024123) (lf 1024123))) (node (node (lf 2214797333) (lf 963864886311043116) (lf 2214797333) (lf 2214797333)) (node (lf 4094124077) (lf 1144039664039788630) (lf 4094124077) (lf 4094124077)) (node (lf 53332689952801) (lf 675616913946230796) (lf 53332689952801) (lf 53332689952801)) (node (lf 3490079) (lf 8191147086930162090010) (lf 3490079) (lf 3490079))) (node (node (lf 6375858199) (lf 8855473082258443518004) (lf 6375858199) (lf 6375858199)) (node (lf 5973352521) (lf 1022421578413490188) (lf 5973352521) (lf 5973352521)) (node (lf 57731273498697) (lf 666610814203101198) (lf 57731273498697) (lf 57731273498697)) (node (lf 3490135) (lf 8560145022098342395936) (lf 3490135) (lf 3490135)))) (node (node (node (lf 319495) (lf 8926462006) (lf 8560226106682844512324) (lf 319495)) (node (lf 1417261) (lf 8265123232001670463546) (lf 1417261) (lf 1417261)) (node (lf 121510330785941) (lf 1022424878290599968) (lf 121510330785941) (lf 121510330785941)) (node (lf 2023669) (lf 7674566191972782178324) (lf 2023669) (lf 2023669))) (node (node (lf 5436219409) (lf 139653412855910) (lf 5436219409) (lf 5436219409)) (node (lf 99517816152213) (lf 8043744303011894837332) (lf 99517816152213) (lf 99517816152213)) (node (lf 8265118743802991411352) (lf 1022431477776384068) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 1139548161054703836) (lf 7305658333195195957270) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 7969822190145161576596) (lf 1144039661221216300) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1564849) (lf 1144039664308224090) (lf 1564849) (lf 1564849)) (node (lf 15101305049) (lf 6051252709085342334988) (lf 15101305049) (lf 15101305049)) (node (lf 3211569) (lf 8191210137324945391642) (lf 3211569) (lf 3211569))) (node (node (lf 12013887651) (lf 131948912148534) (lf 12013887651) (lf 12013887651)) (node (lf 1794251) (lf 1022413881966198798) (lf 1794251) (lf 1794251)) (node (lf 893003) (lf 7969669057857863204878) (lf 893003) (lf 893003)) (node (lf 3375457) (lf 828752495416639524) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1187973) (lf 17046741068) (lf 1187973) (lf 1187973)) (node (lf 1062946280693907596) (lf 1144039662160740410) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9003002018649834291348) (lf 1022435873675477028) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2007157) (lf 7231952420594004721684) (lf 2007157) (lf 2007157))) (node (node (lf 12013707411) (lf 810742496027377708) (lf 12013707411) (lf 12013707411)) (node (lf 31339772698647) (lf 8486511196778003169364) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610245066907) (lf 124809335472216) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260675) (lf 1044917583901851670) (lf 3260675) (lf 3260675))) (node (node (lf 2214813709) (lf 8264979113515059462196) (lf 2214813709) (lf 2214813709)) (node (lf 55531042054213) (lf 9298240000213807661152) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859779) (lf 7969732107153134878732) (lf 1859779) (lf 1859779)) (node (lf 3440955) (lf 7010501426313609642016) (lf 3440955) (lf 3440955))) (node (node (lf 8412526040113556504708) (lf 1008926169741606966) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14966939791) (lf 1022413882368851988) (lf 14966939791) (lf 14966939791)) (node (lf 2056363) (lf 720654009731645454) (lf 2056363) (lf 2056363)) (node (lf 3457383) (lf 828759092486406192) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 548875) (lf 3473785) (lf 990910677626060856) (lf 548875)) (node (lf 7046832169) (lf 138546787582006) (lf 7046832169) (lf 7046832169)) (node (lf 1728595) (lf 1022431474689376278) (lf 1728595) (lf 1728595)) (node (lf 1135039063399366828) (lf 7674701296663068655630) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 11476885643) (lf 117656804851798) (lf 11476885643) (lf 11476885643)) (node (lf 16174686381) (lf 981902372551442508) (lf 16174686381) (lf 16174686381)) (node (lf 122609976631447) (lf 1022439173015715888) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121147447) (lf 999920073488187412) (lf 8121147447) (lf 8121147447))) (node (node (lf 5838921751) (lf 1144016571476688940) (lf 5838921751) (lf 5838921751)) (node (lf 94905178115550791936065562) (lf 8855419057754612645974) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1576312652513886294) (lf 6789068428839538032652) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 3277077) (lf 7674566195271317061658) (lf 3277077) (lf 3277077))) (node (node (lf 6375612439) (lf 8265123228703135580212) (lf 6375612439) (lf 6375612439)) (node (lf 15503777987) (lf 1144052859924349040) (lf 15503777987) (lf 15503777987)) (node (lf 108203214755541699262988326) (lf 8191210129628363997196) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3490125) (lf 882793492458733600) (lf 3490125) (lf 3490125)))) (node (node (node (lf 7158066364012550996100) (lf 139649520558124) (lf 999913472794427452) (lf 7158066364012550996100)) (node (lf 3020251147) (lf 8855392020763685584954) (lf 3020251147) (lf 3020251147)) (node (lf 14698569875) (lf 1022431474957811738) (lf 14698569875) (lf 14698569875)) (node (lf 16174948529) (lf 6789095454835348815892) (lf 16174948529) (lf 16174948529))) (node (node (lf 1187983) (lf 1035953267547095140) (lf 1187983) (lf 1187983)) (node (lf 12550824099) (lf 1035953265466703948) (lf 12550824099) (lf 12550824099)) (node (lf 66526426865737) (lf 15235514428) (lf 66526426865737) (lf 66526426865737)) (node (lf 2089211) (lf 7010483406417541988374) (lf 2089211) (lf 2089211))) (node (node (lf 5972959257) (lf 8412697176895033917484) (lf 5972959257) (lf 5972959257)) (node (lf 68723570810925) (lf 9298239994716249522262) (lf 68723570810925) (lf 68723570810925)) (node (lf 1585320401457250336) (lf 8191029985643268849676) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3227941) (lf 990893083426488346) (lf 3227941) (lf 3227941))) (node (node (lf 10551960982613844508686) (lf 9298239976024551850036) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 14027399367) (lf 972854491970469900) (lf 14027399367) (lf 14027399367)) (node (lf 66527500738601) (lf 990873291411587086) (lf 66527500738601) (lf 66527500738601)) (node (lf 3277145) (lf 990910676015448096) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1368199) (lf 954865384510095418) (lf 990910678565584966) (lf 1368199)) (node (lf 33538393350157) (lf 981886981401952314) (lf 33538393350157) (lf 33538393350157)) (node (lf 121510599237781) (lf 120957017284640) (lf 121510599237781) (lf 121510599237781)) (node (lf 2007219) (lf 8560009907512451268628) (lf 2007219) (lf 2007219))) (node (node (lf 14026940559) (lf 139654083772421) (lf 14026940559) (lf 14026940559)) (node (lf 134702322458773) (lf 8855401042256591503444) (lf 134702322458773) (lf 134702322458773)) (node (lf 1008925627771322520) (lf 1022439174357893188) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 1148555360443547838) (lf 990888685111476246) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 3959644171) (lf 9298239971626505338924) (lf 3959644171) (lf 3959644171)) (node (lf 1515681) (lf 9298239996915272777818) (lf 1515681) (lf 1515681)) (node (lf 15101304993) (lf 720652910220017676) (lf 15101304993) (lf 15101304993)) (node (lf 3391797) (lf 990900780007997466) (lf 3391797) (lf 3391797))) (node (node (lf 88255274378863047984037892) (lf 981901273039798326) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535388872717) (lf 1022425976594284558) (lf 44535388872717) (lf 44535388872717)) (node (lf 909355) (lf 5903651735997144842254) (lf 909355) (lf 909355)) (node (lf 3490145) (lf 855774093315112996) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1253521) (lf 1008922871206674439) (lf 1253521) (lf 1253521)) (node (lf 12819243175) (lf 1144040761672384570) (lf 12819243175) (lf 12819243175)) (node (lf 52232775720983) (lf 1022413883576811558) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121131061) (lf 8191183112428646236180) (lf 8121131061) (lf 8121131061))) (node (node (lf 14161207443) (lf 9297969755648862617644) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 1144037464882282580) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029609626) (lf 124809469722718) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3514795) (lf 990896381692985366) (lf 3514795) (lf 3514795))) (node (node (lf 4093861901) (lf 1144016572013559860) (lf 4093861901) (lf 4093861901)) (node (lf 97926681115941660810297348) (lf 1144052858850607200) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 107598678076773038304280644) (lf 792710504258076684) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3350935) (lf 7010510433512864399392) (lf 3350935) (lf 3350935))) (node (node (lf 56628540137507) (lf 139652607197238) (lf 56628540137507) (lf 56628540137507)) (node (lf 122059750981774) (lf 1022425976996937748) (lf 122059750981774) (lf 122059750981774)) (node (lf 7584194661) (lf 7969714093854136991758) (lf 7584194661) (lf 7584194661)) (node (lf 3457387) (lf 891809487940714544) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375485) (lf 936853181466918972) (lf 77978150488493595035746308)) (node (lf 12416524455) (lf 963872580610654266) (lf 12416524455) (lf 12416524455)) (node (lf 5704933395) (lf 138003474464790) (lf 5704933395) (lf 5704933395)) (node (lf 62129856716849) (lf 8191327224318187470862) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3020038157) (lf 1035947767908483077) (lf 3020038157) (lf 3020038157)) (node (lf 132503030833321) (lf 117655797940300) (lf 132503030833321) (lf 132503030833321)) (node (lf 9076798002144061571270) (lf 1022425979412856888) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114783959) (lf 6789095455934860443670) (lf 17114783959) (lf 17114783959))) (node (node (lf 963853893275631750) (lf 139649520074796) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1126004372998078634) (lf 8412724221582542372950) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 14967070935) (lf 7674512144379207122956) (lf 14967070935) (lf 14967070935)) (node (lf 3326231) (lf 8560009910810986151962) (lf 3326231) (lf 3326231))) (node (node (lf 1812127759) (lf 1144034164199866420) (lf 1812127759) (lf 1812127759)) (node (lf 1646665) (lf 1022399588180606988) (lf 1646665) (lf 1646665)) (node (lf 135805189808295) (lf 990906276626694156) (lf 135805189808295) (lf 135805189808295)) (node (lf 3260753) (lf 999887084515196960) (lf 3260753) (lf 3260753)))) (node (node (node (lf 565253) (lf 139650056749061) (lf 122060555403324) (lf 565253)) (node (lf 11611234467) (lf 8043744288718243676218) (lf 11611234467) (lf 11611234467)) (node (lf 48933972254741) (lf 1022439171539320858) (lf 48933972254741) (lf 48933972254741)) (node (lf 958515) (lf 990876590349172756) (lf 958515) (lf 958515))) (node (node (lf 2214731791) (lf 139653278638180) (lf 2214731791) (lf 2214731791)) (node (lf 33538930286629) (lf 1080990361923141708) (lf 33538930286629) (lf 33538930286629)) (node (lf 103972048106303450790821912) (lf 1022431477373730878) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1711436586065756268) (lf 7969714098252183502870) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12416393367) (lf 8412724198492798189612) (lf 12416393367) (lf 12416393367)) (node (lf 4228341815) (lf 1144052858179518550) (lf 4228341815) (lf 4228341815)) (node (lf 123710025212065) (lf 693631312455745548) (lf 123710025212065) (lf 123710025212065)) (node (lf 3162407) (lf 972862187813437466) (lf 3162407) (lf 3162407))) (node (node (lf 6509830161) (lf 1144052855897817140) (lf 6509830161) (lf 6509830161)) (node (lf 14564270277) (lf 1022439170599796748) (lf 14564270277) (lf 14564270277)) (node (lf 132506789388489) (lf 6124994650483552600078) (lf 132506789388489) (lf 132506789388489)) (node (lf 3391835) (lf 8560289137286418513952) (lf 3391835) (lf 3391835)))) (node (node (node (lf 598033) (lf 102263507845178) (lf 999920077514719312) (lf 598033)) (node (lf 97318390292621) (lf 8486511182484352008250) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510330671253) (lf 1044959918857977888) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023603) (lf 7674584206371291693076) (lf 2023603) (lf 2023603))) (node (node (lf 11879587985) (lf 138547391594616) (lf 11879587985) (lf 11879587985)) (node (lf 9002839869819446395028) (lf 8265123246295321624660) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12765696389844702937114) (lf 1022439174492110918) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2089201) (lf 990893083158052886) (lf 2089201) (lf 2089201))) (node (node (lf 120409073868939) (lf 1144052855360946220) (lf 120409073868939) (lf 120409073868939)) (node (lf 4765294659) (lf 1144052858447954010) (lf 4765294659) (lf 4765294659)) (node (lf 15101206689) (lf 7969714092754625363980) (lf 15101206689) (lf 15101206689)) (node (lf 3408183) (lf 990910675612794906) (lf 3408183) (lf 3408183))) (node (node (lf 125905692565667) (lf 1135023662652096566) (lf 125905692565667) (lf 125905692565667)) (node (lf 12249124496039062568972) (lf 138003474399246) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 109412288176133264657432618) (lf 7010456380421731205134) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3391845) (lf 999889283538452516) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1646745) (lf 1135023663256404052) (lf 1646745) (lf 1646745)) (node (lf 12819193999) (lf 1135009369001230394) (lf 12819193999) (lf 12819193999)) (node (lf 103367511432038939215151126) (lf 1022431475763118118) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852564565) (lf 972858889278554132) (lf 7852564565) (lf 7852564565))) (node (node (lf 1220629) (lf 1026915279751790636) (lf 1220629) (lf 1220629)) (node (lf 66524279136281) (lf 9298185950421209350228) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103322218715) (lf 5534662810227242549260) (lf 139103322218715) (lf 139103322218715)) (node (lf 3227913) (lf 990900779739562006) (lf 3227913) (lf 3227913))) (node (node (lf 4093812749) (lf 98964100186164) (lf 4093812749) (lf 4093812749)) (node (lf 954873085387358340) (lf 9298240002412830916708) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 134705812644037) (lf 990888684440387596) (lf 134705812644037) (lf 134705812644037)) (node (lf 3260741) (lf 7231916398394055458848) (lf 3260741) (lf 3260741))) (node (node (lf 10847144912192706764806) (lf 1135030259721961526) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 62128917192781) (lf 124809334915092) (lf 62128917192781) (lf 62128917192781)) (node (lf 8389501029) (lf 7305649321597894688782) (lf 8389501029) (lf 8389501029)) (node (lf 3441009) (lf 999895880608219184) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1138823) (lf 3473789) (lf 1044939574134423612) (lf 1138823)) (node (lf 15637749925) (lf 1080966172667117626) (lf 15637749925) (lf 15637749925)) (node (lf 14430150867) (lf 1022407285701640218) (lf 14430150867) (lf 14430150867)) (node (lf 13577312605488510795824) (lf 6789077440436839301140) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 95117487743115) (lf 1035951066443415557) (lf 95117487743115) (lf 95117487743115)) (node (lf 1466419) (lf 1080983764853276748) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061472918) (lf 1022439173552586808) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13872496543863466164312) (lf 7674539171474529533974) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1677910037) (lf 954857687056285740) (lf 1677910037) (lf 1677910037)) (node (lf 9224227823600260169882) (lf 9298167937122211463254) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1144037465621479638) (lf 8559955859918876213260) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3522845) (lf 7010555466210603302938) (lf 3522845) (lf 3522845))) (node (node (lf 6375563279) (lf 8486529193584326639668) (lf 6375563279) (lf 6375563279)) (node (lf 7047028807) (lf 1022408384273760268) (lf 7047028807) (lf 7047028807)) (node (lf 1108012517094375590) (lf 999920072951316492) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3490133) (lf 7674701306558673305632) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1613957) (lf 117653515976709) (lf 8191291221909447508030) (lf 1613957)) (node (lf 1532075) (lf 8855401027962940342330) (lf 1532075) (lf 1532075)) (node (lf 12544308436063486509076) (lf 1022413883174158368) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 811091) (lf 6493974571253223391252) (lf 811091) (lf 811091))) (node (node (lf 3288473613) (lf 126451891093509) (lf 3288473613) (lf 3288473613)) (node (lf 93091568025198314593337380) (lf 139654083772492) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311441764553) (lf 138003474792510) (lf 119311441764553) (lf 119311441764553)) (node (lf 14020088513050675347516) (lf 6125057705276382412822) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14563877013) (lf 8486529189186280128556) (lf 14563877013) (lf 14563877013)) (node (lf 17114325179) (lf 1008926171352268890) (lf 17114325179) (lf 17114325179)) (node (lf 15101321425) (lf 7969687071156861091852) (lf 15101321425) (lf 15101321425)) (node (lf 3391789) (lf 7231979445490303877146) (lf 3391789) (lf 3391789))) (node (node (lf 11208532131) (lf 1080966172666970166) (lf 11208532131) (lf 11208532131)) (node (lf 15638143177) (lf 1022401787338113038) (lf 15638143177) (lf 15638143177)) (node (lf 1049465172316979368) (lf 7010438366023221690382) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3539291) (lf 7969786163542802956324) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1187975) (lf 117656804573260) (lf 1044957174105440350) (lf 1187975)) (node (lf 130303739076749) (lf 1144037463137452090) (lf 130303739076749) (lf 130303739076749)) (node (lf 8117540287063797563540) (lf 124805576097828) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1859795) (lf 7674638249566820237332) (lf 1859795) (lf 1859795))) (node (node (lf 1204243) (lf 139654889177093) (lf 1204243) (lf 1204243)) (node (lf 31339772796967) (lf 981901275053113428) (lf 31339772796967) (lf 31339772796967)) (node (lf 122610379350219) (lf 124809335406672) (lf 122610379350219) (lf 122610379350219)) (node (lf 1974497) (lf 936831191234347030) (lf 1974497) (lf 1974497))) (node (node (lf 119859250946186) (lf 1080962874132054068) (lf 119859250946186) (lf 119859250946186)) (node (lf 14161600707) (lf 1144039664710877280) (lf 14161600707) (lf 14161600707)) (node (lf 811075) (lf 738667308729532428) (lf 811075) (lf 811075)) (node (lf 3277113) (lf 8560289133987883630618) (lf 3277113) (lf 3277113))) (node (node (lf 125906229502117) (lf 1080981565829988406) (lf 125906229502117) (lf 125906229502117)) (node (lf 14966988999) (lf 1022401787740766228) (lf 14966988999) (lf 14966988999)) (node (lf 1941675) (lf 990876589946519566) (lf 1941675) (lf 1941675)) (node (lf 3539301) (lf 8560081975002093977638) (lf 3539301) (lf 3539301)))) (node (node (node (lf 2885804043) (lf 1008923970718318597) (lf 2885804043) (lf 2885804043)) (node (lf 104465417191566) (lf 981901273039798348) (lf 104465417191566) (lf 104465417191566)) (node (lf 122610110882003) (lf 124806381404208) (lf 122610110882003) (lf 122610110882003)) (node (lf 16980549845) (lf 7674701299961603538964) (lf 16980549845) (lf 16980549845))) (node (node (lf 83418980840614172431630340) (lf 837764093791649836) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11511308765289616048152) (lf 1144040763417215060) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 138553499295962) (lf 639588116927201292) (lf 138553499295962) (lf 138553499295962)) (node (lf 3195149) (lf 8191327228716233981974) (lf 3195149) (lf 3195149))) (node (node (lf 1279055281267048460) (lf 8265096207105371308084) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 1026937276696404100) (lf 1144052859119042660) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 9003074085041039229124) (lf 855760899175579660) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3227975) (lf 8191147090228696973344) (lf 3227975) (lf 3227975))) (node (node (lf 2751782949) (lf 125352379449398) (lf 2751782949) (lf 2751782949)) (node (lf 12396644407632368042000) (lf 1022405086409916438) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8389500973) (lf 828740400788733966) (lf 8389500973) (lf 8389500973)) (node (lf 3391859) (lf 990906279042613296) (lf 3391859) (lf 3391859)))))) (node (node (node (node (node (lf 548869) (lf 3408249) (lf 120958627577912) (lf 548869)) (node (lf 3825541157) (lf 131949449314358) (lf 3825541157) (lf 3825541157)) (node (lf 15101206673) (lf 124804636573718) (lf 15101206673) (lf 15101206673)) (node (lf 16980484325) (lf 855761998687207438) (lf 16980484325) (lf 16980484325))) (node (node (lf 10403045515) (lf 1035945571099918422) (lf 10403045515) (lf 10403045515)) (node (lf 1369155862660448272) (lf 116556286296140) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 119311441649815) (lf 972874283179769904) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023543) (lf 990906277163565076) (lf 2023543) (lf 2023543))) (node (node (lf 954862087049461892) (lf 8855274919476792344620) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 94905178124558541550665770) (lf 1144052858045300820) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510338139) (lf 5682263784414951669772) (lf 6510338139) (lf 6510338139)) (node (lf 3178773) (lf 720660606801412122) (lf 3178773) (lf 3178773))) (node (node (lf 6375612443) (lf 8855401024664405458996) (lf 6375612443) (lf 6375612443)) (node (lf 12027736550504451858438) (lf 1144052859253260390) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 57731273252903) (lf 1044912086343712780) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391821) (lf 8191183119025716002848) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1335443) (lf 1035922479140667397) (lf 120959567183932) (lf 1335443)) (node (lf 1400875) (lf 8265096210403906191418) (lf 1400875) (lf 1400875)) (node (lf 14430134467) (lf 1130507970409906202) (lf 14430134467) (lf 14430134467)) (node (lf 16175145169) (lf 8191029990041315360788) (lf 16175145169) (lf 16175145169))) (node (node (lf 1171471) (lf 139653009899527) (lf 1171471) (lf 1171471)) (node (lf 12550840499) (lf 1080987063388209228) (lf 12550840499) (lf 12550840499)) (node (lf 53332287348809) (lf 124808529051708) (lf 53332287348809) (lf 53332287348809)) (node (lf 1007707) (lf 6493974572352735019030) (lf 1007707) (lf 1007707))) (node (node (lf 3825410069) (lf 9298122878036193493036) (lf 3825410069) (lf 3825410069)) (node (lf 68723570860077) (lf 9298194958719975735382) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332287299617) (lf 7010438364923710062604) (lf 53332287299617) (lf 53332287299617)) (node (lf 3522847) (lf 828746997858500634) (lf 3522847) (lf 3522847))) (node (node (lf 6375858191) (lf 1035926878395613236) (lf 6375858191) (lf 6375858191)) (node (lf 7047094345) (lf 1022424876948422668) (lf 7047094345) (lf 7047094345)) (node (lf 66528037642343) (lf 7010429358823966933006) (lf 66528037642343) (lf 66528037642343)) (node (lf 3539287) (lf 990900780410650656) (lf 3539287) (lf 3539287)))) (node (node (node (lf 581639) (lf 138547391594550) (lf 990910678431367236) (lf 581639)) (node (lf 24741897609229) (lf 8412697184591615311930) (lf 24741897609229) (lf 24741897609229)) (node (lf 117112149942421) (lf 1022425977802244128) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056437) (lf 7969714097152671875092) (lf 2056437) (lf 2056437))) (node (node (lf 9731956877) (lf 139653412872294) (lf 9731956877) (lf 9731956877)) (node (lf 101716973625493) (lf 8265105231896812109908) (lf 101716973625493) (lf 101716973625493)) (node (lf 1008925627905638552) (lf 972885278296047684) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 17114783967) (lf 7674593214670058078230) (lf 17114783967) (lf 17114783967))) (node (node (lf 1269787) (lf 1035922480349102124) (lf 1269787) (lf 1269787)) (node (lf 1564833) (lf 9298194960918998990938) (lf 1564833) (lf 1564833)) (node (lf 123709890961569) (lf 6125039685380314759180) (lf 123709890961569) (lf 123709890961569)) (node (lf 3244337) (lf 8560145018799807512602) (lf 3244337) (lf 3244337))) (node (node (lf 1351717) (lf 138546787221558) (lf 1351717) (lf 1351717)) (node (lf 1663115) (lf 1022418280012775438) (lf 1663115) (lf 1663115)) (node (lf 892971) (lf 990874390923231246) (lf 892971) (lf 892971)) (node (lf 3408225) (lf 7010591500505180471332) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1253509) (lf 17046274055) (lf 1253509) (lf 1253509)) (node (lf 1062944631225090188) (lf 8855473085556978401338) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1761367) (lf 124809335046180) (lf 1761367) (lf 1761367)) (node (lf 8389599349) (lf 7674674278363839266836) (lf 8389599349) (lf 8389599349))) (node (node (lf 14161191059) (lf 8264952087519248678956) (lf 14161191059) (lf 14161191059)) (node (lf 34638307581975) (lf 8855446078252865290324) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245001371) (lf 999917871176597592) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326211) (lf 7305766419586253045782) (lf 3326211) (lf 3326211))) (node (node (lf 4093911067) (lf 8855274923874838855732) (lf 4093911067) (lf 4093911067)) (node (lf 55531042086981) (lf 1144046261780742240) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859747) (lf 990882087370522636) (lf 1859747) (lf 1859747)) (node (lf 3473723) (lf 990882088712699936) (lf 3473723) (lf 3473723))) (node (node (lf 8412526040113757855876) (lf 1026940568519524406) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14966907023) (lf 1022418280415428628) (lf 14966907023) (lf 14966907023)) (node (lf 1663147) (lf 7010483402019495477262) (lf 1663147) (lf 1663147)) (node (lf 3178857) (lf 8560118009296671146032) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 286739) (lf 3506553) (lf 999920075904106552) (lf 286739)) (node (lf 7046897705) (lf 17046634550) (lf 7046897705) (lf 7046897705)) (node (lf 5839167571) (lf 972859989528608790) (lf 5839167571) (lf 5839167571)) (node (lf 7584211047) (lf 7969849201842958352398) (lf 7584211047) (lf 7584211047))) (node (node (lf 13624369291) (lf 1135024762768031830) (lf 13624369291) (lf 13624369291)) (node (lf 1450153) (lf 1008923970718318668) (lf 1450153) (lf 1450153)) (node (lf 135804653068487) (lf 1044959919931719728) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986798647) (lf 1044956069761974292) (lf 7986798647) (lf 7986798647))) (node (node (lf 84023517546404981246148614) (lf 963864884029259820) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 94905178124557991190806554) (lf 981902374564741206) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123710025195735) (lf 666609714691473420) (lf 123710025195735) (lf 123710025195735)) (node (lf 3211543) (lf 7969714100451206758426) (lf 3211543) (lf 3211543))) (node (node (lf 4228128783) (lf 8855419039062914973748) (lf 4228128783) (lf 4228128783)) (node (lf 127008023044291) (lf 139654889177208) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805324288199) (lf 7969876222341210996748) (lf 135805324288199) (lf 135805324288199)) (node (lf 3539277) (lf 936836688792485920) (lf 3539277) (lf 3539277)))) (node (node (node (lf 106501) (lf 837768495663366196) (lf 1044949469739221052) (lf 106501)) (node (lf 3959775267) (lf 954865383637680186) (lf 3959775267) (lf 3959775267)) (node (lf 1744981) (lf 1022435873004388378) (lf 1744981) (lf 1744981)) (node (lf 1085497268139327664) (lf 693635710502256660) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1171595) (lf 1035953267681312868) (lf 1171595) (lf 1171595)) (node (lf 12550824083) (lf 1080989262411497548) (lf 12550824083) (lf 12550824083)) (node (lf 66526426865689) (lf 16846127164) (lf 66526426865689) (lf 66526426865689)) (node (lf 2056411) (lf 7231844335302459260950) (lf 2056411) (lf 2056411))) (node (node (lf 5973155865) (lf 8855419034664868462636) (lf 5973155865) (lf 5973155865)) (node (lf 8389107765) (lf 1144046261109653590) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401054597152) (lf 5903651734897633214476) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3260709) (lf 855768595756974106) (lf 3260709) (lf 3260709))) (node (node (lf 10551960982613441822734) (lf 1144046258827952180) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 14564270279) (lf 1022435872064864268) (lf 14564270279) (lf 14564270279)) (node (lf 108807456308923179341512744) (lf 8191020979543525720078) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3293529) (lf 8191327234213792120864) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1630343) (lf 1008908580038639674) (lf 990910679236673616) (lf 1630343)) (node (lf 33538124849165) (lf 9298140900131284402234) (lf 33538124849165) (lf 33538124849165)) (node (lf 134704738771141) (lf 124809335013408) (lf 134704738771141) (lf 134704738771141)) (node (lf 2056439) (lf 6493992585651732906004) (lf 2056439) (lf 2056439))) (node (node (lf 10805715085) (lf 139654083944560) (lf 10805715085) (lf 10805715085)) (node (lf 828761849185206420) (lf 963886876543598676) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1794139) (lf 1044959921273897028) (lf 1794139) (lf 1794139)) (node (lf 17114833137) (lf 8191147084731138834454) (lf 17114833137) (lf 17114833137))) (node (node (lf 6107389979) (lf 1144046258291081260) (lf 6107389979) (lf 6107389979)) (node (lf 1450145) (lf 1144046261378089050) (lf 1450145) (lf 1450145)) (node (lf 15101272273) (lf 7010483400919983849484) (lf 15101272273) (lf 15101272273)) (node (lf 3424565) (lf 7969930273233320935450) (lf 3424565) (lf 3424565))) (node (node (lf 88255274414891845003001860) (lf 1008922871206674486) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12249124497688531386436) (lf 1022431474152505358) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 811083) (lf 6493947546356924235790) (lf 811083) (lf 811083)) (node (lf 3514795) (lf 936838887815741476) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1384593) (lf 1035944469373550597) (lf 1384593) (lf 1384593)) (node (lf 11879637135) (lf 1080966173204283450) (lf 11879637135) (lf 11879637135)) (node (lf 48934106488855) (lf 1022418281623388198) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566565) (lf 8560117993903508357140) (lf 8389566565) (lf 8389566565))) (node (node (lf 12013756563) (lf 1144013272941756460) (lf 12013756563) (lf 12013756563)) (node (lf 31339772813353) (lf 8486529211176512684116) (lf 31339772813353) (lf 31339772813353)) (node (lf 9224362949183415074970) (lf 127558584336488) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3383707) (lf 8191210135125922136086) (lf 3383707) (lf 3383707))) (node (node (lf 2214764557) (lf 963869282075770932) (lf 2214764557) (lf 2214764557)) (node (lf 97926681115943860034904068) (lf 8855473108646722584676) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 107598678076773038304280612) (lf 7010555458514021908492) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3547567) (lf 990883188224344096) (lf 3547567) (lf 3547567))) (node (node (lf 10846928731713944436742) (lf 1035951066443415606) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 122059750949006) (lf 1022431474555158548) (lf 122059750949006) (lf 122059750949006)) (node (lf 8389533805) (lf 990879888481452046) (lf 8389533805) (lf 8389533805)) (node (lf 3539307) (lf 936845484885508144) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 1138821) (lf 3391869) (lf 972881979022753852) (lf 1138821)) (node (lf 15637749927) (lf 981886979388571706) (lf 15637749927) (lf 15637749927)) (node (lf 6107619411) (lf 1022439171270885398) (lf 6107619411) (lf 6107619411)) (node (lf 62129454063665) (lf 999920073085534222) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5167521805) (lf 139652607197189) (lf 5167521805) (lf 5167521805)) (node (lf 11879686289) (lf 1135024762163740748) (lf 11879686289) (lf 11879686289)) (node (lf 8191327264458147414166) (lf 1022431476971077688) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577781975) (lf 693636810013884438) (lf 16577781975) (lf 16577781975))) (node (node (lf 117657945956486) (lf 7896161321232462676012) (lf 117657945956486) (lf 117657945956486)) (node (lf 1126004372998078618) (lf 8486511197877514797142) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140202699612375) (lf 7969660049559096819724) (lf 140202699612375) (lf 140202699612375)) (node (lf 3375389) (lf 738675005310926874) (lf 3375389) (lf 3375389))) (node (node (lf 4228079639) (lf 1008905280631341108) (lf 4228079639) (lf 4228079639)) (node (lf 4899528773) (lf 1022401787203895308) (lf 4899528773) (lf 4899528773)) (node (lf 1108013067185963206) (lf 8191291194421656813580) (lf 1108013067185963206) (lf 1108013067185963206)) (node (lf 3375445) (lf 1044923081459990560) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1155205) (lf 139650057412660) (lf 127558113624124) (lf 1155205)) (node (lf 12550774955) (lf 8265105217603160948794) (lf 12550774955) (lf 12550774955)) (node (lf 12544308436063486623812) (lf 1044959918455324698) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 974947) (lf 8191048004439824875540) (lf 974947) (lf 974947))) (node (node (lf 3288473615) (lf 139653278367751) (lf 3288473615) (lf 3288473615)) (node (lf 33538930286613) (lf 126451891093580) (lf 33538930286613) (lf 33538930286613)) (node (lf 103972048137830297584074776) (lf 972881979761164350) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 14020088513050675347516) (lf 990879889018322966) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14563877015) (lf 1008900882584829996) (lf 14563877015) (lf 14563877015)) (node (lf 1564859) (lf 8412724223781565628506) (lf 1564859) (lf 1564859)) (node (lf 123710025179345) (lf 7010456379322219577356) (lf 123710025179345) (lf 123710025179345)) (node (lf 3309863) (lf 120956614311962) (lf 3309863) (lf 3309863))) (node (node (lf 15100813457) (lf 102259682132022) (lf 15100813457) (lf 15100813457)) (node (lf 15638012101) (lf 1044959917515800588) (lf 15638012101) (lf 15638012101)) (node (lf 1080992019110461640) (lf 6493929531958414721038) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3440987) (lf 6789194542823244169252) (lf 3440987) (lf 3440987)))) (node (node (node (lf 335897) (lf 1135009369605242938) (lf 1044956073788506192) (lf 335897)) (node (lf 95119232770189) (lf 8855446063959214129210) (lf 95119232770189) (lf 95119232770189)) (node (lf 134705007206549) (lf 1022408385884373028) (lf 134705007206549) (lf 134705007206549)) (node (lf 2056419) (lf 747678906030800916) (lf 2056419) (lf 2056419))) (node (node (lf 14027071633) (lf 17046634501) (lf 14027071633) (lf 14027071633)) (node (lf 1098977826827436180) (lf 8412697198885266473044) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12765696388194831515674) (lf 1044959921408114758) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2089185) (lf 8191183113528157863958) (lf 2089185) (lf 2089185))) (node (node (lf 102264984453258) (lf 837768490630168628) (lf 102264984453258) (lf 102264984453258)) (node (lf 13356277955) (lf 8486529217773582450784) (lf 13356277955) (lf 13356277955)) (node (lf 8302034753247350751392) (lf 990879888347234316) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3424567) (lf 8560262112390119358490) (lf 3424567) (lf 3424567))) (node (node (lf 125906229436579) (lf 139652204494902) (lf 125906229436579) (lf 125906229436579)) (node (lf 12249124497688531337228) (lf 1022439170734014478) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1941731) (lf 7231817309306648477710) (lf 1941731) (lf 1941731)) (node (lf 3424613) (lf 990906278237306916) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1646761) (lf 139652204494853) (lf 1646761) (lf 1646761)) (node (lf 12819161231) (lf 139650459959354) (lf 12819161231) (lf 12819161231)) (node (lf 103367511405016791359471638) (lf 124809335062566) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7852564533) (lf 120956211658772) (lf 7852564533) (lf 7852564533))) (node (node (lf 5704425491) (lf 1080958476085542956) (lf 5704425491) (lf 5704425491)) (node (lf 66524279119913) (lf 1144039663905570900) (lf 66524279119913) (lf 66524279119913)) (node (lf 139103053766869) (lf 5682236762817187397644) (lf 139103053766869) (lf 139103053766869)) (node (lf 3260681) (lf 990906277297782806) (lf 3260681) (lf 3260681))) (node (node (lf 1279039888104259596) (lf 1135006070465986612) (lf 1279039888104259596) (lf 1279039888104259596)) (node (lf 1026930679425286276) (lf 1144046262049177700) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 134705812644005) (lf 8191147079233580695564) (lf 134705812644005) (lf 134705812644005)) (node (lf 3342661) (lf 7674638256163890004000) (lf 3342661) (lf 3342661))) (node (node (lf 15503515811) (lf 139653009899574) (lf 15503515811) (lf 15503515811)) (node (lf 53331750395921) (lf 138003474448404) (lf 53331750395921) (lf 53331750395921)) (node (lf 7315693645) (lf 792711603769704462) (lf 7315693645) (lf 7315693645)) (node (lf 3457393) (lf 1044931877553012784) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1204359) (lf 3506557) (lf 936856480001851452) (lf 1204359)) (node (lf 12416589993) (lf 102262635069498) (lf 12416589993) (lf 12416589993)) (node (lf 14698586323) (lf 1022408385213284378) (lf 14698586323) (lf 14698586323)) (node (lf 13577312604388730732592) (lf 675621311992741908) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 774698310208405636) (lf 123154228772960) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3691421747) (lf 119854821228620) (lf 3691421747) (lf 3691421747)) (node (lf 9076798001593970114710) (lf 1044959920468590648) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872496543863466164280) (lf 7969687076654419230742) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 2214797335) (lf 1144030865128063020) (lf 2214797335) (lf 2214797335)) (node (lf 33539064504365) (lf 1144037465016500310) (lf 33539064504365) (lf 33539064504365)) (node (lf 1843297) (lf 5682272791614206427148) (lf 1843297) (lf 1843297)) (node (lf 3359007) (lf 7674638252865355120666) (lf 3359007) (lf 3359007))) (node (node (lf 6375858203) (lf 8855464075059188760628) (lf 6375858203) (lf 6375858203)) (node (lf 5436416069) (lf 1022413881831981068) (lf 5436416069) (lf 5436416069)) (node (lf 1908841) (lf 1044956069225103372) (lf 1908841) (lf 1908841)) (node (lf 3359063) (lf 7969849211738563002400) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1105927) (lf 117656670355510) (lf 990910678028714046) (lf 1105927)) (node (lf 1400971) (lf 963872582892437562) (lf 1400971) (lf 1400971)) (node (lf 121510599237843) (lf 1022418281220735008) (lf 121510599237843) (lf 121510599237843)) (node (lf 811059) (lf 6789122476433113088020) (lf 811059) (lf 811059))) (node (node (lf 5435957261) (lf 126451891093511) (lf 5435957261) (lf 5435957261)) (node (lf 93091568025198314593337364) (lf 138546787582028) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441764505) (lf 1022439173955239998) (lf 119311441764505) (lf 119311441764505)) (node (lf 16980549869) (lf 738672806287671318) (lf 16980549869) (lf 16980549869))) (node (node (lf 12416458905) (lf 8855464070661142249516) (lf 12416458905) (lf 12416458905)) (node (lf 12819308721) (lf 9298167939321234718810) (lf 12819308721) (lf 12819308721)) (node (lf 123710025113761) (lf 990876589812301836) (lf 123710025113761) (lf 123710025113761)) (node (lf 3440941) (lf 7674701303260138422298) (lf 3440941) (lf 3440941))) (node (node (lf 11476967587) (lf 1135009369000722486) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 1022405085873045518) (lf 1663051) (lf 1663051)) (node (lf 1080992019110232232) (lf 7231799294908138962958) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3244383) (lf 990888686051000356) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1253511) (lf 126450682920965) (lf 1253511) (lf 1253511)) (node (lf 792728653582860428) (lf 8855464078357723643962) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9003002018649834406036) (lf 1022421580024102948) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1859763) (lf 7969786154746709934100) (lf 1859763) (lf 1859763))) (node (node (lf 1543675923) (lf 139654889250940) (lf 1543675923) (lf 1543675923)) (node (lf 31339772796951) (lf 9298140914424935563348) (lf 31339772796951) (lf 31339772796951)) (node (lf 122610379350171) (lf 1022439175163199568) (lf 122610379350171) (lf 122610379350171)) (node (lf 139654890127584) (lf 972859988790181910) (lf 139654890127584) (lf 139654890127584))) (node (node (lf 981886983751221386) (lf 98964100005940) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 8338874188302428700867) (lf 8855473106447699329120) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 811043) (lf 7010501415318493364236) (lf 811043) (lf 811043)) (node (lf 3309881) (lf 6493992592248802672672) (lf 3309881) (lf 3309881))) (node (node (lf 6641602578041397330052) (lf 117655797940278) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14027382927) (lf 1022405086275698708) (lf 14027382927) (lf 14027382927)) (node (lf 1859787) (lf 8191048001141289992206) (lf 1859787) (lf 1859787)) (node (lf 3359079) (lf 8560118003799113007142) (lf 3359079) (lf 3359079)))) (node (node (node (lf 9597722763) (lf 1008923970718318599) (lf 9597722763) (lf 9597722763)) (node (lf 104465417158798) (lf 1008922871206674508) (lf 104465417158798) (lf 104465417158798)) (node (lf 122610110881991) (lf 138000520937520) (lf 122610110881991) (lf 122610110881991)) (node (lf 16980549813) (lf 990896381558767636) (lf 16980549813) (lf 16980549813))) (node (node (lf 117110136283283) (lf 7896044227642150830124) (lf 117110136283283) (lf 117110136283283)) (node (lf 12416622761) (lf 1080980466855444564) (lf 12416622761) (lf 12416622761)) (node (lf 138553297944788) (lf 7010402336126691033100) (lf 138553297944788) (lf 138553297944788)) (node (lf 3244301) (lf 999920073622405142) (lf 3244301) (lf 3244301))) (node (node (lf 1279055281669701644) (lf 8412670159695316156468) (lf 1279055281669701644) (lf 1279055281669701644)) (node (lf 1630279) (lf 9298240003512342544486) (lf 1630279) (lf 1630279)) (node (lf 9003074085041039229092) (lf 936825693676208140) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3260743) (lf 8560081971703559094304) (lf 3260743) (lf 3260743))) (node (node (lf 3288670247) (lf 1135032458745249846) (lf 3288670247) (lf 3288670247)) (node (lf 12396716465226405969936) (lf 1022408384944848918) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 7315497005) (lf 7010591488410552565774) (lf 7315497005) (lf 7315497005)) (node (lf 3424627) (lf 990910677089189936) (lf 3424627) (lf 3424627)))))) (node (node (node (node (node (lf 90119) (lf 3424633) (lf 999900278654730296) (lf 90119)) (node (lf 7046766629) (lf 1135039055815114806) (lf 7046766629) (lf 7046766629)) (node (lf 16174948497) (lf 1022424877619511318) (lf 16174948497) (lf 16174948497)) (node (lf 15906676909) (lf 120955809005582) (lf 15906676909) (lf 15906676909))) (node (node (lf 11476787339) (lf 117655797940229) (lf 11476787339) (lf 11476787339)) (node (lf 11216124826914660876304) (lf 1135023662652096588) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 135804250415255) (lf 1022435874480783408) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121147495) (lf 8191291198819703324692) (lf 8121147495) (lf 8121147495))) (node (node (lf 954862087250813060) (lf 837764096744439852) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 94905178124558541550665754) (lf 8265123247394833252438) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510338135) (lf 5903624713299868942348) (lf 6510338135) (lf 6510338135)) (node (lf 3195157) (lf 7010483408616565243930) (lf 3195157) (lf 3195157))) (node (node (lf 2214780943) (lf 963869284357554228) (lf 2214780943) (lf 2214780943)) (node (lf 14430052551) (lf 1135039055815180400) (lf 14430052551) (lf 14430052551)) (node (lf 108203214782563847118798918) (lf 7674701295563557027852) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3440973) (lf 8560118000500578123808) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1597587) (lf 1080958476085460999) (lf 972891874627551292) (lf 1597587)) (node (lf 3020251171) (lf 8412670162993851039802) (lf 3020251171) (lf 3020251171)) (node (lf 14430134419) (lf 1022424877887946778) (lf 14430134419) (lf 14430134419)) (node (lf 16175145137) (lf 5903651739295679725588) (lf 16175145137) (lf 16175145137))) (node (node (lf 1215980696489771014) (lf 139653010219104) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 12148170915) (lf 123153356161100) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769431) (lf 118753900298300) (lf 66526963769431) (lf 66526963769431)) (node (lf 1007675) (lf 6789122477532624715798) (lf 1007675) (lf 1007675))) (node (node (lf 5972893717) (lf 1144031964639707180) (lf 5972893717) (lf 5972893717)) (node (lf 8389107771) (lf 1144040763551432790) (lf 8389107771) (lf 8389107771)) (node (lf 1585320401457315920) (lf 7231799293808627335180) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3178789) (lf 7010591495007622332442) (lf 3178789) (lf 3178789))) (node (node (lf 10551816850932691550222) (lf 1144040761269731380) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 7047159881) (lf 1022425976460066828) (lf 7047159881) (lf 7047159881)) (node (lf 66528037642341) (lf 7305577264003856629774) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178841) (lf 990906277968871456) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1171591) (lf 17046741046) (lf 8560262135479863541828) (lf 1171591)) (node (lf 33538393350181) (lf 8486484160886587736122) (lf 33538393350181) (lf 33538393350181)) (node (lf 121510599237829) (lf 1022431475360464928) (lf 121510599237829) (lf 121510599237829)) (node (lf 2007267) (lf 990879888884105236) (lf 2007267) (lf 2007267))) (node (node (lf 10805715087) (lf 131950321795184) (lf 10805715087) (lf 10805715087)) (node (lf 134702591025317) (lf 8412679184486756958292) (lf 134702591025317) (lf 134702591025317)) (node (lf 977398781112287384) (lf 1022435875822960708) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 17114783935) (lf 792716001816215574) (lf 17114783935) (lf 17114783935))) (node (node (lf 483355) (lf 1144040760732860460) (lf 483355) (lf 483355)) (node (lf 12416589985) (lf 1144040763819868250) (lf 12416589985) (lf 12416589985)) (node (lf 15101305041) (lf 6493974566855176880140) (lf 15101305041) (lf 15101305041)) (node (lf 3309873) (lf 990899680496353306) (lf 3309873) (lf 3309873))) (node (node (lf 55528894341157) (lf 17046274102) (lf 55528894341157) (lf 55528894341157)) (node (lf 14698504387) (lf 124804099702798) (lf 14698504387) (lf 14698504387)) (node (lf 909411) (lf 8191029986742780477454) (lf 909411) (lf 909411)) (node (lf 3440993) (lf 7674674287159932289060) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1384581) (lf 17046757452) (lf 1384581) (lf 1384581)) (node (lf 1062946280693858444) (lf 1035930176930496570) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 48934106587207) (lf 1022439172210409508) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121131109) (lf 7969822183543728963604) (lf 8121131109) (lf 8121131109))) (node (node (lf 10403111059) (lf 8855247897879028072492) (lf 10403111059) (lf 10403111059)) (node (lf 93696104703966975552176150) (lf 1008922872817385556) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9224371956933029675210) (lf 1022439175700070488) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3416479) (lf 7674701301061115166742) (lf 3416479) (lf 3416479))) (node (node (lf 1812111373) (lf 837768494790950964) (lf 1812111373) (lf 1812111373)) (node (lf 97926090784102505085681668) (lf 1135030259722158176) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876069) (lf 8191093036038052151308) (lf 1876069) (lf 1876069)) (node (lf 3506491) (lf 8191093047033168429088) (lf 3506491) (lf 3506491))) (node (node (lf 1368103) (lf 1080983764853276726) (lf 1368103) (lf 1368103)) (node (lf 122059750981830) (lf 124804502355988) (lf 122059750981830) (lf 122059750981830)) (node (lf 1126029664382959786) (lf 7231844330904412749838) (lf 1126029664382959786) (lf 1126029664382959786)) (node (lf 3309929) (lf 855780690384879664) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 548883) (lf 3187075) (lf 882809985133166652) (lf 548883)) (node (lf 11342766245) (lf 139654889177142) (lf 11342766245) (lf 11342766245)) (node (lf 6107603027) (lf 1022435872735952918) (lf 6107603027) (lf 6107603027)) (node (lf 1974385) (lf 990896381156114446) (lf 1974385) (lf 1974385))) (node (node (lf 7453250302387237781643) (lf 139652339130454) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1450129) (lf 1035945568885194828) (lf 1450129) (lf 1450129)) (node (lf 122609976533143) (lf 124806918275128) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986667575) (lf 5903651740395191353366) (lf 7986667575) (lf 7986667575))) (node (node (lf 118207768879251) (lf 981879282807177260) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015911276699) (lf 9298140915524447191126) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101321435) (lf 7010429357724455305228) (lf 15101321435) (lf 15101321435)) (node (lf 3277079) (lf 990879889286758426) (lf 3277079) (lf 3277079))) (node (node (lf 6375612431) (lf 981883682867068980) (lf 6375612431) (lf 6375612431)) (node (lf 15503909063) (lf 1022395190134030348) (lf 15503909063) (lf 15503909063)) (node (lf 135805324288167) (lf 8560172032700990390284) (lf 135805324288167) (lf 135805324288167)) (node (lf 3211601) (lf 972865486348320800) (lf 3211601) (lf 3211601)))) (node (node (node (lf 172037) (lf 1035926877187244037) (lf 120960775290940) (lf 172037)) (node (lf 3959775243) (lf 9298113878533520130106) (lf 3959775243) (lf 3959775243)) (node (lf 48933972369477) (lf 124809334964250) (lf 48933972369477) (lf 48933972369477)) (node (lf 958563) (lf 7010456383720266088468) (lf 958563) (lf 958563))) (node (node (lf 1187857) (lf 125352379449349) (lf 1187857) (lf 1187857)) (node (lf 837768498751226002) (lf 125352379449420) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 66526963769417) (lf 124809468690492) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056379) (lf 7305631311597431685142) (lf 2056379) (lf 2056379))) (node (node (lf 10268893333) (lf 981879284820557868) (lf 10268893333) (lf 10268893333)) (node (lf 8389107757) (lf 1135024762164019286) (lf 8389107757) (lf 8389107757)) (node (lf 123710025212121) (lf 6493947545257412608012) (lf 123710025212121) (lf 123710025212121)) (node (lf 3309861) (lf 882790193923850266) (lf 3309861) (lf 3309861))) (node (node (lf 1318945) (lf 1135006070466347060) (lf 1318945) (lf 1318945)) (node (lf 15638012103) (lf 120955675107340) (lf 15638012103) (lf 15638012103)) (node (lf 108807751488355205353373736) (lf 5682272792713718054926) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3342681) (lf 999920074293493792) (lf 3342681) (lf 3342681)))) (node (node (node (lf 204817) (lf 1026922978548154426) (lf 8191327260602071187536) (lf 204817)) (node (lf 90673421238059478307651596) (lf 1144034164602519610) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 119311307415701) (lf 138003474546720) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023651) (lf 738671706776043540) (lf 2023651) (lf 2023651))) (node (node (lf 11879456909) (lf 139654083772423) (lf 11879456909) (lf 11879456909)) (node (lf 1098979476296319140) (lf 9298122900026426048596) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12765696389844703002698) (lf 1022435875957178438) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 17114833121) (lf 828744798835245078) (lf 17114833121) (lf 17114833121))) (node (node (lf 6107389979) (lf 1135001672419835948) (lf 6107389979) (lf 6107389979)) (node (lf 104465954111648) (lf 1135026961187274842) (lf 104465954111648) (lf 104465954111648)) (node (lf 123709622460577) (lf 7305631306099873546252) (lf 123709622460577) (lf 123709622460577)) (node (lf 3473717) (lf 990906277566218266) (lf 3473717) (lf 3473717))) (node (node (lf 88255274414894044227608580) (lf 1026937269984591926) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12248998395249496195084) (lf 1022435872199081998) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 811051) (lf 6789095451536813932558) (lf 811051) (lf 811051)) (node (lf 3539297) (lf 972867685371576356) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1646737) (lf 1080980467727859796) (lf 1646737) (lf 1646737)) (node (lf 12819243151) (lf 9298239979323086733370) (lf 12819243151) (lf 12819243151)) (node (lf 52232641372183) (lf 124805710315558) (lf 52232641372183) (lf 52232641372183)) (node (lf 8389566549) (lf 855765297222090772) (lf 8389566549) (lf 8389566549))) (node (node (lf 14161240211) (lf 837764092583657516) (lf 14161240211) (lf 14161240211)) (node (lf 66524279136309) (lf 8855464092651374805076) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956382669815962) (lf 1044959923018727518) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178761) (lf 8560145016600784257046) (lf 3178761) (lf 3178761))) (node (node (lf 4093911061) (lf 1008905279020564532) (lf 4093911061) (lf 4093911061)) (node (lf 125908377182403) (lf 9298194966416557129828) (lf 125908377182403) (lf 125908377182403)) (node (lf 107598678076771388835266596) (lf 7674638245168773726220) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178821) (lf 6789194540624220913696) (lf 3178821) (lf 3178821))) (node (node (lf 10847144904496058220550) (lf 1080987063388209206) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 122059348295822) (lf 1022435872601735188) (lf 122059348295822) (lf 122059348295822)) (node (lf 7584194637) (lf 8191075022739054264334) (lf 7584194637) (lf 7584194637)) (node (lf 3285391) (lf 972874282441343024) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 120959030247484) (lf 1204357)) (node (lf 11879653541) (lf 1008908577555447866) (lf 11879653541) (lf 11879653541)) (node (lf 6107586627) (lf 1044959918186889238) (lf 6107586627) (lf 6107586627)) (node (lf 13577312605488510992464) (lf 8560289127390813863950) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5167751181) (lf 139652607549530) (lf 5167751181) (lf 5167751181)) (node (lf 16174686381) (lf 139652338729036) (lf 16174686381) (lf 16174686381)) (node (lf 9076798002144061571222) (lf 1022435875017654328) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139654554501334) (lf 7010456384819777716246) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 117657878806662) (lf 8265096202707324796972) (lf 117657878806662) (lf 117657878806662)) (node (lf 1126004372998013082) (lf 8855446079352376918102) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 17114587355) (lf 990873291277369356) (lf 17114587355) (lf 17114587355)) (node (lf 3391773) (lf 990883187821690906) (lf 3391773) (lf 3391773))) (node (node (lf 6375563287) (lf 9298167918430513791028) (lf 6375563287) (lf 6375563287)) (node (lf 5436416071) (lf 1022405085738827788) (lf 5436416071) (lf 5436416071)) (node (lf 1108013067185963174) (lf 8560226075896518934540) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3424597) (lf 7231979448788838760480) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1220741) (lf 139650056749063) (lf 1044957166320730172) (lf 1220741)) (node (lf 11611234443) (lf 8412679170193105797178) (lf 11611234443) (lf 11611234443)) (node (lf 12544308436063486623764) (lf 1022407286104293408) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 974931) (lf 8559982885914686996500) (lf 974931) (lf 974931))) (node (node (lf 5435957263) (lf 139653278654564) (lf 5435957263) (lf 5435957263)) (node (lf 31339638464533) (lf 139653412601932) (lf 31339638464533) (lf 31339638464533)) (node (lf 103972048137830297449857048) (lf 120959030550590) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 1711436586065756220) (lf 8191075027137100775446) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 10805780629) (lf 9298167914032467279916) (lf 10805780629) (lf 10805780629)) (node (lf 17114325179) (lf 8486511200076538052698) (lf 17114325179) (lf 17114325179)) (node (lf 15101321433) (lf 7231817308207136849932) (lf 15101321433) (lf 15101321433)) (node (lf 3326247) (lf 999883785980313626) (lf 3326247) (lf 3326247))) (node (node (lf 123156108083344) (lf 1008908577555300406) (lf 123156108083344) (lf 123156108083344)) (node (lf 14564335817) (lf 1022398488803180558) (lf 14564335817) (lf 14564335817)) (node (lf 1080992019110461608) (lf 6789077437138304417806) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3473755) (lf 792723698397610020) (lf 3473755) (lf 3473755)))) (node (node (node (lf 598057) (lf 139650460065850) (lf 999920078051590232) (lf 598057)) (node (lf 97318390243469) (lf 1008908579166224442) (lf 97318390243469) (lf 97318390243469)) (node (lf 134704470204565) (lf 1022413883442593828) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056403) (lf 6789194534027151147028) (lf 2056403) (lf 2056403))) (node (node (lf 14027202705) (lf 17046741112) (lf 14027202705) (lf 14027202705)) (node (lf 1098979476296204436) (lf 8486484175180238897236) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 104576584825607806998102042) (lf 972891875365814352) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2072817) (lf 8560117995003019984918) (lf 2072817) (lf 2072817))) (node (node (lf 119857170497674) (lf 954862082686631988) (lf 119857170497674) (lf 119857170497674)) (node (lf 13624713411) (lf 8855464099248444571744) (lf 13624713411) (lf 13624713411)) (node (lf 827491) (lf 8191075021639542636556) (lf 827491) (lf 827491)) (node (lf 3522871) (lf 999920073890840602) (lf 3522871) (lf 3522871))) (node (node (lf 99517413531813) (lf 1008923970718318646) (lf 99517413531813) (lf 99517413531813)) (node (lf 14966989003) (lf 1044959917650018318) (lf 14966989003) (lf 14966989003)) (node (lf 2056429) (lf 7674539167076483022862) (lf 2056429) (lf 2056429)) (node (lf 3457381) (lf 6789194543922755797030) (lf 3457381) (lf 3457381)))) (node (node (node (lf 7379454317793767374980) (lf 139652204896340) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 104465417191590) (lf 1144052856300470330) (lf 104465417191590) (lf 104465417191590)) (node (lf 103367511432038939215052822) (lf 1044959919260631078) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7852433461) (lf 999880487445430292) (lf 7852433461) (lf 7852433461))) (node (node (lf 5704458261) (lf 1135001672419295276) (lf 5704458261) (lf 5704458261)) (node (lf 11511025036863824265240) (lf 8855473099850629562452) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 123160135155924) (lf 5903597691702104670220) (lf 123160135155924) (lf 123160135155924)) (node (lf 3293449) (lf 8191291199919214952470) (lf 3293449) (lf 3293449))) (node (node (lf 1279055281669750804) (lf 139650056945716) (lf 1279055281669750804) (lf 1279055281669750804)) (node (lf 8412670170696942895236) (lf 1135032458745413732) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108474179749) (lf 828739301277106188) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162439) (lf 7969786161343779700768) (lf 3162439) (lf 3162439))) (node (node (lf 1035920284480454790) (lf 1035953265466703926) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 62127843418129) (lf 1044959918052671508) (lf 62127843418129) (lf 62127843418129)) (node (lf 7315693613) (lf 7674638246268285353998) (lf 7315693613) (lf 7315693613)) (node (lf 3482023) (lf 7969849220534656024624) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204363) (lf 3539325) (lf 972885277557686332) (lf 1204363)) (node (lf 15637815465) (lf 1135009369000869946) (lf 15637815465) (lf 15637815465)) (node (lf 14295916739) (lf 1022413882771505178) (lf 14295916739) (lf 14295916739)) (node (lf 16175177961) (lf 7010438369321756573716) (lf 16175177961) (lf 16175177961))) (node (node (lf 79174300680324) (lf 1135030260326170720) (lf 79174300680324) (lf 79174300680324)) (node (lf 3959857203) (lf 139652607197260) (lf 3959857203) (lf 3959857203)) (node (lf 1777753) (lf 124807320944700) (lf 1777753) (lf 1777753)) (node (lf 13872496543863466033208) (lf 990876590483390486) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 3825410071) (lf 8265105209906579554348) (lf 3825410071) (lf 3825410071)) (node (lf 4094124085) (lf 8486529212276024311894) (lf 4094124085) (lf 4094124085)) (node (lf 53332690018385) (lf 5903633720499123699724) (lf 53332690018385) (lf 53332690018385)) (node (lf 3408159) (lf 7969786158045244817434) (lf 3408159) (lf 3408159))) (node (node (lf 4228046863) (lf 1026919679140855860) (lf 4228046863) (lf 4228046863)) (node (lf 5973286981) (lf 1022418279878557708) (lf 5973286981) (lf 5973286981)) (node (lf 62129454243941) (lf 5534689832924518449166) (lf 62129454243941) (lf 62129454243941)) (node (lf 3408215) (lf 990896382364074016) (lf 3408215) (lf 3408215)))) (node (node (node (lf 122887) (lf 126452763508790) (lf 999920076306759742) (lf 122887)) (node (lf 12550758563) (lf 9298122885732774887482) (lf 12550758563) (lf 12550758563)) (node (lf 119311307530389) (lf 124805307662368) (lf 119311307530389) (lf 119311307530389)) (node (lf 679987) (lf 720657308266528788) (lf 679987) (lf 679987))) (node (node (lf 3288604689) (lf 1135033558256893957) (lf 3288604689) (lf 3288604689)) (node (lf 101716973740197) (lf 17046634572) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709622509721) (lf 1044959920871243838) (lf 123709622509721) (lf 123709622509721)) (node (lf 16980549853) (lf 990882088041611286) (lf 16980549853) (lf 16980549853))) (node (node (lf 14563942553) (lf 1026915281094344748) (lf 14563942553) (lf 14563942553)) (node (lf 12819308705) (lf 1144037465284935770) (lf 12819308705) (lf 12819308705)) (node (lf 15101321377) (lf 8191048000041778364428) (lf 15101321377) (lf 15101321377)) (node (lf 3457325) (lf 7969849208440028119066) (lf 3457325) (lf 3457325))) (node (node (lf 12013838499) (lf 139650459451446) (lf 12013838499) (lf 12013838499)) (node (lf 6107537483) (lf 1022407284896333838) (lf 6107537483) (lf 6107537483)) (node (lf 1080992018976014504) (lf 7305586271203111387150) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3277151) (lf 8191147092427720228900) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1384583) (lf 8053686277) (lf 1384583) (lf 1384583)) (node (lf 1062946280693907620) (lf 1026922977675739194) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 9002984002601856041108) (lf 1022424878559035428) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1728691) (lf 828743699323617300) (lf 1728691) (lf 1728691))) (node (node (lf 10134659219) (lf 139654889177095) (lf 10134659219) (lf 10134659219)) (node (lf 34638441930791) (lf 1144034166347350100) (lf 34638441930791) (lf 34638441930791)) (node (lf 121510733439131) (lf 1044959922079203408) (lf 121510733439131) (lf 121510733439131)) (node (lf 3162371) (lf 120956345876502) (lf 3162371) (lf 3162371))) (node (node (lf 981886983751221386) (lf 139650056765492) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1613893) (lf 9298194964217533874272) (lf 1613893) (lf 1613893)) (node (lf 1876195) (lf 7231862344203410636812) (lf 1876195) (lf 1876195)) (node (lf 3359035) (lf 6789140497428692369440) (lf 3359035) (lf 3359035))) (node (node (lf 8412490009117514285188) (lf 1135024762163740726) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14966988943) (lf 1022407285298987028) (lf 14966988943) (lf 14966988943)) (node (lf 1859755) (lf 6493974567954688507918) (lf 1859755) (lf 1859755)) (node (lf 3408231) (lf 936839987327369254) (lf 3408231) (lf 3408231)))) (node (node (node (lf 10403029131) (lf 1008923973335646294) (lf 10403029131) (lf 10403029131)) (node (lf 104465014505614) (lf 1026937269984591948) (lf 104465014505614) (lf 104465014505614)) (node (lf 135804653084887) (lf 1022424879364341808) (lf 135804653084887) (lf 135804653084887)) (node (lf 16443547861) (lf 8191210134026410508308) (lf 16443547861) (lf 16443547861))) (node (node (lf 117110136316053) (lf 8043618180232095678508) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416622745) (lf 1144046260975435860) (lf 12416622745) (lf 12416622745)) (node (lf 138553499295956) (lf 7674485122781442850828) (lf 138553499295956) (lf 138553499295956)) (node (lf 3211535) (lf 8560289131788860375062) (lf 3211535) (lf 3211535))) (node (node (lf 2214813719) (lf 8855392017465150701620) (lf 2214813719) (lf 2214813719)) (node (lf 12027664485213765386246) (lf 1144046262183395430) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 9003056068993060733092) (lf 972854491232043020) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3293511) (lf 828750296393383968) (lf 3293511) (lf 3293511))) (node (node (lf 3825541159) (lf 139653278367798) (lf 3825541159) (lf 3825541159)) (node (lf 12396716473473078722576) (lf 1022413882503069718) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16175177957) (lf 7305739393590442262542) (lf 16175177957) (lf 16175177957)) (node (lf 3506547) (lf 1044956071641022512) (lf 3506547) (lf 3506547)))))) (node (node (node (node (node (lf 286727) (lf 3449251) (lf 1044936275599523896) (lf 286727)) (node (lf 3825606697) (lf 139654083772470) (lf 3825606697) (lf 3825606697)) (node (lf 1080987069898621072) (lf 1022425977131155478) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 16980484269) (lf 999877188910546958) (lf 16980484269) (lf 16980484269))) (node (node (lf 13624270987) (lf 117656670634070) (lf 13624270987) (lf 13624270987)) (node (lf 1450157) (lf 139652204494924) (lf 1450157) (lf 1450157)) (node (lf 122609976631495) (lf 124809335144496) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121147479) (lf 990910675210141716) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237015) (lf 9297996777246626889772) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550600218) (lf 8412697199984778100822) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6376087639) (lf 6493920523659648335884) (lf 6376087639) (lf 6376087639)) (node (lf 3227925) (lf 7231844337501482516506) (lf 3227925) (lf 3227925))) (node (node (lf 4228128791) (lf 1144031965176578100) (lf 4228128791) (lf 4228128791)) (node (lf 14430036163) (lf 139654083838064) (lf 14430036163) (lf 14430036163)) (node (lf 108203214782563847118798886) (lf 990896381021896716) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3457357) (lf 855771894291857440) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1597603) (lf 139649520541740) (lf 120960238354492) (lf 1597603)) (node (lf 3959791659) (lf 8486457139288823463994) (lf 3959791659) (lf 3959791659)) (node (lf 14698569923) (lf 1022425977399590938) (lf 14698569923) (lf 14698569923)) (node (lf 132506789224625) (lf 6493947549655459119124) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 9731956875) (lf 1035953265466703877) (lf 9731956875) (lf 9731956875)) (node (lf 12148170899) (lf 139653009899596) (lf 12148170899) (lf 12148170899)) (node (lf 66526963769429) (lf 124809065988156) (lf 66526963769429) (lf 66526963769429)) (node (lf 2072827) (lf 720658407778156566) (lf 2072827) (lf 2072827))) (node (node (lf 3825475609) (lf 8265123224305089069100) (lf 3825475609) (lf 3825475609)) (node (lf 4094074925) (lf 1080981566367072342) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401457315872) (lf 990874390789013516) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3195173) (lf 7674674281662374150170) (lf 3195173) (lf 3195173))) (node (node (lf 10551960982613844508694) (lf 1080962874669400116) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 13490512069) (lf 1022431474018287628) (lf 13490512069) (lf 13490512069)) (node (lf 66527500738633) (lf 7674512145478718750734) (lf 66527500738633) (lf 66527500738633)) (node (lf 3211609) (lf 8191291205416773091360) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1237127) (lf 17046757430) (lf 8560289157077627813956) (lf 1237127)) (node (lf 26941055082509) (lf 8855419042361449857082) (lf 26941055082509) (lf 26941055082509)) (node (lf 134705007239381) (lf 1022435873407041568) (lf 134705007239381) (lf 134705007239381)) (node (lf 2007251) (lf 8191075026037589147668) (lf 2007251) (lf 2007251))) (node (node (lf 11879456911) (lf 131950456012912) (lf 11879456911) (lf 11879456911)) (node (lf 134702591025301) (lf 8486466160781729382484) (lf 134702591025301) (lf 134702591025301)) (node (lf 1008925627905540248) (lf 124809335308356) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17114587327) (lf 7969786155846221561878) (lf 17114587327) (lf 17114587327))) (node (node (lf 745499) (lf 1080958476622889004) (lf 745499) (lf 745499)) (node (lf 1515697) (lf 1080983765390327898) (lf 1515697) (lf 1515697)) (node (lf 123709890896033) (lf 6789122472035066576908) (lf 123709890896033) (lf 123709890896033)) (node (lf 3375413) (lf 8191237158922709663770) (lf 3375413) (lf 3375413))) (node (node (lf 88253503491431971867082756) (lf 963886874261880886) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14698504331) (lf 1022424877082640398) (lf 14698504331) (lf 14698504331)) (node (lf 909387) (lf 8559964868217642598414) (lf 909387) (lf 909387)) (node (lf 3473761) (lf 8560118002699601379364) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1646725) (lf 1008922871206674437) (lf 1646725) (lf 1646725)) (node (lf 11879669903) (lf 9298194943326812946490) (lf 11879669903) (lf 11879669903)) (node (lf 52232775721031) (lf 1044959919126413348) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121131093) (lf 990893083023835156) (lf 8121131093) (lf 8121131093))) (node (node (lf 12013723795) (lf 810742498980167724) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730988573316399126) (lf 9298167936022699835476) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9224371956933029675162) (lf 1044959922616074328) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3449251) (lf 7969849206241004863510) (lf 3449251) (lf 3449251))) (node (node (lf 4093861909) (lf 9297996781644673400884) (lf 4093861909) (lf 4093861909)) (node (lf 97926681079912863791333380) (lf 139653010096224) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731139018789) (lf 747674507984289804) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522875) (lf 747685503100567584) (lf 3522875) (lf 3522875))) (node (node (lf 56628540153895) (lf 1135026961187029046) (lf 56628540153895) (lf 56628540153895)) (node (lf 114362766901390) (lf 1022424877485293588) (lf 114362766901390) (lf 114362766901390)) (node (lf 1941613) (lf 7674566188674247294990) (lf 1941613) (lf 1941613)) (node (lf 3359083) (lf 882802288551755824) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 548899) (lf 3219847) (lf 891817184522125372) (lf 548899)) (node (lf 11879653543) (lf 954865381221695546) (lf 11879653543) (lf 11879653543)) (node (lf 5704933443) (lf 124809334931478) (lf 5704933443) (lf 5704933443)) (node (lf 62129856913457) (lf 8191210130727875624974) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1155085) (lf 1008926172358901850) (lf 1155085) (lf 1155085)) (node (lf 1974449) (lf 1080981565829988428) (lf 1974449) (lf 1974449)) (node (lf 135804653068439) (lf 1022424879901212728) (lf 135804653068439) (lf 135804653068439)) (node (lf 17114783975) (lf 6493947550754970746902) (lf 17114783975) (lf 17114783975))) (node (node (lf 83573018345606) (lf 1080958476085723180) (lf 83573018345606) (lf 83573018345606)) (node (lf 105015911211163) (lf 1144034166481567830) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101321431) (lf 7231790286609372577804) (lf 15101321431) (lf 15101321431)) (node (lf 3293463) (lf 8191075029336124031002) (lf 3293463) (lf 3293463))) (node (node (lf 6375858209) (lf 9298140896832749518900) (lf 6375858209) (lf 6375858209)) (node (lf 8486466154191170060422) (lf 1022398488668962828) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108608413863) (lf 7969930265536739541004) (lf 128108608413863) (lf 128108608413863)) (node (lf 3244369) (lf 120957016965152) (lf 3244369) (lf 3244369)))) (node (node (node (lf 303109) (lf 98965107179572) (lf 999917870841004092) (lf 303109)) (node (lf 1417387) (lf 1144030866067587130) (lf 1417387) (lf 1417387)) (node (lf 48933972369429) (lf 138003474497562) (lf 48933972369429) (lf 48933972369429)) (node (lf 958547) (lf 7674539170375017906196) (lf 958547) (lf 958547))) (node (node (lf 1140973581) (lf 125352379449351) (lf 1140973581) (lf 1140973581)) (node (lf 1482805) (lf 139653278367820) (lf 1482805) (lf 1482805)) (node (lf 103971162662587912732344344) (lf 127558583386172) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2072701) (lf 7674566193072293806102) (lf 2072701) (lf 2072701))) (node (node (lf 10805780631) (lf 1144034163662995500) (lf 10805780631) (lf 10805780631)) (node (lf 1564735) (lf 139652339007574) (lf 1564735) (lf 1564735)) (node (lf 15101321437) (lf 6789095450437302304780) (lf 15101321437) (lf 15101321437)) (node (lf 3326245) (lf 936833390257602586) (lf 3326245) (lf 3326245))) (node (node (lf 794657) (lf 139650057306164) (lf 794657) (lf 794657)) (node (lf 14027399365) (lf 124809334849548) (lf 14027399365) (lf 14027399365)) (node (lf 132506789404901) (lf 5903633721598635327502) (lf 132506789404901) (lf 132506789404901)) (node (lf 3359067) (lf 1044956070567280672) (lf 3359067) (lf 3359067)))) (node (node (node (lf 335889) (lf 1080966174076698682) (lf 8560262142076933308496) (lf 335889)) (node (lf 90673421238057828838834188) (lf 8412724206189379584058) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 134704738771093) (lf 1022439171941974048) (lf 134704738771093) (lf 134704738771093)) (node (lf 2023635) (lf 7010501419716539875348) (lf 2023635) (lf 2023635))) (node (node (lf 14026940557) (lf 139654083960944) (lf 14026940557) (lf 14026940557)) (node (lf 1098979476296319124) (lf 1144031967324061780) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12765696389844703002650) (lf 124809335324742) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2089213) (lf 7010591492808599076886) (lf 2089213) (lf 2089213))) (node (node (lf 120409073868947) (lf 139649520435244) (lf 120409073868947) (lf 120409073868947)) (node (lf 1597507) (lf 139652607443034) (lf 1597507) (lf 1597507)) (node (lf 15101272225) (lf 7674566187574735667212) (lf 15101272225) (lf 15101272225)) (node (lf 3522869) (lf 8191291202118238208026) (lf 3522869) (lf 3522869))) (node (node (lf 99517413499043) (lf 1080980466318344246) (lf 99517413499043) (lf 99517413499043)) (node (lf 12249124497688531386380) (lf 124809334865934) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 614443) (lf 693632411967373326) (lf 614443) (lf 614443)) (node (lf 3375461) (lf 120957285400612) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1384601) (lf 116556286296069) (lf 1384601) (lf 1384601)) (node (lf 12819194023) (lf 1144046259230605370) (lf 12819194023) (lf 12819194023)) (node (lf 103367511432038939215151174) (lf 1022425978204897318) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8389566517) (lf 936830091722719252) (lf 8389566517) (lf 8389566517))) (node (node (lf 7748434236364146507923) (lf 1008900880973873196) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279136297) (lf 1026937271326900308) (lf 66524279136297) (lf 66524279136297)) (node (lf 123709890978005) (lf 5460875833932270125068) (lf 123709890978005) (lf 123709890978005)) (node (lf 3211529) (lf 990899680227917846) (lf 3211529) (lf 3211529))) (node (node (lf 4093911053) (lf 1080962874132234292) (lf 4093911053) (lf 4093911053)) (node (lf 125908377215173) (lf 1144040764490956900) (lf 125908377215173) (lf 125908377215173)) (node (lf 130307766132901) (lf 7969786150348663422988) (lf 130307766132901) (lf 130307766132901)) (node (lf 3195205) (lf 792721499374354464) (lf 3195205) (lf 3195205))) (node (node (lf 88859811120682653817520134) (lf 123153356161078) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1712209) (lf 120956211978260) (lf 1712209) (lf 1712209)) (node (lf 7584194605) (lf 8560009904213916385294) (lf 7584194605) (lf 7584194605)) (node (lf 3408241) (lf 120958090706992) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1335429) (lf 3441021) (lf 999903577189630012) (lf 1335429)) (node (lf 12416524453) (lf 1035930175722324026) (lf 12416524453) (lf 12416524453)) (node (lf 6107586579) (lf 1022405086678351898) (lf 6107586579) (lf 6107586579)) (node (lf 13577312605488510992432) (lf 5903633724897170210836) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 81000834017446539126980612) (lf 139652607197191) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 132503030833297) (lf 1008926169741606988) (lf 132503030833297) (lf 132503030833297)) (node (lf 9076770979996205891734) (lf 124809335210040) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 66527500640313) (lf 7231817313704694988822) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1253401) (lf 8855392013067104190508) (lf 1253401) (lf 1253401)) (node (lf 1126002723126591642) (lf 1008923972329013334) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 17114587351) (lf 8191020978444014092300) (lf 17114587351) (lf 17114587351)) (node (lf 3490077) (lf 792718200839471130) (lf 3490077) (lf 3490077))) (node (node (lf 4228079631) (lf 1144037462734798900) (lf 4228079631) (lf 4228079631)) (node (lf 5973286983) (lf 1022407284762116108) (lf 5973286983) (lf 5973286983)) (node (lf 1044962122311188646) (lf 990910674673270796) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3473749) (lf 7305766425083811184672) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1351813) (lf 116557158711350) (lf 8560172060188781084734) (lf 1351813)) (node (lf 1400995) (lf 8486466146488078221370) (lf 1400995) (lf 1400995)) (node (lf 12544308434414017740820) (lf 1022408385615937568) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 974899) (lf 6051252713483388846100) (lf 974899) (lf 974899))) (node (node (lf 2214731789) (lf 1080990361923141637) (lf 2214731789) (lf 2214731789)) (node (lf 33538661720085) (lf 131949449314380) (lf 33538661720085) (lf 33538661720085)) (node (lf 123709622509781) (lf 124809335259198) (lf 123709622509781) (lf 123709622509781)) (node (lf 1711436586065690684) (lf 8560009908611962896406) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 12416393365) (lf 1144037462197927980) (lf 12416393365) (lf 12416393365)) (node (lf 2089151) (lf 8855446081551400173658) (lf 2089151) (lf 2089151)) (node (lf 123710025179297) (lf 7674539165976971395084) (lf 123710025179297) (lf 123710025179297)) (node (lf 3375405) (lf 1044919782925107226) (lf 3375405) (lf 3375405))) (node (node (lf 2617548835) (lf 1026922976333217846) (lf 2617548835) (lf 2617548835)) (node (lf 15638077641) (lf 1022399588314824718) (lf 15638077641) (lf 15638077641)) (node (lf 8855486620552901755048) (lf 675618013457858574) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3490139) (lf 7010555471708161441828) (lf 3490139) (lf 3490139)))) (node (node (node (lf 79791760605869320014184452) (lf 139650459451399) (lf 1044956074325377112) (lf 79791760605869320014184452)) (node (lf 130304007577741) (lf 9298167921729048674362) (lf 130304007577741) (lf 130304007577741)) (node (lf 9003002018649834406084) (lf 1022418281489170468) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056371) (lf 792714902304587796) (lf 2056371) (lf 2056371))) (node (node (lf 7674638256168252850316) (lf 17046634503) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 34638441930803) (lf 8855419056655101018196) (lf 34638441930803) (lf 34638441930803)) (node (lf 122610379350227) (lf 1022435876628267088) (lf 122610379350227) (lf 122610379350227)) (node (lf 2072801) (lf 855766396733718550) (lf 2072801) (lf 2072801))) (node (node (lf 119859250946194) (lf 1008905279020384308) (lf 119859250946194) (lf 119859250946194)) (node (lf 14161584323) (lf 1026943868396666976) (lf 14161584323) (lf 14161584323)) (node (lf 843875) (lf 8560009903114404757516) (lf 843875) (lf 843875)) (node (lf 3227961) (lf 1044956070164627482) (lf 3227961) (lf 3227961))) (node (node (lf 125906229469349) (lf 1026938369496236086) (lf 125906229469349) (lf 125906229469349)) (node (lf 14027415695) (lf 1022399588717477908) (lf 14027415695) (lf 14027415695)) (node (lf 1941707) (lf 7969687072256372719630) (lf 1941707) (lf 1941707)) (node (lf 3506533) (lf 792724797909237798) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1006739467) (lf 139652204494855) (lf 1006739467) (lf 1006739467)) (node (lf 96768433111182) (lf 963886874261880908) (lf 96768433111182) (lf 96768433111182)) (node (lf 103367511432038389123694614) (lf 1022418282294476848) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16980549861) (lf 1044916484390223892) (lf 16980549861) (lf 16980549861))) (node (node (lf 5704687637) (lf 139649519894572) (lf 5704687637) (lf 5704687637)) (node (lf 94300641405253634983526424) (lf 1035944470581657684) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1135030266232520916) (lf 6493893502061884063756) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3326217) (lf 990910675344359446) (lf 3326217) (lf 3326217))) (node (node (lf 1279055281669750796) (lf 7896161325630509187124) (lf 1279055281669750796) (lf 1279055281669750796)) (node (lf 1026937276495052932) (lf 139653278531684) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 130307497435301) (lf 7231952416195958210572) (lf 130307497435301) (lf 130307497435301)) (node (lf 3211591) (lf 990888685782564896) (lf 3211591) (lf 3211591))) (node (node (lf 1384489) (lf 1080989262411497526) (lf 1384489) (lf 1384489)) (node (lf 62128917192721) (lf 1022401787874983958) (lf 62128917192721) (lf 62128917192721)) (node (lf 8389501005) (lf 8191147080333092323342) (lf 8389501005) (lf 8389501005)) (node (lf 3359091) (lf 990899681972748336) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1335435) (lf 3383707) (lf 120959432949820) (lf 1335435)) (node (lf 15637881001) (lf 139650459598906) (lf 15637881001) (lf 15637881001)) (node (lf 14295916691) (lf 1022418280818081818) (lf 14295916691) (lf 14295916691)) (node (lf 16175177937) (lf 7674521155976508391444) (lf 16175177937) (lf 16175177937))) (node (node (lf 94567463469188) (lf 139653009899525) (lf 94567463469188) (lf 94567463469188)) (node (lf 3959873587) (lf 1026943867054456908) (lf 3959873587) (lf 3959873587)) (node (lf 53332287348821) (lf 124807723647036) (lf 53332287348821) (lf 53332287348821)) (node (lf 13872496542763149099064) (lf 8191048005539336503318) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 5972893719) (lf 8412679162496524402732) (lf 5972893719) (lf 5972893719)) (node (lf 68723570860085) (lf 1026938370838528086) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332690018337) (lf 6124994649384040972300) (lf 53332690018337) (lf 53332690018337)) (node (lf 3440927) (lf 990888685379911706) (lf 3440927) (lf 3440927))) (node (node (lf 6375530511) (lf 1144039661758087220) (lf 6375530511) (lf 6375530511)) (node (lf 7047028805) (lf 124803965485068) (lf 7047028805) (lf 7047028805)) (node (lf 66527500755045) (lf 5903624714399380570126) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424599) (lf 8191210140623480274976) (lf 3424599) (lf 3424599)))) (node (node (node (lf 188423) (lf 131950321729590) (lf 7969930296323065118788) (lf 188423)) (node (lf 12550758539) (lf 1144031965579231290) (lf 12550758539) (lf 12550758539)) (node (lf 121510330785989) (lf 1022421579755667488) (lf 121510330785989) (lf 121510330785989)) (node (lf 111830139851395718072385586) (lf 7010483405318030360596) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5436088337) (lf 139653412601861) (lf 5436088337) (lf 5436088337)) (node (lf 101716973740181) (lf 139654889177164) (lf 101716973740181) (lf 101716973740181)) (node (lf 1008925627905638600) (lf 1022425980218163268) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 16980484317) (lf 7231871356900223533078) (lf 16980484317) (lf 16980484317))) (node (node (lf 14564139161) (lf 9298185928430976794668) (lf 14564139161) (lf 14564139161)) (node (lf 1564857) (lf 1026940569861783642) (lf 1564857) (lf 1564857)) (node (lf 123709890961617) (lf 8559982881516640485388) (lf 123709890961617) (lf 123709890961617)) (node (lf 3506477) (lf 990896381961420826) (lf 3506477) (lf 3506477))) (node (node (lf 12013854883) (lf 117653516156982) (lf 12013854883) (lf 12013854883)) (node (lf 1663171) (lf 1022408384407977998) (lf 1663171) (lf 1663171)) (node (lf 893027) (lf 7674521152677973508110) (lf 893027) (lf 893027)) (node (lf 3318163) (lf 8560081973902582349860) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1646727) (lf 17046274053) (lf 1646727) (lf 1646727)) (node (lf 8707655931444491223180) (lf 9298185936127558189114) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 9003002017000365523092) (lf 1022431475628900388) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9224480056518695862450) (lf 7010591491709087449108) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10403094675) (lf 6862999537914772619308) (lf 10403094675) (lf 10403094675)) (node (lf 34638441930775) (lf 8412724220483030745172) (lf 34638441930775) (lf 34638441930775)) (node (lf 121510733373595) (lf 120960775381080) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195139) (lf 999881586957058070) (lf 3195139) (lf 3195139))) (node (node (lf 2214813717) (lf 8043618184630142189620) (lf 2214813717) (lf 2214813717)) (node (lf 55530505150531) (lf 1144040764222521440) (lf 55530505150531) (lf 55530505150531)) (node (lf 1892579) (lf 7674584201973245181964) (lf 1892579) (lf 1892579)) (node (lf 3391803) (lf 738678303845810208) (lf 3391803) (lf 3391803))) (node (node (lf 8412526037914533249156) (lf 139652338729014) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14966939847) (lf 1022408384810631188) (lf 14966939847) (lf 14966939847)) (node (lf 2056395) (lf 6789122473134578204686) (lf 2056395) (lf 2056395)) (node (lf 3424615) (lf 7674728331454972461094) (lf 3424615) (lf 3424615)))) (node (node (node (lf 11476770955) (lf 1026938371845161046) (lf 11476770955) (lf 11476770955)) (node (lf 1450033) (lf 1035944469373550668) (lf 1450033) (lf 1450033)) (node (lf 122610110881943) (lf 1022425978875985968) (lf 122610110881943) (lf 122610110881943)) (node (lf 16443547829) (lf 990899680093700116) (lf 16443547829) (lf 16443547829))) (node (node (lf 810731505810817156) (lf 8264979109117012951084) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101716906541208) (lf 1135023662652391508) (lf 101716906541208) (lf 101716906541208)) (node (lf 1826911) (lf 990869992742436876) (lf 1826911) (lf 1826911)) (node (lf 3244303) (lf 6493974574551758274586) (lf 3244303) (lf 3244303))) (node (node (lf 2214813711) (lf 954862085102796852) (lf 2214813711) (lf 2214813711)) (node (lf 12027736542807803314182) (lf 1135033558257041510) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9003074083391570215076) (lf 120955674787852) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3342663) (lf 7231952427191074488352) (lf 3342663) (lf 3342663))) (node (node (lf 7046766631) (lf 126451891093558) (lf 7046766631) (lf 7046766631)) (node (lf 15101206729) (lf 1022418280549646358) (lf 15101206729) (lf 15101206729)) (node (lf 16980517101) (lf 8191183109130111352846) (lf 16980517101) (lf 16980517101)) (node (lf 3252619) (lf 855785088431390776) (lf 3252619) (lf 3252619)))))))
set_option maxRecDepth 524288 in
private def p32554 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9da8bac6a30d4a292a8b9c6a316a145c62b185dd03be097a8b7c41908b945b66c38e7b02d63e728b5c15f02d634ea755ce8902d636626f2cde51d56064478351699e1a3acc0c88deaa273006400d81548d731a8435c4813a272204a8b3c66b0be21ace35086b2a2cb4584715473d8fea1cf28b1c165182d1ad635086b4a01b40642b3900ca2c31f546a481651e051f560af816b1a611ae635c875c8e9b0ae43ea87f50e99457e019803722bb0a24117825ea2b7071462c515983f231d28a4c7f50fa91bc63ff86f100ad0ff61fe914900ad455e3e98807102d1fe640a87f90c7d1c1640787048e031d143df8700a2ab1d5c3a14753900e1d4a3fdc8070ff618fa3a4c8150e91454e3c686f9901e1be28a8c0d300e9453e1ae8432a29b1e4c21a514b896a1bce02b86f30f51452637887ff0f1d1ca63ff8728916b22c445a8074a28f032403a4159827e01d20abc159003a055a358c28904f11186833866d0b821ac222cc4590c8e11828a2d13509d617942148427046a08c40145143835e14a28a0c35906a6115a89fc6a3053e053484384cf0ecf1d9c3b587b8a27b0ef428186eb213314a43d7d0990f5d44ce346913288ef04243d984770f3f201c3cf45b5883616d2853c6a50296429a4adc76b0ecd1f8614382748d9b1fd43f045e78d4a0a7c1988302893326bc2618499131a145436689650932263419285e712b544de3e185268bcf1a9414f83310bce1024210841b130a25fc346866d2141179e35285d70baa13b40a185e7060a440e84d88108933126436689650d9e26b42f38811103e1ebc4b89063877a1baa2f3c6a50bce1ac435b866b0646267430288e68f93104c28084cc8dd71a940a6850309a11b3689b898d028e176489b898d0f92145c4c284130bae1b344d686a12206179c26787af103e204435886b70cd6267430290e48d9b26bc37586cd13251bae89b898d135e1f2437586ad0d8e179432d83108dd71a8c88185e70bfe181c4b889a711ce0ef41f88095079e1e0437587af20c544ee87785e4a27320543e151378f9214544d751358bb61964275513382120b9a898c3f10a5144be1d98074a0c31ab482e831720c20aa415590f8a25b1bcc02b505d8d5a178c11e823f20b91d5e3ff87568eb71efc3ad512b882611c288ec4b7223944a62c785b88fd31fa42e851278782179287ac6ad0cba0aa415590f509d944962138028a24719b44bf46e58dca204a890c6ad04720ccc18a511f8472179288ec4190929446e324865d08b5442e35682390672442a88cc6d3135d445e40f87aea22b1b3c4d7511387e225c284bc6ad02a20f1c84b91118d5a08fc0a88316a21f01b403881b4a21b1ab411c83148f930ccc88646e98dd21f22886c6ad04720c4432886c9135d436e02b90db05f1442e3648651062144260728114a20f19e422d5105893e11c2261c6cf135912fe174827f0699107e25f80710985107620e841f0051440e8818985135e141424c5103935e1a4427f91018d5a0cd436444998da6264a249c4990c9e124a87fc3c3077e00a287ec55f071a1a4c2cc50fb842608342bd47e78dd61f9c2e847b78dd21eda3d8c8150f6143e61e390f4a1ef022c0a790f5878a00a2879c02502a943c62ce8586a1df15842b18028a1db20643c3c7f50f0d43ae2ae86770c0615ea874c23904f1439e2ae86052179439619688e68fbf201c3ef50e38266043a870c5eb21bf1a8435850dd8f5e207c40850db8eb21bce3f686f285ab00dc10681b903bd0b2e165864905a9436621084e6a1af038c070865ea1ab0a8c18850d3810208ec2f250d18ca21974248447988f211f432f50cf806a04dc03a50cd8b1e0eb485950cb837207740ed90c98cfe0b3a863c1b903b9431616782cb0cfe08642dc50c3859e1a042b88374a18315742b08372a17f083c106825ca17b1ab411985e4a17704fc1dc90baa167012485950bb8092084403a4f6581be03fa7b1cf6509b63d8a85cc20705e942de0a98155061e138c2f250b581be04dc07f50b383ea009c1c744878916121c32f50b18c46101a857c04b075a01d2856c55f0d521a3c32f50ab81be0b0c07f409b8066026a393c80f0e4d1dd61068774a1530cf41a28fe48eeb01240dc81f4802f012410881f5002e01d23afc80d0ee91c7618581ab0ebe205438e46b98dd6204435c50a7861218f426950a58466098c12e831700fa033404e46e7838a0c9c37350a3876e01d2850d0a10d722044375875d0fee0c0c2e6863ea14316fc2e1863f06061fec4038760a13f0374081509d883613bc841c6ab0a1a420a373c3630ce202542aa856d0fa61b9c39d878520f6173c1e8509b903e1d7284cc81f0f81425e32e84eca0b7416c2765095870e00a2849d00d1af20f2480850918d5a08cc18a507b8bf641ea847c60704c1423615182d2a117023c0e18262a113127c29245798aba15e2837c6ab20dd421e0a6830aa10b1aac210851121070f0427250818d56108428883c109d941fe33785f906521aca83ec8150ebd41ee04a824ea0f30ecc2dd507784ba0cec1665075866641c2839c1af0a4d41c63568239062141be1e0842109d941b633185f70d6541ae14f8308a0d30aa40fa50678d46103426650658cf21b02831c14709a14186275865d062d417e04a8176a0bb13ac82dc427085200a22dac4f309c916ce2d980730b69) (ReplayFast.packedGroup 6 0x1a0416748f3a3da23ca907c3410621482620d9206a3cb1ba440548f38db6281490489ed23ca23ca8fec10f20db01a420349c1828a0c12479c9c111e6280c836881110361c6c37491fd035e450c29383ef094a27641e0869120de0fa4364814301460cbc0d45209a4121b6a906c2a3059d48264f689e5140a47942818a030cc6051c47992090d6a0cbc4089117099e104c4ec920b8d221b22904c503035e051c47986b51022206c38d91170dd2069c2678527020e1024209849d13b21a4424a520787821392902c3410d91384677c81851c21480e097810ea4030f240bb51ff83b218142bf51fd8a0a27648fdc69113730cdc364495980d21322479c325065a0cac4dc88f312b2479e19a91e2a3cb479428691e6a3f3089c18351f78f7e1d828f3d1e7140d47d62058432a3cf479c35791e523e7145436d51f184660c428f7c2a30cbd47968f291ed8da6281a8f2d1e5140d47ae2f8866b21bd47a635786daa3cf1b3c50251d9881a47628f2c9ed13ca13fc501851713b2474620991d0a30311c48c084cea3c708cc86a51e1847a08fc20e51df80fe026a8eec1cf04b9476e38b8176a3b3129c36f51d7871a164a8eac35706e1474e2528526a3a3129436f51cf8ed61e3a8e6d1490ad1472e0a3905e8f2f0d8c2f98671081610cc3cb879322921e442b4846f2393166c1bd8592a38f1b9486f51c58836115a8e1c799103547063599103060946fe3d0863ea37b1a3c8ddc3ab0772164a8dcc68f0b32164c10985bca36f106422b40a78476029c13c51b586e6115a8d9c32b0d6546c63369184a35f0d943b48056a35b1edc31f51918c0646428d5c6e5100546a607291a78262043a8d2c6650b3e1a6a89bc21f0b7511862309136a3471efc3d951a18cc6129c23088030d39467e13c827b046e07d28cec79f0f65466e3a286eea33304dc07f5197a1ae03fa8cac6ef0e8a0a0a8c9c59f20d717cc83547af83b20b3237ec5f90d651b7e0d781470f5d11863d886e508c101e603c80a504561b7c37e51918cee15e28c7c0e502a546361de87c8a317106c272505f835e417a3d7c4cf0f5e149a8c4c569230f10cc3cc87d6a30b17dc86f51838bee44fc86e90dea2e3440c183515d81a606d28a2c47b098d44fe20983bd0999432e1bd8584a18708742db50ab81ca043a853c667094e1a62852c14721430ef426850878dde1d14142506b86c615a2833c4a50d31416e10e85ba903f0d4c1c7481589421a62407c3bd20cd20363559144900f00e486148058d5a429238ec6a50e391ffe35090a08ffb15748b847f7877a429a3fac331227d118635084608fe71aac82d47ed806e432a3f5c6a5210d1f560b687d48fd318048ae47c98d461f223edc137215516262ab8588860f1a9418345698aaa15a22c2c5570b09072601781c8839700bc0e541c7805e071a1b3c03106cd0d96018836486d300c41b440978056025a085c03f021503e601680f8814b00f405241ed808207b20f7c04103dd07ae02081ea86d700c41b541cd805e07320f8c04103e11f46352906a86ff010c1bf438180860e021bec04306f90e0e02183828b0f155c2c34739902a1ce238ac8150e291e0e40a87828f9720543e846f5903e1bd23cdc81f0fb51e4640f879a8e37207c38d46e18fda1b823b8c7ed0ee11cae3f6872a8ef71fb43c847798fda1dea383c7ff0e0d1dae3ff87788eab1dac3aa474f8ed61d3a391c76b0e451c663b587188f431f2c3d047998f961e623c4c7cb0f111c863e587208e2f1f2c38b47e58fea1fa23e9c7f50fe51efe40388048e97201c3a54795900e1e523b9c8070fa51da63b487728f5b1da43d6477f8ed21dfa3b7c7bf0fc91d163df87448e671efc399472d8f7e1cb236fc80f0dbd1cc6407876e8dbb203436e46f7901a1cc231fc7fd0c7d1bd63fb863e8ba31fac2e840578dee015a377c6f500ad1bb637780568dc71bb402b40118dc60042370c6e100211b7e36f8010a1e3182c2ab90f086071a94181430b8d4a0c2a182c6a506090c2635283088d6f1a8435b506d8d4241b2268c6a309a1135635184d4899b1a8c26644cf8d46133a269c6a309a515ae2aa856a8adb15542b646e78bf61b9a871c04721c51ac611786b0a0cb1a9c83250fb8aba43ea884c0472211436635590d8a1ab1ab486a50c7841a431a85ac0352169433610990cc9ecb00d47b241f5809207d21c7c04b071d1b2635486c883bb00dc0ee5069809241a2274c6ab09d1139e35584e686331ab418c44ed8d5613b2272c6ab09c913ae35584ea8b6b1aac2da409f8066027a04ec03301390d6e2b0835a820700d40814101806a040207fc03501fd16662af8598a13f00d484f4111808e044208ac0470229044e0238112814300cc050410f808e043a082c035020915ee2ae857a8afb15742be45978abe165a2cac55f0b29164e2af859283b700dc0ed41e3806e078a0efc03703bd078601b81e086e700e41b9437180720dc21bbc03906ed0dd601c837486f300e41bc43118d5a0c42189c6ad06250c563568314862f1ab418b507f8d4241fa2bfc55d0afd1b0635386c0a2eb1a848ba51738d4245ca8afc60122bd44d63559134a18300e4860518182fa149a36ec6dd0021021e04385e4a2ff136c0ab475d8eba207c4008698a2fb0e3c2b083590cbd45ee2118425005145e67eb8fe105c23b128bbc0450092)) (q (ReplayFast.packedGroup 6 0x4cfe0ec860504b94cf63e587eea67716942b593370d354ce62d28568a66f1f2c40151cda39a202299ac45105954cce1328261039e08d40145331864a1ada997c66f063e1aca996c5eb2365493e302924ea65719b486f5329880e03241f6410d8046007408692aea64f0ad40e3532581d2039c32f532380f6030c04e532183e609d298fd25d02a54c760f586e2a63710c406d80f8a6330aa411e8316a62f04d408041ed8b0607b298ac6050af51e3e3c783f88e6b160c0f683830efe1cd20f5c6f703d54c4e01580bb0dc54c462c58481071d44be09d80c5225d4c3e33f857ea61b1dfc388530b88620d441b2497b81e20ad4218845d05a225ea984c5bb260f01bc263530581aa101a981c069098d2486320864f08b5244e49084a7094a244a490c919093e2482980c13d098d4bfe07290e2a5fb0e6437852fb8bae178c12e52f985f60d3297bc60725eb19ec36052f3824a036c235810a85ef0134027869705ed4bc62a58406a5df0a9c17f52ed8aea0dd2975c0eb0cbd4ba60de81dea5cf0b0407f42c98432008c86b82c925cb15cc0ef52e38aea16f2970c54b099116de03584050b6d4b7e2c585b8a5bb037c08052db8b1e16ea96cce3f02e23e1a96bc07d01394b560448154a5a70b840db81ee814b01dc052457188920402225c57108960dd2968c07f259f033c04e52cd842a077a897c039225d003689680570e1a1dfc085800d06f94b2e1d08523017e0ff2964c42109294b1e209840b15b54b1634384a50a0211ba817d02f204a14847c652c38d02107422e52c18dea200295fc29f0ffd4af605980b11ee54aee05f80b51bb94ae61d08cdc8edf1bbc2d6c76f0b594ade7bb8ffb9ff6148c7fc52b5a56626bc33a8b00a567199c3348980a56346ac35a52afa2f6125240fc3a7103d4a3e0db81c6a20b09540ee407980f2441429792af09e62d8c0d78afd170e23cc25385270f8a1e7c288928ea55f441429786daa55b0cb42fc86b6a55704e408252a980da06d20bdc09502f54a9e1558316a54b07d413b52a381960282950c12f022501e603c910516954a7e03e8154a53b070c83d529b8106055294cc0c3014144163679104a52f06446f152958e960aea92cc0f70575441628a925887e7127c1f99104a527198c35a528f96c62bf49168b2a8dfb19b437e5281893e149a93fc5f3244147461ef8496a3970ef41e85153a25a1ea4258513da2a6025a402c5f70d6d1fd6072811087e7149c3c887c083531a0432f4079a4fe4744402852f0d7e051c46488cd14de2d8c9408ab9170e06bc3dc913d0e321c8c4ad83f323964a3c5b9866511e61a8c3448331053e1fd40d4830b082e105403c528f91e60cc414f830506160c7411182871356076412e528b80d204028e5ca6f16c62ae44a5832123952016297880523b3429455c48058996146435387b30f7e1afc35e88f324b647645c388050c5e4a2c5b9925d13560bb4947528b8aba4a2c1198333050e439c1f08278900b23cc3d986a3100a2dcc2aa86650ff60a6c948d25d13554a3e34d91a50b364a365be91d78d26475a402c4cb0a32106446588f30f661a8c2ae928d0cbe1a4c5be928b100a07644d5829b0cd21a2a945cab9129617ec945528d8f7e0a6432882a313560bb4334869b0d16166c8eb8b7ca3b32d8c57e91d9170d4a2e265851908321ee438c87b50f0e2d8c4a58ab9077a051c0d791cb012a0c9c1e8817313560d7407882a308f21172944c3b90b794a1e0e286730ad54a1614d87faa507173c185528194de2d8c8318ab8a3a3132c8e8527f89961b3c92c527d8d0a1fea93dc22f04c149e61178278a4ef08bc2f25275829a0c22939c1c50571243e2fb890ea4e317c42fc893aa4db429455b5263828e491620684cea4430d8c2b6520b83b20b4a8e8d221171248848e888f324b22d245368331066e498a8e8d22124b22d245c483350da62e145b091d124162ca2910d25924424914936526fa1fe1792936ca4702ae0c940a28f34a4d71d0c3ab82f8a48b488492c910b16951ebe33f87aea44348845c386631572051c2fb83bd248949a6349865ea4cb19fc2bc52238b961332910d259244649949105263828e498a933c5f7154548860a3815724423cd2932d2592215488e92c88f30da64974933833724ca294c9118a6aa4cf49648fd526586620534931c1571e81498603d8028a4bf17e486f525d866648ea8d9c66f236541de15182330cfe076483b8310a4b71a245c352598a5e13e292bc109094211c292ac4a12255494e096810ea4a30a8c18b524f83b215ea487c5f9121d1a2e2ab868b0ff549361518312a4970cac4d55249866229ba923c23f0629491690890dea4870cc414f814d0616173c37552418cb641c291fc81b0dd241ca91ec14709a148ee11c90d4a4730cac33786b4a46f089c19185e68feb053414f87f4a46b05f40c08ee6a467045488480e7062548c637a8810a2670a7c89951a18d124682917d1bf08e148b6084868d220b102c882522b8cc646123fac7f5099e17348d652298bc60982913c1090d1a44aa912c1330225488e8e88a38a4430cac1928962a43f01ac03781b4935326a41958327129126a64d4832d11c944ee0a8814f061e44ea90ec06d06e5486e1e085b491e723cc3678a06a43319f490bc3a706e5485622d84590cfa0dca909c41908b5484686e84d0a3db) (ReplayFast.packedGroup 6 0x1b4a0a93c127ee181c32286c10bba15742b1940f284e049ca16826104ba43040ef82af2862058c6198c1d184a082c05e8031013a007403d81011772112401e942f185550c6093806d195e31e464f80bd00620274105839100e2007403d8101178a112401e8ca7285f44b434b875905f150b69e0940f00e201b4a0a93f70c0e1914360865b285630840b08b9f04aa0b349e7542ba84e503c32d855d0ac219140b78163172630cc12a9409059a306461293a30562159c61586971339509e6468163183d4ffe9ff820718f2058c60e541b9942058c61353ff824e506c0b18c7927fe327aa0dc127183a30949ffc03127a14f069fb86070c8a4f04360854127fe177432d942728520b3c9668263019a0d2ca0d52cd8aba158c96653ff8aba181c32286c127821504a1394290cb64fdc16785dd0ac6098412e81df00d601bc96b81b527fd50a609c84490991509e2ae86070c8a1b049e093f70bba196c2b1806d00e201cca13826104ba02740ef801d0ae20b3aa13c07300e201b42ae8563069630f4a0d910528162e54224810101be50960b48c16a83730f42ee865b0c8a098c16692d727464ff69fe8c16a7cb03040598bcaa78315842ae86070c8a1b049e0837300e64fdc860855f0ac607d49f2834b18754f9630386450d824fdc9e090c10bba196c2ae856327ca098ca0d8215283f0b3c0ef541b8aba1584228942306ea0ecc36a834b283e311c34b8c50a7cb196c30386450d824fdc9e090c10aba158412a9409059a507436a834b27ca311a860c5dd0cb615742b185610c8a0974a0490c1059e01cc0ef53c18dae4f041a583430cb61774303825d0aba4fdc322941b059e0b54a10c5dd04e9506e30385dd04c24fa606593e1826a06d29e0c55f0aba1b542d993f70ac630ec6238c4118a21a5c9f0942127d24f045ed941b284607d4a0f5423825a03740805421a7ee157c2ae86070c8a1b542d98c51188230ec623869727c200dc105839d006204ac32c845d284650841438c38a843177413f8261280a5082a11c55d27260b54a0f5421855e03ec17c90ef0eb201ec5dd803d016644b2a0fcc370abe15742d98c5118762fe417089f913fe167450153e58abe15742d98c3b18a24f8e2ae855f0d2e4f924d1d3e3134525561708954a83b50745f282b117b9507615982b518b14f8661e8c3b0cb615743228c35059a0ac49f0541b80de075408254198a8a4eaaa0bcca30a46329aa0ac55f0aba504e36a85b298a708140ff8c52a8230e8c1cf8cc0a81f503c0b6816317b1503e5f2815f1841503605b80bf174d502e61e8b9502e22f6aa04c45106ed2b1e5638acaa80f4fec5cf816b17c94fee0b693faa80b006402c809ca807176c1f242c385863342a00ccdd0a46339a9ffcc17187a4ff60b38bdaa7ef181c2ee855f0ac64fdc85fd0bf03e94fde1a393f6a7f705bc5c74c6998d2322c0fd8c7498d308240ff8c68a7f305b465753b987564ee29fbc5dd067e09d29fad3f5188e313c28e8c44a7eb4fd466b851f19b54fd6291852119c94fce5f6852317d54fc609f83ab09914fbe622815f18512f5e5f4846b17ad4fb609a8104a7d71c5c3b253e98aba157c57d8af795de167457b4a7d950629fc2cf8a7ca7cf037c08153e5934626749f1c59d134d4f862b3899ca72704b49c94cd18aba158c66853df992e1a5c67053dd96aa2d4c2d28b5a96ab167c2d18b54a7b7426c3a353d9803a02729ebc56718814f563b8870ca7a7010c01f8c06a7a302f484353cf813a007407f4ac78aba157c563859f15894f363268659092e0f6424a409980ea026487753cb8abe158c0fa53c9989633642918ce0a78f173c26953c58aba158c9e1c21903bd46262f9836323114f066208431188d4efe0a593bd8a02104c26753bb8aba15842228374a773157c2b0847b071d4ede1d78372a76b0b845fc53a7806a4e9a9d9c13702094ec61d793aaa75f42d422d53ad975e05ac5f853ab819e101a8cdd19b05014ea616a827499a3085c0ef4c1399a233942358c12a74f037c9d2c07d21dd4e8e22492aaa74319dc360524f8cfe493a894c3ad22511bce37984aea39f473c1fc50b98dde1d6c85c539f8bb209e29cec39706a210c41c084b127371de43d45399837e0ab29cbc2d503724e563028578a727037407f53918e0a03e2894c21322514e3e1a98374a71b0f041f4538b842207d29c4c0dd025a04420dcc1b903b54b1620992c4a70f0aa411e8310a70b15fc10c85789e273c4c6ac81651c99491e0a89246a70704e47b253398cca4ce27e8cd811fa2091c7f851258bc608f489284e4a1eb197487a53818bc608f411f87f2a6ff157c34981a8a6fb129c23041a9883206a2008c76900214dee0ce8de0a6f304bc088505d8cba135c270905d0631437686e84d2a197432c1f253778d0e12949bad0df26e746ac34c53718a261b229aad3550c294dbe0848eb4a6db0dec1f783e4a6d71a3c88053698262044a9b3c79b10214d9640c87d30c2943d627683c721e94d8e2108490a6c30e343498490a6bf1384830535d8b4a1a629adc07d06294d662799064a6af4cdc34c47498e92200a9aac7bf0fe14d4e3c487d6a6a30d741e5534f8f6e206c35b534d844e0c0a9a5c1d926930974131829301394d1e32882cca68b17ac35b53438a1612429a0c2a326811c8639081a6a683423416681370201))) (q (q (ReplayFast.packedGroup 6 0x52bc7f0820b1fe6080c7da81fd1fae07dc0ef92e50aea11740fa9459295e3f841018fb504163fcc2ba8fe70aca006c00a8023003a107421581fd1fae015463c8c7b0b02163c2c68fe90cbe0d4407583691e2e1db43af838102be118c9808f6ea5df0ecc0128c7b027e512422594ad25de0b4c9bf85750b7152ce0c48f6ea96316340fa54a388d6014c98d87030ebe528aa57c0e91d8a0d247b78187067e3f92a56c13f05fd52962c781f4a92b52941f19494a9570f8c6f954a989b613daa53c16b28f235a2a52c1891fe1528e02a94a186a20df2a4fc3b306e951fe1d6838ea89304fc1dc857327235164263530b83b64e540ef513d82ca1dc46b44573827e0ee426240e983ee15cc7f0813101d11fb600d8015075e45423b8c0cb013915ce06e8e5701ca3c5c2b9812f217515ce1058ff303ee008c0fe8fd703ea163c7f4802504063ed463c8c7b0b1a4c94a24868125da3f9c1a882af0b02037472b805500a603642b98fed086203e4381875f0702118c0894573804a080c7da820b1fe631e463d81f7004607f47eb81f50b1a4c94a24868125da3f9c2b982e901ba039c3f682411cae039478b83b90ee242ee0af8f6e81d303a417f47718036005403a85bd28ae0314069860d1ad237cc89e8fea81d304c43b880e918f231ec85d8fd703f23ed415e8693022542ee0728f1721763dbca498181225f51fc6f950bb83ee04c406e930b1fe61dc42c78fe90b020abc72b805500a6036400d80152152527c062912f022642ec7f384631fda0e0c21893910eed527e0728f17032e37caa4ec0cb01354c2e0728f1701d231e463d820504163ed47f0930b05791dc60fb80230ee23fcc0ff94968ee30abc06e8e5700aa014c0fb80d9003a31e463d949d264a19fc3b885b8a93b03740728f1701ce1904167930ba61651f61a48f6ea61704c40c1947d091e3fc23b8c06d075a0edc1dc83b31fd23fac7f68fe7086203e438487712616526e1e49499813a35a2a4bc1f51fad52566f99493830a05fc76280e51e2d5246215843106e23f9aa47c353074e0dc2a46c6972911522e34885170d9152261a48fe0a90f0e541be5485883613aaa41c3c91fde11147f354819fd60f6c6f9547f84e63f92a3ec17d02263b12a2cd45928f714d47f85479830a51de9918df2a8b3153c7b784b728b151d610c90aea8b3060c0c48ec528b23c5aa39c41b09cd51c606f8570a5fb010c97e546f802a006c03a546d837a0ab2a35c013003201d2a34d0d702010af616282bd0cbd519e1aa8372a35f010c1a891aea1630edc2a290b0a8cb0af40ef5463843e16e2a30c47f28b1517e1da813308fe1302a2ec57506e54bb61d992ec837308340dc545b86a2160c1bf407780ee0f2404b545982661fd2a2bc033019601d289ec39b016a0f2403b913d07f54bc61da92f0a8ab0e4c1a8837d06ca1cc43bb54538a2e44021abc35706ed514613385e4a89f01b404e544d848e025a96dc06f00e24b6a971c3b325c5512e29881b4a89315cc16a5447826611fc08854458082510e377875b05e907be39981eea883122407481108ae304e42b8543f83f206dc0e5543d843e085c2bd40038ef244b4001837ca14703548514d03858e114c9d947d58faa340c0b18d0aa87719ec33b81dea86350c40b78163172550e62ee855d0ac6430404e806b019a077c12e4c1588d63052a1bd3ff02c6505aa1acce70a3e33b2a08c08321dd4ffe615852318514fde657816318654e96a0293a4a183177486053c1a83a315c64682b717c545660588bcaa183098c9668260994f184c6224aeb8892508a559c5a315d5266e2ce8ab2933315742af8999133a168c4cd4c5398a645646334625856e4a3a12ac6250b6502669fb93c1282a4304653943504aa181c2ee825d0ac2157432286c106e60904a079427286e075404c94232872058c6578c9f180650441cf803f283218349ff5439986630945fb8c1d073e00fc9ff860d0c2650646145411995e31e46018ca32822184c01f93fe8133181c2ee93fb01fa03eca028098a86f15742b181df285701ac03793ce84ab50d432d8ca70c0e1914360941527824fdc12a82cd281e50ac9c98c2102fa300aa1acca7282a4f049fb86070c8a1b042ee8261285650c66108161173d329e2ee8607194e50c4131821504c150c6653806b25ad1e3e378878e994f4fdc653805925ae016c00d80190c0e191436085dd0cb615742b1826304c2077c167810109e6483c0ad4ca78ac2157430386450d8243041b9941527824fdc2ee93fb0cb6158ca0f943500d2031c066826303be0abc16780df02021124a198127285a32bc65383a5286150d630390c10bba4fec03a92d7022e181c9fb85610aba19148608373282a4f042ee93fb0cb6158c13181df055e0b3c06f812d027243bc0419433285a2f140c28c02a85b05bc5d98ba317562e341d2820b285950ce646816f17394fee01b803304c54306a0a93c127ee181c32286c100be019c036807100e60e4486093fb195e323496b9431824e082c2ee855d0ac6098ca038b9f03be037c01580b7055e040487784490106329c5e28697007a436a9fdc5dd0aba158c0b792d704c64fec5d98b9d03be037c1058127055e040487784510892020c5d18bab171a50b60188697007a02c486d541f8bba196c2ae85630c8a098412e93a7283d43061c8807300e2) (ReplayFast.packedGroup 6 0x3dbc259813b0d2e3f823bcc3d907c63fac05a8df28a6f05ac9678d68857b0624a4992f31fe103a60748f6f057a395c00e816b29310af60368e57057a431476242bd81d23dbca538e5681d3006c00a813d0ef23b140748ff10a6e0af403a80c51be606741a18fe4857b04f495440e992da3fa43bc8ec5007e003c7f982bd1fd60e8c09e84811cae00b4029846d01d20ec47f3835106fa1d7c897c6e32626432605a82c481d3006c00a8075018a03a24b6c7791d8a04f400d8015075601d40628df312da067c7f8496d875604f423d8537098d1de672b80e51e2e1de40b28d688ef304f40658fef098b150c0da42bd876a0af2240ce5702463f84090947c85e704bc09d917883e30ecc1b841c7a7221312074c19f1be5003e72b800f0856071c8978d6902ca3c5c7f780e51d8a03a40f88fed04cb150c09e84c883e303a40129490838f3dbc0af816b1e2e35a407294791d89003e72b8779218a3b1400791ec812302b496b400f9cae1de48628ec5023207c47da802d00a631e463d90c91e2e03b4075912f1ad23fbc007946f015a034c7f580911fda150c26484c7088e520c222865f1fce12041cd91af1fd102460698feb015a046401f802d00a603641d0912d0e1203e415a9488801f395c0f88779218a3b148978d691fde046401f8fb5005a014c06c8023027a04ec7f68fe105960ad407c87090e5602440e3928f001e3f5c13294a51fd109961cb82f28123014c0488095225a0e847f5854712da12b44b8425b84b61764132512f803a1dc2864c01d2279431600d80e51e2e057c0b28f6f1ad204bca2b477980da03a437b8ec481d30ee47f683b31fce0eb47f48351076e3fac1c8846b01d21d7ca4346f7803a039478b8165293107c672b801d03e23b140728f170dee44f47b746f783e23b140728f1702be395a162d4771ad107c663c8c7b058a3fa43bc8fe703e20e747f6839b1fd60f647f883ad29660af609e80d328dd07c663d8c79058a3fa43bc8fe7075a395c08c803f005a014c00d8023004a07c498886f700d202b437886fb057a52547b7945701a603146b48feb1be601dc12081db03ba0a9c86442bd803a006c00a802318f231eca24917b057a0bfa37bc015215e04f4a4a8f6e83e331ec63c82c51fd21de47f383ad1cae3fb40f885650dee15942188119007e00b4029801d218a0dac39886ed013a35a405d80af2901431600e809d1ad20f247f790b11fd51bde2188119007e00b4029801b015a015c3b4836b0dee47b2381c06905fd1bde034945701a635a41e48fea83e331ec63c82c51fd21de47f383ad1cae046401f8107005a014c01181df055e0a9c98d87030e121bdc896912f218a16042c78fd722f207c2961d4ab1fe144be00a80ad215e04ec7b780bf01625202403c01d0036005401192c28ef30eb400e801b002a008c01292ed0aea10740ef82a70d024b7c32f42c59cae00943bc82c51fda0dfc7f383b328b90dfe235811900460d4421882f326360abc0ef856506d20bac3b642f388d61c0c175c75f06f90b163bc82eb1cae046401f802d00a6008c63c8c7b07720bcc7f38351225e1b8c1bf875f03be201c15382c5218a16041c0846328b144be083801b002a02b403a813f027a3f848bc8f6f05be02c4897437f8aca0d441dc8119007e00b402980230dc6015c3af876906d210ac1bf946f099206cc8f6d4a71edd0dfe083813f22f207d42c0837e8ef30e5c1c98fed05e63f9a175ce57023200fc016805305d63fb41dc82f31fce0d44977877908da3fc498680570ed247b42b2836908563fbc296841ea3db008c8f681dea61b006c00a80ad00ea04f47b780bf01623fac979c3dd1be51de61a880d90ef14bbe1a880d908c61de6085870d0ef20df28f6c2a71cae0bac7f682f31fce0d441dc811901b231e463d8807058a43142c0857308c611b4a3d841e8ae7042c9868380858b0a9c1dc801d003600540118573058a16e48bd9268900f0a9c1dc8c7b0d020b3ca24937f0b710bce1dc8023004a4bb42ba81df054e4bbc40342eb82320364011802525e61c2c38282eb1fce4bb42ba842b03be0abc07c42eba5e61c2c382811905e64c6c2b282af03bd03a608c803f00a600741db8feb26260156a278d6880a7008c0fb805501d23b14a578fe10406082c7da8ff300a60eb41dc83b31fd23fb47f391ed1cae528c15782eb03be159417951eda95e3f841058ff304063ed40fe8fd703ee008c63c8c7b23d9014ea578fe104163fcc1018fb503fa3f5c0fb802318f231ec02991eda9620b22029d4af1fc207f47eb81f70046014c0fa42f388620d4497993d506d1014e01294af1fc2080c7da820b1fe647b49768fe71cae07f47eb80e91d8a014c2c0858f1fd252b47f694a308d60bcc9ce54ada95e3f841018fb504163fcc8f681fd1fae008c0fb94ad0b1a4b940748ec518f231eca5b84c5027a3dbca5d865f01da52e2a5dc0e91d8a03aca5cc17d1e2d52dea578fe104163fcc1018fb5004607dc0ef856f25ca076c0748ec5003a006c00a8c7918f645ec117865f04c203ac78b817d1ede52d609e9456a95b0094a578fe104063ed41058ff323da4bb47f38e5703fa3f5c0748ec5055e0a9c16790c50c82191c33d858f01de3fa4a518fed28b2126c7f785412951516620f85411fdd47b6a579459054e47b2a2cc01b002a008c00e841d1cae)) (q (ReplayFast.packedGroup 6 0x1ff62e987fc896b0e9425a46ff808e1bfa971c0b928994b7e1cf945a80ef02d403b4253878a094a312c1f90c494b0e01993a483db07fc0f652bd84064c9a03cc4ff00f1469634291a4a5770864972480781f6201a957c21728c914ce299945ea5530864971528f84265292938c69128a549962f49338a183174c860521987724c42052c0af0149441610a9104a3ff02d495e51ef81824aea487c5eb121d47b62f592708fb700d43ed51b9826a4b728d7c3a7271d45e61d893baa2a31a3c364513d8cfe47fa863c037218d37fe0c281891bfd1c2e153870aa25f05ac72e50c9851249ea862d48f0b2542ee1178274a147428c57385f714f542a63688ae8a1471b5457185ed14f53fce1dc84c882b3086c0ac4feb842a076a7f4c21d0b790b1e09b8105058e51a27f3c3a101821b8a386c0cf0141115633e857c8887110c22a865e801b119c28e800d273612ba006c46706f90006021846b001a000c000870d02153f5e0ed926503b907260ff8567036e07222c6c2130b1a16e2762c62b1be7175c1f44c7b8c0218aa25ac12b0d2e12d25aac0cd00a525b60c68db68fdb033c96b47e7a37216ca3d3c21d21451de604580890bc91cae06984068e1f43ec0fa470b854a00a2384c92108b6116490c84968e0b1fcc0a78028879717dc1de83ca8dff04bc8a846f78d5a47ba376c2a5054e43fa2d6d1b3053648c22c0c06d260515b62ab860b0fcd14de30193a08897435433d85d90d810e0e1178287273e09821bfc33704720d2c13c437586861b221b5c819229215b2179c5610aba0dd2175c28f04f10b163208651059d0af609a810125ba038c275425380420094213815309d5071e065805380fa026a00bc697056a2612007c0171d8a037472b800f00d61bda00bc017001e01cc231806f00a6071c7f641cb81da4baa029c01708d611a47f48ff107c637cc007806f00d6524c1b58f6e802f005c15e8f6f0aa2487c0074017857a3dbc7f580170232047472b8fe101be3c5c0c990a8802f0bcc01280171cae0384071844b00a503a612985e480a7037c78b82bd1ede00fc083805301b2064417581931be63fa47f2800304e61c34074810a81230d44a434017805a00fc007805301b20094162872b05e6005c048912d0e163f9c1d187051fe6084c10c821f1fae3ed47f081b7056a072c07c85650856527a162c70d05e6005e06c810b005a005c78b80ed01d60dfa00bc03f001e014c0c882eb1be63fa41ca82c5002d0dfe06c810b005a0af47b7803f001e01bc0358053004a112c371875f070637cc0cf837e87070af47b78107001e005c7f483e31fe206847f2827301d342a48bc4017820e0e0c2c080171fae45e42c1821f1fe5005e037806b00e6005c13980e8857b00fc083800f00a60364012811b02fa3c5c07680eb01be395c01682bd1fd602fc225912d0dc61c343af810b0312061ca498ff11fca37cc13983e31fae45e47f4821f0706160c7f9409180620e6c896400f801e037c06e8f171d8a02440be8f6e89630eac03a444b87220e8c1ca8ff31fd231e463d839b07423f9c2258fec8123003c09a8091096251ba225c44b2622197a258c0df1e2e037476280c5032237ca240cb5516f902460488fed00da003c09a854f0369024600780dd1d8a037c78b809105d63fa21bfcff106d706d42988fee85d706540c892c28123003c06e8ec507220dac7f5802308d60bac7f383b31fe60dfc3af809107050dfe06e8ec5023e0e44036803f00a60074989949885d70374762846b07220d44175803101ba3b1408f803f00a644ba1b5c00f026a034c7f7854703690bde062946e80ab3c5c85d8e56801f003c72b90c5001e039478b8e57003a059402a42c58efe015a074cfe505be3f82048c5810b06525a007cec5007e003c7f980e91fda120472b802d00a60b147f4846b01223dbc1b58fe705ee02b406580c525fa35a46f986ff01490dae0748fed08d6003c7f983a50902395c218835106fe3ed42b383690e621e9ca4684b085ef003c7f980e91fda0e942408e5700a6009417b8feb0fda0ebc09d8fe10d2e3fbc2a39491080e0dcc258860d0aca16b43d542f7801e3fcc0748fed0902395c00e82f72932003c7f980e91fda04ec7f0869700e200fc1d284811cae00b40298025017644b43d4949109610bde01f83a5005a014c00e809d1ad202ec89687a9036a146ca4684b281233fcc7f683a5003a05ac02a8090858b3b1400e82c500da0ea41d38feb1fce526c17980e91fda395c218803f001e3fcc1d28481005a014c011912d0dda1c24398931b06d60abc2b2856703be3ed2179c0bb21910b16762803f001e3fcc0748fed074a120472b802d00a6007400d801500461de423180911ede0b147f892af0d2607d44b6870f0e1a1c443ad912d0f5a02b403a813b05e63f8417b869701ee12c2048c02d00a60074012815f02d614dc78b8d691fd60244a4885230de50b167628e571fde44f478b816503220b1289ec0eb20ea45fa3bccec50ef225b47f883e31be6524c0c8819d1ede3c5c7f28fef0a62136c8bf83350a3125b60748fed0902036400d801508d206240cf81a102163dbc6f98fe5018a09cc17980748ef300fc0078ff301d23fb41d284811cae00b4029801d003600543868711225a1eb405680750ef23fc4234896d1fd60f6c6f980af293125b61d280bf0a3a) (q (ReplayFast.packedGroup 6 0x1a62a8ec6f50f262004a8e55678ef2054a8a6c6670816128437a914c8ef71b3c5b143f98ef60fe2ab2c5e304f1558e1849561a1361f3aaafc18d1c05556e07b955aaabb17f42bc555b902e1e5421a539da7364e742725559a1be1ad42fc832b11c5555e3008260aa0f0c94a83553b89fe11ba9f8c49527e2126a5a9c5a516a542e610390b896b7437c8e485eb14a52cd640b8811222e2cd48a884ff08de2c14a9d9244966b205c3cf88190d9a2cd45ad84ff0d91472619286b488df1a1c250840b0f3e1efc23791c91029555612d860503bd12fe2d194f9097e185a37ec3230df954ee0a68a32a4ab199ca3e94f916252d6e5ad85872a762c4a5adcb5b162a1a1492a545383b65134a2951eda3da437aaa9c6450aba431c1664b35966e161c59a5491813a096a1abd49106ae13b239fc7990e7d554604f93d5010213aaaa7c6910cbd5536113939083a707c40e9554b8842144c27655498856107c5538b1b012a12846be46e7954e2d643738996aa8f13f4842554582be39c2aa1d423092d550628a86c8a6e31a449b8553f82864202910c2e906c6199c3b98795244241ac0e18697059603c421c553989ea14da862d0c50af1541e35a9507102152961b194a4a8df08bc300828928dd53be89a953909d553b624a84930caa19642128423009653ba9edc77929d94c369ed930caa7b16bc315553b89421a1c8955539884e10a4a77d4ef0bc954de7068ee9030a3e72a9ad0df23d617dc54f553382e234aa36fc5030dbd54c619c9070aa5f1a1ca96d2c1102949de303809924ed0de61d88378aa5713fc8a855298c0615faa93c4a70cce53942d29187229218d4404869883e300e401b857e83a7074c0f855258d2212428c3c66706c6461ca725523a5e20ed44ac53518b364d428a7c6670f2a1efc34f869d0b3618d48a78578a9a3102ca6855219a923e2c1e48f88a4fb155c93e551f8942547640a951baa1a10caa69d0d3013d52964089117294a103440b879510321e1ca6991caaa3343e4a8bc5db0cbd1ffe14f866d0ffd1f963f28308a1f30a9487c5515878213a23ffc40b0ffd544ea89852f0a7a3e3aa89cf910a9240c21b3c56706cd54460b28d52aa1f03dc419550d8b360d742bc550b8322384a3ffc68d0ffd542634c842d24c9541e84d9117081a052c183550582be10d2a81c421210a15049b045998092012c2cc50f58c1643d2a80c5a310294afe34492bea9ff0ef41e745878c16168c3428586a6c71a449b154fd8b8e0f3aa7dc02d006210daa7cc5a30d0a1a6aa7bc67f0af953d603493d8a9e7435c08154f18782143427454ef847608dc01454ed8396054a1e3c3c7078a1c2c01481cf059953ae04a8d7e8c7f10cc3cc863ea9d3108432f54e7897a050240ac66710290c1e26985cf060d51f6333947ca9cb0d8c93254e380fa056aa70c01d020120563438814a9bf01c403785bc8c6f17bc0e285a5267615ac31b874ca67b4cf430a424d849a53760bb87170e7d536e88b84d2a9b31d8426985cb0ff5535e0ec94c900424d22a6ac22f28dd534e0b28436a9a3128421a54cf8d4a1ecc3dc87fb12b6173418554cd9f6237bc0cf8eb6a61f00dc019825a83e34c3c0f8857aa99700840128152a99344f40f8924e82bb00940ae520b8cfe482a3f2c63b0fc94a163449284a98f02542fd824ca98b0b2c16782150cfe0772a61ce731afe05ac7c754c189422cc2a5fceb1033e37a2a5ecde11d4e067c7c854bb82e23e3aa5ccdeb1d66067c7d654b79da625b476f4ed3831206147034dff9bfe3e0c752819f1bbd37fe6ff8ed3031a36d2a59d4af02e252c670b8e47033e367aa57cd5519ea067c68e54ad826e4b72a55c1671e014e060c68db2a1eb168c30b4b7ba70243d418b4b71970a2dc42cf8b7a96ff16945bf54a786720c4aa52c40d293d4cee2f4933aa94705b40b78d18a93f0ef4269549ba1a60272a4cc16d02de3422a4bd34900fa098aa4ac6f50f9d0d561aa85e4a9270334050549186aa0ddaa46ce051f1e061476e41d383a600a2a40d4811edd4d469a88578a913507ca268370a1e7008487954839dfe05a46a254819ad2058478b547d8d0e128434e438b80960e2c014547b819e014aa3cc5a316dd51de20684d2a8df09849919278a8cb523c2bc9385875a4e12a2fc4a1130d51762ae9126a8b74344a2cd0e30935514e2dd857aa89f0dc49c2d3850b7615e2a26d41f00e60ecc0ed857aa1f743eca24c57b20f215faa1cd38121ea0c62a0fc57f270a076a2e8c3bd0ba21f944ad87b50fed4f5603e809ea68f19049a351dd846247729ddc2e90d354e969b48113025a0b3a48cca83012a24629d0c5f10cd615aa87cc65d054e43e4276539d878e00a29cdc427078a1392908c3bd242247aa9c8c6b32206179a9c7c6010466097298cd32726314d7e11782890c0209d416a825ca6b708bc30085e4a69b19cc2d29302a67318041e090bca64f007c0118154a637007c1189348a62702541938d58a623027c03f935aa61b0a7418e89c0a6130a7418d934c95671694559530385da1a2434d52fd8abe49ba89dc6ad227500061cb80008e1310643845125847e4492979c5d3283d000e02180028e6b0e6439a52cb82524b2a92bc68d24ad45f6025917ca5df01a496e51f58cda47d2976c5d328710436031810ca4a7037492952eb87724c22972c4d726bd) (ReplayFast.packedGroup 6 0x1b448a8948b13da27aca8089d4913f21ec14c898912ae227c91c4989853221ec0f3866723c623bc92f889fa6e2275434391750da227b243dc29913e51b9e33394d08533079c37386cf0d1210ac43d91f123c60a649b9889f16762654351957109ee03dc5f7914d29162c6244fc6e703ce21ec8f886510d9213fc9b981e710f647c4155909102aa022c9b981e70dce21ec36890910286478c87386672a6a205c40887bf222e49144c4487b83ce1b9c367866708564afcab8937309ee52443509559271e2cd440b87bf0f3e1b9c34481e70cce54c4885829909fe1fec44f8cb510f62c12a48c935132a51de07b83271ce551763289540a77714548a8538fa9161b9a9b9c1e70dce2cce28a910a9313262459b934d1665488e17d81dc8dcf488c5ae92bf03ce488c21593730dcd4d0615182d301be4d029b9c6030a6e1ab411c945d09e94d7e1a394c4a463155491891eaa4b30bb414d832b24b1488e91181e704721b6c14782790996079c890907501060aac0aa5295870e0d6a934c13b0369488e0f38667244649a459d925d252a262273dcd8702e239ea95fd25d03cd49a636d926903cd4a56176829b247203dc1959295102d49a62fe855d24ab1ab411c9126a4471b6c0f3925d26be1b9a451c6ad20ea196c88f42f1852a4e3a0f3c1e705e21dee36789f287771284333951c86070a1ca8342f183ce1b3c18181e707760bc45b1860311460a7c5ad8b1b094210ac20f86a5126e0c84aa48ca529261c34a978fed0c264092181c1e707760bc45b186031146199c3bd8b5f16b6168c1818aa68ef7079c45183bb0c0619dc333842b0d2643142cd8aa716b60c0e49b822706420254198829f0d120c0c6bc876129264a8c1a687bf27750eee0f392230ef61034451829f0d121a940f386670aaa1fec3b087b30d9e1034353814b09a6173c1dd87d124ee0c8449b52238d9e2d623bdd2230ef6228c14f86890d4a079c33386cf16b22c6c2aa85a5081654b2911c1e724461b3c59e52238ef6228c14f81e70d9e2d6455394e50f9e426c5ae8937044e0c84a9f8308a38f089c553832129ca5584181477b85e21dec0f350d9a92a539283cc42124d132ce1f783d2990744f4a64924f03b241e4010806b043a52425aec60716b70a1ca6a46e78dce24da59ac40d08162c12589c02302a51d1e07b86f50e8d228e0f386cf14b113360998ff285e31b540f342d788421444ab7908083cf199c0f382d705e2133445189f113c21b444f685eb21be205c40887bf222e55cc4f585a3102a293ea4589d49147079c19882d6913f205c40887fb222e488a43dc689094251f416f8470899b27cc17886670d122da459e91c9081a0a7c352881710221fec88b85cb029651da178c667099a0bc419889f113aa1a1c36889ed22ea4722178c9f30856133420f8b6916361b6c147866723921834250840b1146227c14f86890d4a199c40c88170e7a1e7c3df87fb28fa20542aa85cd0b7e320c16f82f105de0bb42cd8b5908e6265c92785fd073219fc49b91950af60c8c05c88798386093a266d371066227ca16bca590da2079c52b8a5905ae29044da86890d422cd426642d78d5226d434486a10cce10ac9b8841f1466102c25086d114a6471c2af91510d1e13fc08492570f3a1e44400947d102a0bb416b85a512c21fe45278c0b0cfe1ffe99281148dfb13f486c41e9828a3cf20f3d57b16b6199c37e952b0da24dc465981e713e227544f689eb2392128434385a326e5079e352829f03ce2d8458c958316b9079e14f86890cce0c948e487ff257e206440b881110f621e458a8b130822103c36687d30f7e426c2f585a30c16161c30b861524aa1a6418281e703d20bc40a486dd1fcd560e2d1952eaa5727ccabc958316d14d8e3ba825c8dfb1a9421586fd0da2454427f8513083e4d8c4f891bf16314d8e8a8851309fe199ca9593632b0f205c8e4552b8cce0a7ca9585eb064a56160a291c08dfb2da436d86fd13e5560e58d9581864a1ffa37ec29f0dfa157c3559577126d55fe14f957d864a4724408909b138155ee215957b083e28cc25084fd207555ee5ad95798856551a8e3c5eb1466199c52885a3102a471c401557787824d6aabac77504e954ae215841f0d4a46fc58a5507845e4cfa8bac819102e1b343df917513d64d8e8a8868f0a2654ec4ea51758cce168c30588150b0a1a644ea837b093a144c9b14cb38856107c2ab8cb309422c4a5add1750cce10ac27b8cb52a5655d420695070d121fec3b087b3102e55dc52b8b5b0da22962abbc14b278f4f1c1855575885613dc59d8a41064a4052a95c6672a56541c14f8a590da22cd2a83c9f12a0e26d2a95ca41053e2782266c40d0cce295c52985eb21be205c40887fb24fa445c2e58a512a561332a84c6670b4a542237ec22706461bf48818302a6af16949ab9264966b199c14f8a5714a617ac86f88170f7e2cd4a3e948b14652cd6333829f14a617ac86f88190d9a0b6416d858714a21a3ca458b34aae710348a884ff029a133aab8d3e702060aac18947478e8e0aea8cec1090a0e051c895919d099d464e3339192aadf1a4c1c6936125fe126a8dfc29f0942102c34486670662495c65991beaadb0cc414f814d299d55ae2d185848fcb0c8411385ef0fc954be333840b2a5d547e205951eaad301f43b8550d8f7e1e5433384392a1a))))) (q (q (q (ReplayFast.packedGroup 6 0x1e143e28a950bda2c142e594d519492c1625386670ff255823b1c40f0cce1d8c20586d72b1a2cc23b1c6670ec655b4408909b10f30c94ac547638ec6103c2158b05094221e45d684f1157e15142a0852f19aa0f049c683e52646523c5d483c919852eb62aa876308560c041298cdf0dae14d42a58abf16f21d244d894c9271a254494c8bac90f31a9414f8689081e2c1425086670ff61fe437a952f0e76200c3c9859b2ab251f421982ed06ba1b5c2becb89157e2de44d885ed2b2a19fc4a8857d044e02541908878960b1b5c5984473808600fc23949e186620c2a3b1c40f0cce10ac344829f0d4a1d8c4f086af2ada13ec40b88110f2a1fec84d85cd2b122c3c250832519be0c242a79505189127b63ca87bf1675278620787630cce1a2436b89ed16a11d8e206840b161d104620891ea881f103cac1875d8a2647ea0f8c60303e110be36981e6881f103c36c842f2af2560a373c1452b164fac82f463f8b3e464c99b90a6885f1b5420744118b3e55ea207d58305ae103c86591750bda560c3b1866708561a2431f953f0dce10445c1958b0b461d72208c42b0c7e17b433386e7085e0cc458284108dcf199c14f8331238110be5c18951053e1a94113809506121d843b2868b0e2e10bc0bc463f86420c7419289510823320c4d8440fa19645d42f687630cce1a24208877b0956103a208c29f16f20c941989584881f17b43338689053e1a9437385a529ca278446e88d90f9e1dcc8a48411081e0cc40a2909b0fe22024185869b0b9208b411582ef0dba18fa8bac7630cce563455f50cb8ec6199cac68b888ec71d8cac1842b0d121b5c2f384a70e92432c2f683f126aa488495f83f122e925660368958a2eb420416b8c83128a4f54190809522e9488634483f10bda4d54253877b24be560a865d5830ec61b5c2f384a70e9210ac4ba81af0cf6432c55786030602420416b94cb19062ad4a2789110b4601c488783211f1a3fcc7c950cb8662129cac18689053e17a42d2935d10121efc1e0851105ae1b34ab98ab507de182c86551759af6548c6be4763ab061b5c2f384a70e9226ac33d868922ea2dcc30187632b160c84181894aa2eb129c3a489ab15721aac33386890be648843b0958b064245d44a5476395721d8c3b0873d229e5434aca82e901e2252c165822706424a72acac6052b2710aca6b5591864a47029aac60b0b464d52ac1d583261b0cdca454b05a61a2c12ac4c6670d1227b2ac1d5830cce562436a8b512b1b0c94ac65589ab0656245a8958f864a199cac6d1c91022426cac5c29f06622702ac4d583169610ac34486d70bce129c27a8a9d0a6e1dec5a047498cce1a241768b050e921a72ac1c6890cce55fe20689ecaaf746ac85355738fe21f143b085250c2a14ac2e481830615546e3018677094e199c3ca87bf2a3555c61ae859b23214d569aa90a6a5631a24176831f25621a72ab7c69d05da26c24f6c33113d955b686f91850bd62ae2ab0c6f510061e4ca8dd51b214d556633385a50ab62ae2aa4c94b1282278448852c18aaa4b049ae53c78d264f1aa9ac5b52a5b175c83254d7845e535aa95cad1094a2b02a8fc35306e5135683e87b109a954763559126a4431efc9105509827e0d32941c16d1c41135694184d4a87b50f417f55078782143427653098cca0a7c17681c526120c6c14c8760a443129c910869ca6a30fc49a88614a60719a49815503839e4c6a3f5c2270fd54cd60ec9335227944c60d79130aa0349949ae835d093a115aa6ccf9d02de361a9aec66526b953561f8852b02de0f3a862c59b059e194486252778d4e49daa68c3b108bd248e0848922a99f0d7422f54c58cca17cc2b548e586420c74472549f845e0972a4ac4a50a4952460a5949ea78f0e3424d4bad812a2eb2582c667053e2c129c7cd751efa05847915373845e09da8edd1db0ec93f9e99182768e0701ac381463f8c2e18547f386988ab715541b1863e8543156c15086f4a6af49744d852bf85ae269292fc2d716dd45c63a58cb4a1b3194483a50798a16540a5b4c60516b512fe30584be9677199ca8f49f1864a47240a2917083cf079c19b85e713e52786333855521b1074e33f81d290f71efc333855520f1179e0f383330cce079c19786890bce21ec52c8b3d0d4a0a7c206814b299e27822f3c1e706662da436789f103ce0cfc1a08aa714b20a7c0f3832f0cce2cec0a29507126e0c8411380950bce1d8c3b2873d0e2e41ec0bc81c324b303c41654b6983ce0ccc0f3833716d132d6333925896d3079c197866714b255fc5b449f1996a27c28e3c6d516c527c64f881e7066e29645ac829f238d2cee59d8996a38f079c19b86ab065e1b545b191c7126e45d61e0927693e3079c19981e7066e27c283cd5090ff532d619981e693e3079c197866714b22d644f88b6897df157c83c4b3b85da0c7407b930d05752cd619094c696331b948f54b0585da03dc18e82ba93e30a7c4f84a4f853e0c2a4f8c325028a17c48e049ed853e1a8c0a6956d13c353649e3498981ce045244fc3232a9921ee19b81e68ef7199c1b193568dcf17ac350866721be48c440c881722921efca8442998e960ae20f3c29903ce1dec4f841e790f60a640f3895701ee48e440b87950dce293a0f3c299113e278443d81e70cce478c15188ef0626497c0a1881710221efc88b924509fe) (ReplayFast.packedGroup 6 0x275e33f81a50d022bcc32486810cfe06944f189fb0cc219044eb8811222e05244fa49d78cfe069434089fb0cc2275c86f49f5899e134431e84130b9e170456290df102249c4a45909b061628924f1c143029a529c51249d78bd61b4457649b7878213b20d2ca67034a10ba230c5eb265506964fd89b709fe19fc0d28a6715ea11844eb84a720e627d43e149d789fe129c3208a430a2628d423787c520e526de2308af5094e146c53381a513f619fc340864713ae26dc52182d70782107c51a84ed0a0a04248848ef893af190407989e305ae275c282846f102e27da230c4a713f62bec281846095f7299c57a89fb0cfe2bec4fbd32b0bd627da57dc4a70cc2140c4089117102e1e542068af7886a057c9224af5894e2bd43e08af709fe41ca57acaf509fe2bde533936b03492bd688b89fb034a299c33f86610c92190419a83130da2478c0a191ed248a205c237954129162c1a578c02d006210e2559c1e7094e1b7a534c387093527d63728ba88a4b149c2928127017e510a0d2c67f13ea10bc0d28a678cfe27d252dc28f0c5527d692e8a66834b19fc52d89f501e649740d24a5b8cc227ec2538a5f0cfe296a52fc6850bd6168c9ba4a5ba4ba27de3688a5b01e627da2c3c5eb0b0e4d9c86f49fb8cfe19ec3408af116ea27ec079925d14bd299e4fe80f314c129165768afb0b3e2bd251bcab315ed289e2d1859d16e9090e12183d0942f29a40d2c1a522e9203e2819262834b285c0d28a272362204488b8a37148a203c28191c914d128de8d68a3694c7020c8c74a5187560e3a51bc1a5144e46c440d86e914a2299c51b850521120fc492b8a6294cf1abc0d2954694cb141494041a5a35a29445328a45083606bc92b8a630782285c1f88a671022206c38d86e90a5214ac27f8505093a13b451b8a692a4a050c348948b070a1254197810701ca069405191fd2719299e50b9221237e299a92bc6d114d148f60418152a443299452284f314ca291420d83c109ca14545345207a21e1caa8e6c2952aad29965348a65142e0ef48d68a510a0648f43db881b245645d28dfd1bf230947263698a50a37f198c53251ad8da629a28c9c2372a3945d63678a66a29b197c0e584dd02b5031e1d88039008a031c0ac50cba34a167c8e650c5877a17ec04a83cf0736472a835c1351ec940ee15583189fcf027c9ea823f062d3aae0d78d4899c7007403480fe99bf1a8c8c6841323591b7619386dc801b0e5c0064299a0fe0ca40e28299102d335628391829987070c22a4ca5a9fa1852641c081013d31269d0915723d50a26117828917df3f9c1304bad8cb6554a5d4c66d23910d9e1cf836696f305aca5d410d80b60432591c5fd2a792c163558bee8ce319c493f497b8ce241aa459c5f5250d227e0de92ae8fc7010498e479385d225ea3bdc127285916b633785ac8e9b00bca22443385f610ca3a4c287293d1cfe03585bc8dbb17d494381c50e991ae630390648d17167c5b945f98d72562a2f3c31d064223aa2d5ceab1f5915f634785928ab71ecc3dc87fb12b61734184430b865e0c2a219c2190595103e2fc889e8777042477c40f3ab1e03ca150c515240d03ce150840b081e103407986cf161a10ac21984090bce107c25384fd07821394363833120750a86207842b0d120a7c15084330bce107c25383bb064a32921ddc6670d4a1fecac342a18542155c079840f085610cc2f3841f094e337c36784f707762c8c3478559866e5502150c68901e61a9414f86670ff21e7420784330bce1cec36782a10da22ca2150c6a5094e0a82219c6d301e50eee07986a5077613fc36391be8777141467142a18cce1fec3fc87c510061a6454985a307e22c8c292868f029313fc4dc40f38cce5634079840b160a15f2079c57d0c1a199c344829f0d4a1dec1dd92312562472440b88110f2a1efc3fd868b21360a84a7d843508661a7434c85cd0ab20d741cf82ef0b3616ac3f181490bfa15e433f883501e5052645980f3864a03cc18481490db90eee3bd857d0cce1a2414f86a5160a1e4c55f83bb0e92156c2e6855713622de45c1867f0bfa16bc927857b0af225440e1835d064241ec39f8432960b103c36a8b30877715f433386890d4a128414f8abf0ab62de42fe87f90776200c33f956e8f271b542be477b8afa129c3b1c6d903cd1cee28292568afb1d8c36d857d0816103c3b185e7094e1d244c3868916562a543bd8b210cfe17b41f89355164a10ac301873b0f7e453ca8690a705d203c4862473b96562a541f887c50b8b06bc295457d8cce1a2414f86a50b8a1fecac3857c8b8b1d8c2f384a7081e10ac20f86890b7e172c2e28cdf0db61afc35e8ca50e76546c3c287f10f264d4419089112b261d244ba47938e76103c2158763083e179c25386db19be329435f8749064226aca6b894a8e771d8c21585e7094e103c20f8cdf09ea1b6c6528689053e1a9419095490deb0f0493b457d97521d8c2f384a70cce1a2414f86a50ff61fe437a952f0e76200c3c9859b0d3a10cc176835d160a2e24960857c960b1d8c2f384a70cce1a24352829f0ff61f145d4914d2a5e103c215841f2ab22eb433b860316092eb65578b7307e214ac29281ad02be05ac0b684ff205e3cc43f68d7c97531d8c2f384a7081e10ac20f8689053e2cac3a489870db61a9433384a725822c8433f86032a36)) (q (ReplayFast.packedGroup 6 0x490a2acc4cd00061a0432086d10ab22b5a30bc6d10005133630b84cd0822203c0d285a50be2497400186810cc219049bb89e31441185e2668411101e06942d285f100061a0433086410c2e4ddc8f58811222e426c4f19243138d185e2668411101e06942d286610c2e2c6418546178c82000c4f1868109562b022c4c14d24ea18f426744cd8d0210b453d925d144610440d280030c8247ac408911709562b441de814d02921342255c42d13f6000a216c6d30005104600186d3000619044dc867b0d02000c208851515b5104633d868109fe2b9c00184110a2e2b32208c6810cf6132c92e8a2d101e06942aa8661258e129457789d08007000c340867b16061044192842c8953070c624442da4ba28ba208c1a50d0219ec0018b0322ce204484d89d324ba562c517430b8d0e419a0fcc6012191000e33d81f9101e000c2508b31095612a424e830b0a3606942088b890bd2236446e84cd0cc2191c320850f26c212445c1837b0d0a182c2c287dd0fbe1b343e587f1101253942b586170c2a469410180c10f1d000e0fc867b00062d4420684111712203c0d29187157d0de620686de861710444e640f5835e20548f28a648007132c0d2867b082207e45c485e9099a203c33f8661157e25ec1b18ab30f9e1f5c3b9914903ce1e6c3c487990fe220242868815166203d41bc90790b662e0c82386850c16432c87885850a1228d430a81fd072a000c3de41f9834a47ac0d285f1099a198440c91490ad20d849d088170f7e1f4c36688770d42104440782af15720c2c55a86850c1643c48d2869910f6185c30a82d903f212ac060874c882313340d2876310ee06943b1880f06162ad420881e7085a20448f544118d0a1042216c79b101e0c2c55a8685144a06943b185f10d42133433087c9152a47ac40c881722921efc2b491a50d3212742168af524620dec2c482d913891d8e33d880f0cc206942668abf15661d8a1bcc67f0d0246bc1bc8af4956725ec8a48809094e429c31a918894f305141844a258cf628945a884cd101e069433086d90d3d289636c840d1566203a34fd07303ce17c49958819102e45243ca87bf2742429c34f81c30c6a0ba492c843490ef42244bd4873902e46c23e4cb191029133640781a50b4a1f242668ab90b3e2df43408afd0b36455c51247c9834a1984340880f099a21cc53c830b23d6204488b8877077a166c8eb8acf0f921b645744a798b3e2ad457c88778be252948d84873834a1334407859f0cf61a044398ab5168a2be436c9073227e551c59248738db219042cd859306f629e440784cd06161a04574922b10361ba440b87bf0f3e21dc43981a50b52169c2cd82af0cc2475c5678687094a141434e85252087042423a4a798616203c0d2836320e619fc34086410b36164c8d7867b09fa410c8eb841e944b475c5954a0f940e03cc5374797a35a450a266c80f0cf613340d2859b0b3e1e5c5c149c394ea03cc5064797901e1a0433d8b0320e6079c0d2864123ae2cc43438abf0a0a1e5a266c67b101e06942d286d917110c2e1858681150e203c92e8a1f01e62712185c80f061610bc340830b0da629ea185c9c324ba069434086472386283c2668a2514f247ac0a68811222e426c26786eb22ea18f42e7830a95031b4454044cd89fe140c2828a79099a29da8e1d1c309fe19044dc51c39386203c25381a5247e40328dfc6d11431270e92e880f0cf61a045428a1d01e6270a8d6c81323d545d62678413291629da21cc1af23a503d625580f5087113368eb936120f213349e35157894244fe1b191b1238647d2844d157236102a605483ea96332c644015073894e079a659d25d14712dd61c383e495eb191c320934295970c8447a480f901e41cc40c878722922bd4659894f15961a0458081a50be22af41b1867112f6070c2cd829516e941ce57a8acb0d022c040d2900d8be24caa659d25d15ea069456585f10cc229cc19182272722282a5d4d081165d2dd63f4808f196631ea121c5cf04852c1e06692d695eb1b444074ae58a063c3a565c80f0cf61b445c54ac5a01a3f22533c6470c8251642484a3587ea0f4c05c861894574db430a49f78dd214a24e6c67b0db5203e4078ac513ee069434086490c8227345338ae5081a47ac4089117066e1b2427f84cf028605341898a54939b203c4fb8a35139a27da407cac513ee069434086490c82203c19b95410d92522c56c84ff1596104c8f58811222e133c0a1814d062628aa407cac515ea06948f58811222e203a57acac5034a47ac40d86e913ee190457a954129162c2c57dc1af14c92bd619b89f695a70c8c9c84ac593ee19ec3208ad315892bbe352829f02121a34917471d82121c72569c67b0d022bfc20686d316ca0cdca458b2d093e1b7a562c5591699299e36989f69487141c89f4a358da62ce24fdc67b0d02191c4fd4a258cf61a04323851b13f713f415049f793ee27e692e8a7293ef19ec5c58325170e19840d2867b171617a435988112136275eac58a0a834b19fc0d289d713f127d628a89b693af069433f89d7167e497452e86610d022bbcabf81a50cfe19043468b77163e278e28b89b893af069433f8b77139b19042ac41e9864a4e420d2c6810cfe069457981a50d0219fc4e6864113ae2b4c92e89b9066e1b4c512851315be107c562833102121294773910903d1) (ReplayFast.packedGroup 6 0x2ade190832d14e92ace1dc821c94432884552c16b02c22f6210ec21d0b5127762ae855f13ba2502535c55d0ac6264a533cc39048a30f2532ccd104b9297e2ee85d3052a097252acb9f193e0f246514a43a2be209a51acb951872091c61a4a2d97ee2ee40c28c16944b30d461d82b1187928868b18bda940b0ee42d449e78ba6177412e89e71915280e036806b0b5127ee6438c63048e2eba4f7c35d08b9279e322865b059a326c6338caf0562091447549e5806e17742e9826103aa033c03a44838abe1584241838e876311341d843298652456a4eec94f0b3e25124ecd3d718692746a0b8c3c939f15742af899f0b3a26924e6cbe1086231f24e3c3f1126d269e2af89a687630ec417949a7934e16942ce8b80934f15742af947916ed264e10a81dc92f731446538c38928f318c2b38cc692670394a0845b78aba157c2db48c5918a0f4a46ec3b70b5123664d780f71601231e4d7899f0b3e2692462c1e715d121ee1da914690ef079c1e94815865a236a407c419220d200628184d08fc317dc33185a326ca46123e7c04b008a1f3a3eec66314bd1f3e2a583ea8f97101c1f547bb8d221084284476b87820fb231fc18703023a72278c3ab076a0f921c3c03728e90d3e3e487cb069e0e1c5c48b2b0a0a1b5c5b14387971219ec31f88cf1196108427f88f3070e000c33c867713562bf45b980f705da2dec55c814f27ce0d8c533948f1cfe398427891a727e10e1e31f88cb119e108435584ff2102053c0a883868c7f1b5c33d869316fa1a0c328864109fe2d8c0d783c10b6a2bf455c876b0c7e2dca3b5c67b15fa41cc5b188f30c0651941f283ef0c0614ac3e2914f2a1a0ba417680f1059e26aa0e8c60503a24c6a1a7c7cb0f920d3a284c0470096126a1c3d0ef0cbe0aa484a8800869f13fc46788cb16f60d3c59587cf24ba26ac57e93e701ee0cac47991090212386a1a7d1e9157217dc28d842108c6132c27f83c1210242742848143029e054457e87bb0cda1dac3ee834f070e0d6c1ae83330fc21acc40c881b0f0e1c5c40091f1129602541e68177290e063c80748018ca2516a3f0c32d0656252c8f189aa8fbb233c46580290faf0ccc9c347cf8a0a42745b147cb94de1f2619b87c909fe442a3e4c7c9291628e23e4c5050f7b1b4c529479b8c9e1b223c8c09d0142180486944b1809612c23c4c70306991cee2818b4e8cf72adc33d8a6b06661e244a3867b14d617cc5a388c7118a1e44a1c93d5012a19ec535873b1b020c9c91d89a68f2317cc5a38515170d1e263c487908f33181c36047918cf629ac8f886510be62d1caa08b868ec739ec80a473b8cf629ac39d8505170e49c45934747864202548ed87628cf719ec5c3471d853e1c7233dc67b0be62d1c3a383c109da193c4dc47478be614545a3467b8be62d1c39d851514060cdc9b88b270662141408487468be72e1c3678789170a1e4453585f30f6e206c33d9239065a269c8f189468f2317cc3db881b064a19ea2f9cb870e761e44535833524da14042f94791970e1cec0a5878929164ef45934789866e2e1a3b1c32123f11d3607581548e771cec1e94747a2123baa33ac6a3081a19d43a3473b8da62e1a33dc67b0d6d1a7e19891328d0305ac6bc467f82fe383a33dc5f7156d17cea458b268b4f181c9ac43d396ce0f4c2f9442d87520e3a1e9c42d14aa0c942d383d30d6d1986355951709d9185e00186ab0842144c34895192a9517ce3678b6487a7204484d958b13dd0f361e985c1079916a62af855d0b71169e2fb8aa48a4b256c40e86b6899b17ac35944ab845e1f82216c42d224111ce10f82fe863308640ee423d855208f418c442d866611cc2168933154a4f5404a8d79064e12aa239c473095749744c9447396ce27bc197948b162e11cc5b2866f085a24cc19486a105361a34084910b2466300428a907f1672205c20987fa88e71b3c5b3442d866610b45b48b5688e3040c9f392a688df17dc8d9442d96ce2a942f9833523e219443678b65154a49744c991b31022445ca459541162e290c59c441180fa00a21b0c6ab29d103d607a86b285b741cc5b3849f165d06960018037006a0b4207ad1030611000e07a880f0822133425080030da60de40f3414986f64b1207ac4ab01ea203c20884cd000619040d28817029211ba0d2c1a505b617c4995841085b7203c20884cd09421a1c00181a50cf60b6c3c8880126ba1b445a442db899a19ec407841100061b4c0f3840b0e76279a07ac80f082213340d2867b0cc20abc21681e701ea2d0c28282da81eb1334216880f0822079c0d2859f01e90b6e205868709421a842f8900d2462206440b881b22921e543cf87bf0dd20d84578847308e22054a3e85a905b614922acc0f311e5133600186d30ab21044001880f099a169c07986d113b1169e266855900061b4465944cd8006190426685698a2626e2266c5690ab249740d28411101e079c80688170006198432085a7029213322d3c0030822203c2d386d113c9169e07986d1148d15a62ac80030822203c33d925d0da228140798a6c8ab31044001880f0cf619042ac925d0ad2278c4ee456981e6278c51e4559901e069420880030cc21694369869e86c30d842d38568899b129c206879523d64df4408911715ed104630b84cd0d0206942088559085a2b8c92e8a29139e47ac408909b222e))) (q (q (ReplayFast.packedGroup 6 0x3174123890d07e224ac2d4862a924f20d45f3813528960e622dbc099106a2f9c4938ba3170e16da493c16f193d223e04c8927111e2e8c04a8a96911f026444792a31881223e447883517ce4e9c2dbcc2502c6327a1ccccc7199220d45f389e7073216dca388cc50a3e31045b3c13522b92d1e16f90b88b6f279c32686590cb6191433085b71746033c050809909f116de6128169193d0e6666489e7168e20d45f3864d0cb2196c32283990cc203e45e38b850b6d03e602280f88b6f028c664883517ce00d42ed83ed07522da49e686ff031a31021cccb47198a279c664883517ce00d432686590aba158c27a842b16ce118c24a8509092204b406e83db070a43bc5e3803d09f202643868ba3005602bc5d686ff03ba51ac6208c5d01aa16dc0948c7d199608041cc86f2975b01ac36a8406970b063490f8c4096cf33145b48cbf08ce2d9c27c42638bba174c1314b6781321c345b38ba296d3157c2b0842c96cf247404a8a8a968f279c41a8be716870ed4a1449e7906a2f9c2ed89e7188204d40da80c507d12bd606281b49403037401a804721de176c03d83e893cf33244e78183184912ce25790730965273e41a8be7006a06240c68c05178e011c4994835906a273c2a48cc6939f273c2ee8343243e4f2c13a49dd8a9231024e7c34b106910462b1856100661042461c06f03b923060c18cc8906b31040b68c9e8e0f494c602439987222d0c1cc8483197d1a2e32d8645059e4b3212ac55d0abe0952254c0b1017a2f02194c59f0b3a19ea134c26902fa05fc5db40d981b212a419785dd0ba61c1c194828704b90ca606c84a9106a0ca419889690d160bb4539483581b20cbc9204831808a012413e47078bba157c3ba92cd04e912a606c832f16ce177432d855f0c8a12a413a8775059912a606c832f16ce0a1c254468b921215745308b670ac607845ec89688953177432d8645175a0b34535827486532d9c32d864506521a2c04c88f714d62da416684a9137a0c6c4ae468b86522d9c32d8645050e23dc5358b69059a2bd4254c55d13fa2d9c32d8645059a20c2194c55f0952283419480d9065e5082194c775065112a625480d9065e2d9c2ee855f0daa1a2c13a877513cd12a62ae855f0952504c50644a98b3612a2378c55d0abe1b642d940d98aba03644fe86f1141a157c5008a0b0b3e1c1c12a84a989520ca62ae89fd16ce177432d85d30c8a0ca2418d15b12b912a62ae84a913f91c1e2af80d9140215744fe859f0de228342548b468de303645b3865b0aba174c2af85630c8a026436a86d711ee1a2c2d989f3197a0d041a18b470d822fdc6578c8b18a20774167824900e650a45d9941928010ca612e82cd11ee0ca44ae466b8abe158c10781f48b43230c61d41a5834a20ca134cbf903222eea07cc0350ac6158404180df005103665b388c113ba327406c809917ee323432d86451709036606c865b20e903665b3865b0c8a09a460180d924a60b3a06ccc6104d2300c4b4834118f2036405e8c3d025e4a8408780e51842420462440d996ce3234630826918060d0463c8207136215744cf85f10cd625a406c87432a9a0a0206ccb67191a0d0463c820724a62f940918835106215743ab87070b421bc417c8caf072203cc2d480f900de036408745a19062267c2d086f084d331845b38c8d0cb615742af85630c8a00fc170811d18da07d413982690eea07dc1098bc518f20b3465780b31062267c4e785a1232931865b3855f0ac60abc6308c6d03ea09cc3ba806f178a4f046508c0303223d946104ca181ba043a630cb67191a0bb4157855d0ac60b846018c61021e01bc09681df283931861578b67191a15742af85630ac20374072941d18424f140ef8caf00e6160c650838f21022d3c0a68a7293bb277432d8bf720ea300660089b1064a25a2624c14d13213006195831d14e92d1e5b38b4697ef2d9c2ae855f0ac6026436a81e10b661a2c5a3ccbd0682279a4eec55f0c8a2d9c32d82cd0eea17742ae8563168e29ac18c8c01064a0c844a882750dae0d0c49b89dd17ed30063228b670cb60b342ae8563063229ac2af87750bba41d413a8909156e1b5436b834314b21a2c5fbc1af18a12d1e2af864516ce196c1668775168d2fbe143827691874ed461b48c18abe2fbc5c18b670cb619145fb8c8d1182230c5c2c2cf175a494c5c248c38abe25142ae8b6f0ac607848ad89a49183157c5b38c8d0cb641d450b88c1118617742ae85d30ac61584322828704ba09843ba8c6d04ee0b8403d8c030052494c07282cf1842077c0a6806f168a42040894bf78abe196c83a8325142d2fbe2af865b0aba02644a290750daa285c2d9868b064232ba5ecc1c518ad2ee66468c3b02da50cc9d38be2970f4e9c02c8052970b300c1708c6c96d3177432d920e96cf177419f8347167209d24e1c9c316052d1e2ee85d3050e2fba4d3cb4718851a2e4d3855d0abe19ec3458b7c96cb2d941d283a319ad2d9695c8ce696af15742b093b6968f30dc2c18c5086d717c4335836b23d52d0e1cf83a519892ce62af856327152c9e2af85610a220e3a592cc6108622f7258ccba3175610c45c749e58ba617749fd8075052e31ec4f2825c962f05bc5d94af98ace318257bc9d918a127364e68c8495eb28344ae831f13792bc64e28a87157a03cc50f4aef956e2544566c3251211) (ReplayFast.packedGroup 6 0xf741ed84a9030609ac0638c1b1832309c96f81b70efa1ccc0f644a9876212a461844b5876e3122254c18104da32ea1d8c0bd017e12a46308c8100f64b3a1cccbcf02fe30b2179c5db191d031e1cc80c722f20ec464f40c78732209425a82f30f5a12d445681ff0fc60bcc0638b3917be05ac5cc48ad8fc6031c3fad3f917e91eb63d6855d0ac6441459c8c688fc712d417982c30f5b2ce462944b585e60e6463e80c7096a1eb4228813725ba30ac0be942318191eb625a8bed018e0e640af8c2b0f5a2fdc5d547ad896a031c0b58bec896b031c25a852307322d5c2ae85610f5a0dcc036815f27fe05ac96b8ba68f5b031c25a839918fa2d5c2ae856128124fca25ac2f3073231f45ab8b65096a1f8c063812905d215742b0837706e610ac22887ad117222b437984630fea4da45eb47f58fc604a421582e9115a1bcc038815f08c622ec0b58ba508d61fd45c848bb954a2e4a45cc39916ae12d4457c5db124d22b6016802f005632cc5c747e3967230fa3d6c39916ae031c0568bc5281a01ec04e44b5980e0e62179c39918fa2d5c5b280c70aba158460988b905e612d46738cdd1766500405f940917ea0ddc1b9802d08560e9c66980430de61f8c208815f186512d61cc8c7d11720bcc0638c1316ae2d942ae8561118210ac22884b5192a324c5ce8be30a4602fc0168373074e324402186f308d62ffc0af8411183d12d61cc8c7d16ae230422888ad11720bcc0638c1316ca12d401e88af0f5a148c5d39323179512d663e839908a210ac5ab80c71176335c5f68bab017e2fdc25a815f27fd22ee63e839908a22d5c06381ad1176148c9f98ba717ee4fba45dcc7d073211442158b57018e12d405f8bc526462e9a456c55d0ba6157c0168a9717da1a2c34b862b115922be45c82f30aba157c01e87ad0d2e0f4c45788bb0db20ca23d6cbab26462f3225ac0c70732015c3d684b517da2eac0af8bf7185523066608398917317742ae85d30abe158c0fb88b9041608140ff8c5718d642fc0ee48b983ee157c2b18c9b03fa07d463a42f398fa0bcc063839902d605845fa88b918650bce63e80c707320bcc0b5816117c6307c45cc45101be2302179c8b9018e304c1cc8c7d16ae2d9465f8be917da1144179807125ba05846154be9818e02dc01583990aba158434b9217198210ac228914b00862fa2660c55d0ac20dda45cc0c707322d5c45c816b27e532fe0b580c69173031c1cc8c7d16ae1144179807125ba05849ff48ad91720ca44564c67841208041038c670586326a63ec0c718fa2ebc0b78ca899672e5c1618b9c994f0a543154c7d98fa327e64f80c6994330b40af8bf0993f2fc40b68ca898fb0e645ab85db18fa03e49d38c8f80960f9a5c2c0471709323688282cc98df31bc6164c7d985a031c637c1631951318605e80b7173530fe021804118dd30566208cce982704a45eec12719292f1605f9158952f00b40178bdc93bb2b842cf8ade9347079c4bc47e399ce305466940c78732031c3f18c13018a176c2ae8561036a154429e921707c926866158c330d2e307a4ccc55f1332268c19485a513411f8e4ee80c7152e0e643f18bcf22f22d5c5e68bb517aa196c2e9864506960d245e282cf0c562f0c15993e28fc71f8c5e74bdb868609e24eec825073124362ae855f1219031e1cc8a971776031c412c5610aba0ecc1b940c796ae031a3f1c55d0ac25022063c0c70aba15841bb84511895031e6288c4507462f6c9918b95017620943f18123024a30ec0638c468fc7277461a826b186e06dc6288205005e00e48b1826b186e01144998bf90fc62886171826d187d20966229323172a02ec5ed8c510746277461a8205005e011401c85dd0ba630e44bd862b146a097c4128a2112662fe408c9086944328845ca4953987e30d41358c37036e2f6c2ee865b0c8a2fe417181eb187a0b4c1888725056e1894190895293bb312c62889dd18762d5c2ae856322f2311c34b8c610d16441407c8c6d972a509461e4c618ba625ec315867a93bb0b0c5ed932313b9268e2af89a3133117ce2f983d298bb14ec5b34c498aba157c31390c2988333842358c0e984b0c8c3594c21881610da609c55d0ac201c41b94c078aba158490b4be78a9a2f9a602cc131807300c2338469180d300e666846d18192fde2ae856100fa487404e4411808e03942084a9787322d5c54b4be781a62f9609e81b497b30d0c1884b878bb60f9a54bc0a30732176c2ae8561242e0f9a4eecb9502e230f24e7d253092d23061798071020120d61d584828733331c1cc89dd106a30941cc852f139e332241ac3990a5e2302383c64d0cb2011c02584968b6f01149304399906a2f9c3838c41026a0e642db85db170d1c1e41a8be7152e1c1a5e3c62926092eb609c8ba3876a131a5c3c1b5221e034c0628b2707cd2a5e41a8be702fa061461280f9178d16de2db8cc7111f1b3c27c45f38aba157c9ee45b78be6223c36d855f0aba16cc6658cc7152e16dc6628c410d2e0d246474b8581ba43ba04dd4e10135249e99183e68be717cc447c6d509f2331a2f9c88f0aba157c2f985b319961b6c66385b71882249c1a580d318fa184c6604a97906a2f9c22484f493cf112427b488f998e223c27c490d8c4616ca447c099198e15742e98563111e16dc62092a31746249c036806b01a603440ee8cc118fa)) (q (ReplayFast.packedGroup 6 0x2605c824703921cbc39487690df60d9c0048096815b0e9ca8f40938c260e8c8ca4051a556000ca34404d887a113c32f401785da4682005c04d002e154400580170e1a01340568be50126014400b804d0016031c1ae86590cb615742b1864508ae4f345b48ce1199e310406d9105096a0b3467593ed02762b1a06dc09300164c8c0274093809a02b45f28099002e13f43228659009a031c1ae8b6708b901461a4804c809f321c0598bce802f0134005804f002e4c8c06d404fa646336405a8bce802f013c02680ad018e0d7432c8645002e117409e84c4802f005c1a5804c802f013c026800b006602b432685db0cb2196c329855f0c8a024c0228017253203bc04c805109ee06d488784db027a04348be83e480a319342ed85d30abe15842a1853129da0f941c7807325e5013e005804d00a2013c09a865b0aba158c322801701fe32340494051809a002c028801701b70d14049d3e5178202d464040518016013e05693d8809b002c06e804d188a02d49918bba809b013c005804d01ba305c005801704d1013e06e800b009e1fb4622404f80160374027855d0ac602d40608bbb187203e4882826d12a5013600e92ce802f00cc2b185610b6d002e00b80b901b6042c09693cd16d2002c63f8bfd0172321423580dd187202b49f080b9018e0d744e680928017005c05780dd02b2002c335834517f22eec5108c368017056400b80af01ba002c13583451775002e0ac812d096a042c9e68b6901ba0134028804f018e07341a28c47186e269c621835108d60e042b9877d001607ba0e6c15901ba0d145fc4159825a12d408593cd16d203743358159069630ec2af8c4718a2269c34b89fe82b319ac1a585a08277031c2ae8b25086241cc5fa8bd70ace2c7a096c12d002d042e00b810b025b02ec06e8c4501720d2c640410b818e04b400b80b9015e2f041ed8c7f17fa042c09e83b501b6193432c83dd09363224260846d0856024e0499454825b0d2c085c017017202bc06e8bbb18720f741ed80dd096a09ac4d38c51188601145fc83b5015a031c1ae864d0cb215742af8c4f093611b458e888113b2056410a868b027221ea06dc01701ba036c085854d0a7e312a085c0bb01ba153c62240db8c9a196406d850f0929036e00b80dd01b6042c09d812d17f2151c607413b988e151c670412d8a3602e405780dd009a0144063855d0abe15445dd8c39188612d4135835108d6269c1c08a8d163a1d7c1b187a5095d042e06d8017017603742ed8c4519b214c41f240db802e02bc05d80c706ba19642af85610c8a2da4a3f8c091796335c66e83e319b611a40ca8c2901f211745f58431158d005e00b8ba501ba2e5406d8b8d0166073206dc0dd172a0f6c0f54017972204b45c780db002e042c0cf8b8c821711b4063835101ba2e54026805106fa06843bf8ba10e2209cc0858b9905c20cf45ce4017825a03745ca8bb1002e2e340f68ba701822e6c1358b990276083c2988bae82772e3c5c880c706ba196432d8645027604f43458b9d163211745cb82d1056a2552107c0dd172a02b40da41ed9762005c1ee8b8c802f2ec40968b9101ba2e5405a80b3174e2e6c0f68017041e2eba00bc4b517662e3c32d8645027604f49e6868b173a0b445d58017172d083e06e8b95015a512a0f6c0b5174e2ec406e8b950a76031c056835d0cb21914231846b175604f41da84c12896117a0f5cba7018207361a58b9a825b04b45d380c1173603741a58b94836304d4a25412d81ba2e540d8812d06f6176c27f83ec836303745ca8b9101f22e4c0ca812d98ba2ec206ec0b701620374a068b8d025a2e441ee8189176104b605b80dd0762503425a8bb301622e341358b9907b62e942c181b1008a24cc09641b1818e15742af80371152159c5cb412d816e03740588b8d281a2e4c1ee8183176103761d880bf01ba2f14022826b194631c409681b1185209b40c08cb08363158c2ae910518be4e9c5f5862504822d52096c0bf01ba158c1d8855d220a317c5e2826b18e206dc03d804f0e4a06c460481eb025a0b84658833b192506c60198411170a503a096c04f05c607aa06ec0c7016207b406e8bc906a20ec425a8bd50ac615748828bbd0ace00cc02880ad0bb60fb40e68047025a0ed42998133085601d41b4820f0eda2efc3af92de825b00cc0f685630762157488280b1177a03740e680471792031c25a8bd50ace0144056835d0cb2196c3228bcd0362120c5df820f167201d45e1812d0f262ed2241c0c706a2159c96f87770e4e1cc4a1f8369055e10ac218909f176906c61ff8401016207b41d884b517aa06c42f941cd81622f2406383b1096a2f542b3864d0cb215745db81cd076a0ffc5e6849708d606c458841cd81622edc06383b1096a2f542b3855d0abe07345e693cd08d62c742c1866b177d07360588bb7018e159c1d8804f015a15742af866b177e4b7c2c1877d11561ccc0ac92d3178503761d880b103da193432c8b6907520f645e780dd092a14fc31493aa81bb02c41d881ed018e12d45ea85630aba44145de856716d20ea41ec8bcf17a6118c0268051009e0d7432c864509062f3428f84a908561174257812d01ba03fc3d5870d055e1cb412081cc89532f3406384a90862508c5da44a98aba151456f41ed8fda0ec425a83dd095207b40c18c3283db158c1d8855d220a) (q (ReplayFast.packedGroup 6 0x21c619288b70bd600ac018885b10db0ef435b90ed07a1004e009887a8c2f004c30b44b1802612c2430c01324dd21560098b7a90a7004c9ce4851802653ba1e3c013078d0e2e009838a909f004c87c46ff80261bfa376c0130dd91c2e009870a8e0b004c382484d802644923d3c0130f4d212e009905c9093004c999484580264782421c01325c9210600992fc907f004c8bd483d802644ea3fec0130ff92036009880c9077004c8304837802643fa419c01321ed1076009841c8fe7004c3f9482b802642ba014c013005101d60098074904f1ab43558156904b004c300933290430924843481d849209146af481584c208d4119815290131964a6780c68fff1aa4aa747fb8b024bc23fbc6590c9e195432387fe8e3b0cc438e47e58cda27c2028c13d00a1090e2e182428dbb19cc36e42898c020a22388c68d0e211f8e356911e8f7704bc0da47ad825e512a3d5c507244d161e33185868f270e4ca50477d85460b32046c3c3011907b628981ec8847108c94a47778a2a1daa255c33709551db619b842e8e6b000c90646f780061bda169c00305a50b3e00182ce8e67144c3dd472f80064aea396c6a50fc916b635085ac8e4f1de485b47258d0a4d52388c413233918de33486368df7000c9d246e786421b9a375d0732a551a8e00193408d1719a4942466b8cca4cea000c11f0001199e0ff87348c4b05fc6e14097808a012c1f380970bc60d048bb45d18bae0f9a2e0c18b033a3aba2dbc18b030e37122d0c3e10bc90b4600182d08b1304c40878113091e4c92028d10f098d013609c804d00a115ce1e492e28a8701b403585ba8a67198c3368ad8898b198c337912289830ed45e344b58d0e12949ae44a983f60e8409580c10de5120e1f8918d0a02445c3e09494885f0a1c93c406785360bb4033415d80420572166c00305990c8e08f811d201102ae00182a705a5023611d80ab01190a663b2895b0f6e207426985c10d6d0696303825b04c206ec0ef415b867e47c209dc6630cf5042e176867a81b747dc98140678ce649ca032c68719bd018e07b84a71d0d018635185d080730adc15a8d74806f137c0ad403580064232019c45d083613e200acfc51cc60adc80040138276004c430813b00260054465806500ce0a6408585bd11aa0c8c01982af11aa018c01a803700ca211417f82ed1f8e39ac15b90068067019403380150532042c2de81a50276004c46a88b10cca232c2f6832300c200cc01c880922921f4ca6286d71142101c06d83f11b2a209c123861a834b04ec00981a511a90a6614c813b0026005446588d511b6198c1919185102e1efc01c81a58d12211201cc833000600d401c86990d361274174845d0cba069214cc13b0026005446588d511b6198c1919185102e1efc14c432380c6018401b803900ca019c2cd85a508aa22d214cc13b002623549818844802b04ec00988610276004c00a86d511b5005609d8013085e22c400a8895053220cc52185f511aa199492e885506463094113881108bf445c84d87f6853304ec00988d5085e22c43328a43108a0a6c1768298885f00dc01c867d076317f42bf40158276004c00a88db0836290c01a8039076213bc22f8003106607140198037012a358a00ac41b006a00e433c8014876304ec00988a1148623540318061006600dc357922b10361c5c0da8815035e025482f8d41028a071442a925d10650e9e0e2931283d709247de401589e6117a009c3370026146c0f58063006a00e4033948b098e005420d845d0c82550200ac0350072018c28d8067098e116435784f88027018c01a803900ce1b4c1d38013294e192432e845d261a131a009c3a722161b4c19b8063006a0054009803900ce05549b884db098e11621d3c1eb0da6018c03081b5002a004c4258153028a0c9401a803322c907ae0f586d30d9e22720f5c06300c200d4019801500ce146c0da83370d9e23440d7930d098e044444584a50a0a390c6a88f9b1d623eac0b2819d1e1607ac6f4437d8dd6173c2c443678332064475a43459bda06546d7433b9eba0adc7be427d8cba117a136c6410c9e117a10ac65d08b9083e78292971d510726282936e82b33914a888f0c8277072409d815883e3342c71e81611c5507be0938e6483db1a44964413b8392018c00a8067027607b442886a50da219ec420829f0da6132444d86cf261a234408888870cda1184205868d093e205c3fd8109181507b636881c9027607b442780f3107d07b60e4813b085e072409d81ed102e1184367884301e6214a0f6c13b094e199c3df81ed03e2166c2d2820f0d3a1efc0f68337261a085441e81ef1075085601b803901e60bb442694f71055083e2cd86890d0e20f48eb883a83e3199c853830b0d061a244f1883a83db1a142d190a68277212436786d110e221b40f68811213621244388837027648dc41041ed8bd64cc20e4c1ed039107be8a8868f2a7507b6885833904720c5400a80130a2a05520f5c015039b145494d41c9908a235443a925d10660bb4032806305fe00d40e6950f1cd2072401a80331a12018c0308e5d289605bc71d41cd908a235443a925d10660bb4032806305fe0ccc01a8015021e543c72f81a11c31072601a950f1ccd0566422887511aa03cc42a413b850e4c3a096c54f1ea1042e33b81f081b708bc30393fa812f012402285e304f9) (ReplayFast.packedGroup 6 0xf2469948b182ca058471f48ad828a051c52048ab90262c6c2838b3c8e8f05140d787468e5b007415646118f6a1ee43c3873d12b60f3ca6386110e591e9e024821300e915fe3d3948906e215fa0dec1bd03c120c61138a4e8d032074418440382e205bc72343ff88060ffc03a41eb9fa207ac122824b1ae507ae0f58d648beb17d496c8d4a8beb1a040b685f48fd70a7c3f548a79b0239d40b58f909143092c432c5670d39211e0a388fc90633f2c1238d7a9053091c6be406186420182401c80313e5204e2828503161d200e1988a589003176441847ff806200bc0158d5c8fbf0a2c13a457f837a15fa3eccfa10ace3e523d8c11700e91e9e012802705591e2e74f81851bb5018611385fb00c11dbe2b3839f0edd1e064de829b12d10f5e13883d70bc91d3e7e48fff056a39b2340c6811cd91a7634e89408e230a940ee469d8d3a1b4c498469d8d9e1b4449f893d0cc61a7448091ed1022426c43c88f08d3b0cd434e948b123d1a7634e8929066a1b3c49f893d0da224ec25287dd277624e234ec3350d9e24fc49e86630da247b440b881110361e7c88b86e90a06522c48f84130d0e12948c0469b88421ffa34cc29f0d3e053426a87508ce714a440986b68cd7197c22b835d018d18de2ce88b28b0b1a1c3ef87bf24fa1614232869880cf0c9c48440638dae019c36788a124ba018a16ec0df02a9018e03186cf00ce26444cb83bd05ba0fc436a89aa8c370ef41f882dc8af7129438842e98cca1dcc3df856b0d36070c17482cc80cf0ccc03343a7877a0b762818147035e4264268406780ce180c5ad82dc86df4c1402f836e85bb019c157861b068e180c9c386770daa1b5c367944d260a0e9c0248829108e1a7416e43a7a70e019c3018677055e51341d3861b0daa3fac2bd905b283e0db429b843f0d9e036435390d90cbe0aac014823f1081186e11c80670c060e9c9c386770daa1b5c15786cf01b21a9c18883150556186c847941f289a0db433586730d3a18da36ec94b138e244234ec865119e0fc44524673a70e180c33b82af0ce600a4024805b1052211ca1e82dd864e0b72339c60301b21a9c3bc466b9136101ca1e80d3069918de3bc80288c374b5cab4878886df226c3d3930506de464216ed00120220b747ee45f59c7e05bc686456585da1a2434e43a780ce14dc36b806309e907160b88d4682ef17b41f8861a80cf019c30388a880cf018c367856502ee2d045a7832700ce1b545a541778aca1b3c2fa81c516ee0bb434486690d9e0c9c0bb86d516e505de2f786cf0dae2d6455783f1077a0254a7f87850f021e2c89087bf222e1c640a1869d09a2147c0bb41c58bea159415786cf038a1b5c36a83a7157a0ccc9c3931103c24c4a1d3c29b05da18dc1d38b628c6f1a2417681c50ce6155414d866b1572019436e8b2b0b36167c94645f58d9e27f42b286cf0bea1b5c50589f3138a1b541de8a07012a16941f888b30b8b4d4c1e745658d9e253c2b286d7126d159636788f700c61b3c49789412242050c36a894b269a200c3d88911077a2002033c5a511661f643a7806713d10e9e2d286dc80c7171415786cf114e14dc36a86d700c6106c2d393590bae16d427584ff27aa0ccc9c381e10a6e22ac2b28aa7074e2d622b2c3270a6e53ac5578abd064e159455c89c505da18da455c94b1282253c49b891111ee0fc49a681af13ee202a031c8a700c611c630387950d81018e45386d50a6e1714367806315e62bf448d8b01064e18dc17689d280c71b5c36788a70daa14dc2e282af00c608e4238947680c72314157894b1282253c41480f70b4a20ec9f380631d1606bc7f9813d1c89229e36786bf114d22a61998b5a914f036492a47958c9241d221ac7952a1a18d421a45c591521b3c45385c524ba2602453c6cf0daa4a422e2c6cf0b8a49744d745c5914e1b5c45486cf118a549c2f683f10e4a41cc92e899f134a19dc30185c50f8a1e543df8b3b05ae261a454c8a70d9e106c36b85a70daa13cc9ac85370bae13ac9ea925d132e23ac4d5899f135e02541f885a5035e366c6c88d5301a621ca453c6cf114349744ba4565838a0c9c15785650a36090404a931303c6487c755489d89e64bda008c01106d1226e038906c85a3086410f82d0913317dc9a7918c912b534422d48918436085c12d44b386e20dcc33e845a872f047c1cb846b0965024e1048092911711fc9c443058c7a0c12443c12b288522061de90dd230921ee33c845c90e70edc203487181fe008c0ed486d813e028400e928a90d700ac0188d8d1aee1a5c6c544378bee10da42dc07d02a520b6155883686d719b41b5879510e5208e36988d2886f00ac01891ca86d700c40168c2082f305e445e86cf117d093e302907682f300ac018836b10b617dc0bc886d112105e642d85f706d605e445b8031018e00ac01786ab078210dc40c87870e7a0f442e7824f26b6208a21bc85b0bee1adc1b5c32d06560c94411882d142e478c19a88be82f305e41b5887a82f3216c43888910bd600ac018802d0d6e206440b881b0f0e1e5438b83cd02f20fc40a18899213a541c43584090cda10da1b5c85b10e222440178031064a285c119832b105a0dac15188a7222218149a5487b865a208a438c60d10e2285c2f5802b00620ef41e887810f0e445c40c91850c5e19bc269882d02860a8c43ac239062d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9b6136841e89e32f2c0c4817d1e41111e5e08bc31f6608147f1443ba2d638c40b08d1484db09b42a084f10b024b5c13685410c1a111c21d84f1088a1aa4376855f0aba193404c92eb09f214545df46ed89e209b42a08581013a020421d86ed09da223a376c4f104da15042c0809d010208d435485e50c0e1bb25dfd40509f213b433085d70bc602044279349013a01ac5df49cd9c821f560b88d4e83e31f540f889cd2a663892278c28709e12eb6a518d8302d639da278cc4904da15045d6833718420d3409f84f1098d317e0b6816f1a212eb613686cf175930fe0399306975b1504376c51509f10f0e3768c1a84db1b4c1e18c3f04da04e45d684c707564c8c1f54c3f878609b409c84c709e20a1c610492782de34ea404cf8f1aa605a478647fb9a4e05ac710426d878618343fd89b90d8a1a3c136881f07ca175c5ad43c38c1a30fc1e186450bb64ee44048bad124d0f0e3638c490d524c8c2c087fb013a0f0c86983e704ae54245f54c5382ae02ea61fc6c30d52314c2278287187d315e9c48c29133e06bc62aceb31f3a064c7864c5398922de2627d3b9170d31262a78050988339640b38f1a987f096c6188c2a986f049c86d4c339a9e05a47844c318ba617741304c2b8272435c973804c98533ebc6cd816f2065309e737815f1e5d30967b786131f1530862eb922896f330845bc8e449843530c0b7816d1a292de65bc8d52970b3e4c72481711aad2aa62d285a3155104665c28118983f06bc4cf4c1b8272465a60cd1512ae92d1e08e8b46982f05ac67f4c1383760782606c27b04f201242f1823704761072605c67d2629302641b83e6980f3ed47f082b51cad2ffe309903281d30964074441d805210741ad4bfda61619f40ef433b867638dc71d82b11c7900565fe80151cde0ad47e54bfd802a0acc1588e5096ff063c0c68e0896db17ac9b28bfc944f289c5bf8b6c97fb19bc2664bf5805a00c40158d0e977f4c2c9748bbe816f02dc5fa4bf9830e06147044aa580862a9208cc1191c2e047471d4bf79efe3df47c28f5d1142351a5e0cbc3178125ee306855f0b6625ea05bc0bd016d2fd605b80c10172353a5f6cbed02fa060c77e4bed9d4206247ac4bb38c262eca51acaf7146a1a725cdc0c704b62e6c63c8c8b114231525f4cdef17d23ada5f5c3ab22892fa60ce8fa097c719144044bdf830e060474c420f9e7e05f477440bb8176083a13ec64904f92e465c88de697af3cec0be8ee497672ecc0be81831de92eae01f8baa97ab374c0c28e9697a706346d641bf837e00a25e6c5bb0b660864a9445c19b7e17047724bb39e9e062474c4b7b807e2eca4aac0bd16f5083e10789551b9206747464bb5976a390258ccb1916f52f2e74781831d952f1e0be818703123d025c2c12117092f1610082071eb92c660608b18978708241008207177a3f1a5e0cbbd176d06f60de81e1177f158c32f4bbd83ee4e5c4544bb78406082c7df4bb59c72184c7244bb3808601047604bab808200f46d84b93807e2e4a3ecc7d91ec10cee19d82b3056a3d7a5d3ced5030a38025d2c03d1b852e7678e8ec703263fd25ccc5d9046e08bc7eb4b93807a36ba5a9c20b13ed07be47e81ee96773a6c0c38f3c933f2d4c1e941198246048408c8ea4817725544cf818b030e36b205bc0bb016e02fc6b640bb9a8a02ec7b940b5967637740578d44816302c405a8b92971f2e3c6f340b5817602d467a4b939a9e02bc6f340b1816e02fc0588cfc97233abc0cf8fa6971f17047cc4b8d830a06246fb4b85824e046c70c4b7ba3fe47bc6fa4b538b462d4a5b2cddd1d46067c7bc4b3b816e02c467b4b398772131a592ce411c3e06146d340878476021c13b4b1da4d60a024fec9fd1c3d2c660598de6962322fc3ba82d29287414c29190568b3b16942ce894295e7091c34e4aa5807a36f2432c24710c92a5e05980b919e9293e0c681851df9290e0c681851c4528860c28d2893ff03244a949fd9c5e064c73c49f7874a50ba4f8c6a90d5614624f1cd5102d23c2a4ecc0030582197a454c8a913b208240fd8fda93b322a47ea81ff1fc522a60fe820b040e3f62416c2b3056e3f0a244c4890fed1f7e33b8603270a46423d5c4a50f551f560f8816f0fa91c3e349849686ab1c3c30186ad066608e49c38b5b0cee180c2ae941f06aa5222387c5370cee1b5430184f326320ccc11c88a9105a514c38787de905b08e429b84f32632180c2ae86ad20ea194415585e50b3220da3f1c33320ea1f8c9c3882c93a7378478181911d4d27360b381691a0907c68b081f0938f05140a38a30933f3a5478281851ba125564aa81970302064c6d74955841e05fc0be8db886cf0d141b3817d030637121a2c95506ce0d124aacdc91d1a067c7874953875e101a4a0ce9d247a370a49fc2bf216924f62098507099d24ee11789329273182c2d185849267157430285e49263106c27982a09253106425c845c923f037c94f4013808a004a480c1bb03b523f60928129025638ea478c5df07cd23be22084f691b7020c46ac08904f123460e380df026a3d948f1885a919f4c949bc410b821623ca1b3c17f06cd232e6e58eff030a3a3a460ce2d1e0a05ac699472d803e1cb245fc1bf03e922f64778109123922ee083916902fa06146ec48b9853a0a7c4ae48b780e6101a44ac07101fe225245acf391e76) (ReplayFast.packedGroup 6 0x20343b788431099270e683816f1f51213683a8333051e497432493af06992036129883b029e1aac406884d0782336a406c25309cf0f74175c23906660baa129c4e704a62034244cbcb10da2022129c4890ede139c35584e3051e4d6c9ea8b79295a037c1a687270bfa094a244c9c30782545427583dd09121152614c3af07520d6a4e1c40525ae1aac6c48b78901b0f04300880c9283270c5c548df865a237a273c4e708361aac614828f128130a62fe867d2ace037c22d49419ae6362c20d955104a6236c191c15301be2de2129c0b702861834355833f22120c8c6358b7918d2037cab381530bb21874129808304ee30a4863820907461ffc8ca803f007a25026c5c4e708361aac20094cb242a362606f861f2acd35de2ec82769ae71aacabb4d65a5da01f48604d63a7ce35769ea8b789a9f3acc7d1846b1f5135161238f5e959f037c129c0ad04a6054c9db80830ba10b6e16d8acf094a127c5804c95878213aa191cc9506463aca6a0d02d1f1e147c8184d11a05a3e3c29190268edf1dbc688851f0a42412a3b7cfa91f5a14747d24205840a1dba694c5231b2108c611880289a234144291905489cf106c66084e69a1f037cab34d079b2e4f547a8429181f603f4014829123b934166f6819d1d69283e5078afc99fb03cc57e4cf79e8239f40b28d8899df4a6404f870d01020fa23fdc7fb1d65305e60b8dea99cf2a9c04a893699bf337c7238d5502ca3c3a66fccdf1c66058468b4cdf82d6057c69e42b5856a091c4704cdd9df6542c7aa4cdb8c3e1792669c197033a3a72665ce911b9a06147804c5587720ed43154b5994b2265c49b89f326122d62107c20f18a9061e6658187030a3832665cee90316370a664cef5030e40e2649c0c7073e0e4c6694c57808a012c1f542979c2605fc7aa429185220a5c03a4bdf8cde25e2589c01f16252f4ea5c8cc91df606147094a7b8332378a3c5c3d303ce29ea396c72d013d0d9e3af8380868b0d9c1a2878b03122f4a454c205041622a416a8fb28ccf039494f41b7836e199a5ebcbdf17ad22e6a5b94bc83df19e46494121824207ba1b3c14306cd1e0645c87808fd70cc43f54037811600da627c0cb18ad2ede6278bbc8e67081c5db44c18a96130230bc7330c2d108e1df8422994b17b4652437d8a060df2049c0c101251f8630587e090a31aac42843c780060f1a664c189031a370a663c161175d33160c1818d1bb1177e2ef83ec977b176c1f44447977a111a660c5190782521265fd56507cd2f16ab288508ad74cf42b54203978a3d6c1018f6c955301ac0ee499b9552266a646cc8d1e9932ee6c886131b3532ce2ec827499633ec47bc86131f4d328e77f8f110c263c2264fd0311eaa058c7d64bcb993e2f2c72281631c612f2e64f816d1795327e7398f8f02be3cca64dcff1206a184c8144c95824e046c7684c938f324a62648c24504923502647ccab02c630ba156d46d055a070412e4c8d9e3e184c7ab4c8990b62de22cacb5516f106fe0258595071206fa641c0d325e1320638881e2955b2ab4641818303123a72556cf0d1d6606547d6499b93362ab262bd3d9262d2f567fe8bd51ae1301e6a28f5b1ee23dbc4508f7a97db13e427e8bbf883613b25c6ca57063a2652447c88f299916762ce869c96cb2fb45df40bd971a2d9205ac0bd016925b64b694b3297925b64b6816f02da290c677496d9da625b44534b8d971a4e047654bd59fde3eec4508ff685670acc6034bc19202179259cc70b05a52a5e056946707cd28b6154802885670acc72a82b11c9509a61348a2c817b02f454b4b1982e234da528c16502ce35fa527ce3502e234fa4aac955163110f621e8e991baa067479d443d949e10f46df4a4f832e064477248cb9bde3c440c88eb69177058c0af8e768ddb017c02d84c68c4b0f84a2844b19bca2f540bf817d1b7510ee465843b02fe05f46d9443b9bba064475141598876056222ac6ed117618948b4443d83263822136c60d0da6160413683c3876a101a136cbc1189209b45288449087a0f0c527880887871b4c5288139098e46f402f8bc10892160461f84b1167210f42278c4904da1aa436386c308aa0f0c94c8c5694a332046448c8d07820f944dc868f14a2442ca654c8da216055a645c41b136d32261368c491902293c0f84c839eaa05f477d4c8198921b4c367826d19063202642c187031636da641c58100a618fe6308b78841f18fc1074c818da61604624826d014207c221ec449054210f4227813901be3d946409139264e43cc0aa82a3106e020c8568a5107cd0f0e62783e707860132640c2a102ad31fe7d28e8302d6364263eceb3033a37aa63acf991d5e064c7844c699fde31a47bb492798ea249c683816f1cad31d67b78d4502e238e2150c41b0541293e94c8c8307d1223e527888f1b8d30ae9cd90f2924f05ac0b68d68901320244938d7f02c23cca493c163124d1f5662f87d517691156226855d185611525d6c15703e12e165d68b8498e33cdc73b81651b05305e60b8da88e231c441674c25984a3e4a388c711059531ae7d2902702de3642634c16f1ae1318626d84f89797059c7864bc38e160b3a5e0c6d3083d2efe75b8fb1032a3c4215bd2fb07d10ace60382b705663eca136c6d304d92ece09c92dc954b00fc552488f83123852376c8bb1d3913c65f68bb309e1)) (q (ReplayFast.packedGroup 6 0x2fae2e8813917d5331e6638c4a994332846254cc7998e30b258ed40f187923061038b1c916323044588d4b02be3432680cd931d0a05ac7d348a7914e100c6aa816d1a2d33ce96b809d01022efa5b4cb6907d932266449018955b2ab47f24cd39e5639b40b28d78993f20dc20e46bb89e61aea644cc891e6d13ae63e84ea991f065c6fc4c8983263b824cfcd751cba059479148a9909a09e2399c73311523f1c1008fe289030f4c4cf848098fb1aac2eb949a912b3c0c0ca8ea6864722541918f9e98eb11a42338eac98d71f5c78281a11d1931a668e81951a5530a66f081991e0527be322865913de031a5fbc3ad25b61e9a454c20911512f5e797901103263b624eccc3113b2096a5c6c02d0056342a5a9c6450cb6196433544a7842e076a1cbc397094d00e668580391ab12cee5eb8c74894f29dc2538a9095e72bcc7068ee903223cfa579ccd31bb2064c6e1497792ee129c24f898492ef25dc252897e84a7094c7858f9b03263ac20aec73502ba2f0a510ca2115e63b9c0c88e0a95e7064c0cb8dc0941f283c43981931b892b3e6109276958b24ec11793a8918724042b785a111852ab65628fc915e635e2410c20710412aa68128f4b02ce3a02510cdd71e7a067474d4a0f832e21ca057ca0f016602bc6964a0f9b9602e4679491d8316065c78648c3837231a244ac323112921ce7078f4103223baa33fc3b30f4d060643981810cfd21ce7a0818b1bb50c8e1918bc71d3e063c74a46278bd6499a06ac0d50c4e21ca426c5d90c5505e6015884d02f11f5e0ca819b1d510e5e252849f15050c8e0c0817d1dd50bc60bf817d1b6d094e91a8b3a839f290c6d541b7817e06dc455851919d106de05f81b7226a196c32286590ca61934335855d0ac655445bc8d63295a4b7446182cc836f44d432285d30d821b6c6b285dd0ba6525c0ea91cd052a1fb496b862b00da16a205fc1b7017e073c12988ab2a6a2312129c1b7039e02fc03188c52a6a327c1cb9030839f073c45580bf0646073c48e8151029e4e6c3eb8028839f02fc64f8323017e3eb45108253039e40c448f8a0e839f037c8188151273600a40e793d5141d073e0e782f10db528867d6903104a63d9403492d7141f05bc6cc425384a640c2119c233239925866aa8a211a01238e7078eeb030a3e7a44fc6ad06660a1c83a834d04b6308449d889e864702fc19188e3123b545445548e3817e40c40db8323017e24fc7aa8aad115a4e249b483f9909e0b3a191c32302ad0e5e7d6825302de037ca718d98864706dc4629209017f02fc03181b7017e0c8c1cb83f914b22cf449b83211053052c79943f98d7623121cbc1b7017e146450788c486471ae446240bf817e0c8c9918808864702fc28c8c950852045422a40bfa21206dc4b088e307c60c8c94c83dd105240b47c78edd204e35fc81183a1017e11ac1cb891d0f5202541fc4829a4ba20a249ac16f1a4d238e88481b712c224d41998186905320a4195832d11c524d6554948d11ff24d4196832511fd24d649a832114ad2aa607293891911258628c84e312c1061e0c38c7d2a6d2586413935b0db524fe5c683250656258245bc347059922461a6889105fd20a649a83271329204e08f8812834b14dc97b81a4902704ac752476f916e3f344148fec836f1dbc49f81b71552204c9c48d411eaa059c7444aa9927e1dbc55649c3991e313244acf0f03263ad23b7c1b70ede24fc6a0891f112a05bc4098fac9287100420290ce8edf2de449f87ed0edd24fe0db85189207183436d48959b32365c28f8d52909b350c4268d56855b402c82c869720a906de0db82ad1a9a122435dd52d2909112e19f80ba855b06dc6a687990c8e32520dbc1b71a9a0ab419f86bb089642d46ae46bb8d760d1c481876e8d7751ec5bc94ad01be24fc8328d890bb20cfc010831102a50ab66a681b70b4e52b419f8b79264610ba129cfad02da3a22128c2ad0cbd06de0a182531a9a14dc128876f1a2213fc27086bb15520d345aa8acf02a2053c9c3844b1fd600a42ca8c6b1ac64e2433c88951a0e45044e18fe904d6148c4a18f6b1a9e3d8c0db8fa2959f353412886bb04a62aa41a68d1116aa31ac2ca80df0ede138c29b8143141e0c8c9c4815325ba4f9c1f380b1003e01c415791af1326270c7f487ff0a46250c5c9884317ed2aa63b783410666240e5078d1102864f545a98913138523964728903064e258a507c4e10a6e419433c9107159e471235dc2510ede138c93b8d4c8b6b283c33d42518b6a35341a682530782094435d8151029e4e1c014842718524c1235dd4cb1b12362c2ca42518b6a35341a6825307821aac30385a71b1617941288b788b6b094c1e08d4d1b2a366ca3d83c10d7616d46c646bba8f60c341e084e1107a1aec6c6889b0a6e441c8e28d891eca254c0138aa90599366e30390bc9b2b094c1e08d4d24ee51eca658d891b1b2de46c5c89b25b9362629b8679276e4712191d32301060c8a6b9d4d9202935860ef825a9a9b094c36d473f80da1cfa694c8f706622422491d24911e523d649188f49a0f419433c91c5015a1742634c90104ed2d4e95b8b53049234a46a94b539b2e09247fd8f749287250c7d748b7916e35bc1258fb8916f09241228d60909b160c6a6484382562d4a406c89b0e0622dc17f4253901a094c99c883b24ba358a406c2531076) (ReplayFast.packedGroup 6 0x4e6408b81c1088e2eac1018613119606bc45687331ea5080e21d80b511ca080c1fe82f1105906e60ab84b1073600c421d80b5154a0f9c38785e304ee06e487d85b3088e094430988cb174e06bc434425191ca46544098dd2841f50c451a40ef841e03bc0ab84f51795083e5da80ef8186055c07786b9179503be061867908324c8c36a86a702ae1afca02820f01de0cfc12880a1013e01b40358021003e007403f84a7108251241b9887b08fe02ea128c67926461a9c0ab80990b1202ea077c0c30d7e03bc68c949281df055c06186d50cf2208c10786bf26461a9c077847b08fe11145db847904a20904396425182322a944aa81571aea237c21d84b1040e00c41cd919a81df1a9c4f794d313de19e420c86a701de123c992825081df19e420c845d0132501499186a72936434c0368a9703a20db401480ef0ca2474493b420f99c602649c986bf0cf24c8c353820f068202ea107cce3293601ac03480ff232e008c349822f2549030e0ab80c309ee083c06184f702ae2f2c5dac10329ea0412061c0c302ae23a627c8808841f05649c988e9041d258e08588f30662258a478c8bb183e2ed223ed199003a113e381809c8187055c6f884bb08f637e406180cf176e23c427c8bcb089e11f26fcc4f9279e2f2a6f8c5170db60a3c0ab8df91be2030c27c815708a937e69c98df789f22f2a6f8c6db0832055c6e686230c96125c1f18c0109f234444568f03030b373c0c28e928c97192c32687909b9b5014050809d0c0231ec00f801d00fe4f341ec88610c96125a6cac0ad0ca2125a697cd2f200935d66e68d749a5f3e0c0b68e688cab191c32a864f0cb21064a794d198d4e0264066c0cd293504360868d949a1334240b481711c51342668481671a5d293e527816702d2346268dcdf102de058c68d4df19a3a05a47464c1b96f242d41a6447d88fa306a6d3c34916f11ac63588da69bcf38147998197202923a61a18808838b23a4a4c81c49bbb37746f3410d883204326a3cdf71be2351a6fbc16302de34ba6e6cdcd02da52aa0e2c1c51ef937c60b48f009bd3106424b4dc5a32a02e40598cf88c8727bc22e864321a5366609581231ce1309e0918c2688e704dc23940099f1200247c94203840635247af8247210d352e1d2839d20411476817851d1a95359e9e280e89aab359c729816b1ecd00267b38f5f0012352268fd3a303e1309e08e8e1a94d34f9c837483f805220fc53446418c82191c24a4bf79afe3554799486987a6265c17689f290cf0f4c0f3886710d2362235cc6b919c52c665f1847892534a0c76e486b87b6124a411d3ab259e4ec427a889b003a03fc49443a3874637a4827839f207d163e43588228ae72fdc2c78542800b010401f80051d72347c76185731d7d241e6e28efe91bf366461343a387420e8a090c12111fa37c2017cb191f1900b6016802f1c99156e2ad890711bd204e09488129ba73e346e98f308f630e846f34733809607842d980ad0ffe1ccc11087b10de537566ea8ea691f30054193831d07e223e2470c3f111c1361679d81691b0937d68098fff0d2e40625dacca3176a059c6124df19f02048c0938e4287470e6c1d190449bdf4af46f84de9873a0e948204de7873a406a6cdcd9b1f1936de01f803d1b6d37967988d7d02ca39c26eec3a107364072613cc271f152c66aa28f3093fb372c4fe81671631317e70d8e9302ca3482149d2d705264f524e6cd0718be27326ebd431187907160e28e3a9bab386c0b58d209ba705846be4d459a9235147b74dcd9c52058c71d482d9e06148c79842b1905a393c1588e5e9b973cbc73781651af5371e01c82471e25341e7378d071f1537160b38e38986736fc619816302de34da6dfcd7b1e5e05847c54dbb80ba00a26d9c21903b536c693c8dab8196369e8ef82789b3739c40b58d7c9b3336640b1816d1c5d366678481671c81341e0b58d7a9177341c45d49a393460f4a6cad393274612526c6c0992935362e021803d1bf936261d086f29aeb3c8c72e815f1ef9358e6d0815f1b9d043608281032556043228ec51f0a3a3e2a647cf23191e3ffa6aecf351cea05946c04d5988a6354a6aac1651ce5354e09a919696d7395c6b481651e2d1f667d087d91f2e3da42c18b6a9a9f0ea43954d4d872e02544894579875e15e22b2c4a50ac9352e81485231f21350e368867a9a5b19a42b24967a1ca26b246fc32511bd019e2f3806692bb2604079895c8ab7241c2ad8966920f0c9c18e832b120d1e263c4892e8c7718ec196832b11d534360af8da88ad717a42b54ce3813e338c0504b71a906058c0b78d2c91d335d48978f7c8f13025454e47378cc6438231dc9b1064e2542316c6630c210a4e14987888c2326bc3378b8a88bf089ca63845f0e6d17be2f78227029634341de80950c21134e1de8061064218b42694639a8fe0faa319ca2716e1156e18e832111d1134e31c86330c76156c269495f864a257a2c2c46908ce3bc2183c14b060b0c1418342d9a9f20b642c24845a1aa211437b4d4186f60fbc1e083e48b971acc40891170296134426785cf0c7a03d22d6c66f06561acc2d688110b96536a459c5a51165345e89e84512415156e352855a9a1b104ca484b538c9a2d4a5efc66d17bd342e0f284aa978317f45e083b09a0f341c0b181671c91341e71a816d1e2122ee79b88bb1f25))) (q (q (ReplayFast.packedGroup 6 0x136c5bc8067000e216c00d807d09b614440db85810139001e07181f100ce038c003815f019e1c343558bcb03c71b6c35f8d8c82bf001c033851101c6057c94c86ab17961b6c35f84f30d7a501404f80a10042007c00e807f00da01a41b8948910822f3408888bb11e2120447283de82bf001c03383c124ee1b6a003c0670782144407186ab0c1a094420083dd080a0f6438692d1013a1e4412086d50c0224cc00f801d0c8a1964063815f16ae078c3218031187e131ca2388dd03be045c00584471926001a128c6d500ce144407186ab04a24a642ad89551aea015446f8207163a35d494c860d013e0284a69801f003a01a42c0861d0bfa0784088802f117600b46db884325960cea128c06718f60f043558d6714be4d6a110c6791632203a0f1c0cf09fa44d4275405580aa241c0b1816d1c4d001e14290870e861ca4021803d000e362c6f78da481c7038c03386ab27064f9c26d8b531eca016c8358511017d038e03380e303c61aec9f641e381c61b54144939300ce1aec4048103020a4aac35f86bd004a008c038806f022e226c0e0837118660e8493d81db29121ffca6f8447118a148c60381e3007e346c75341e3816e09448cd8c911849038e03381e3020613f40718c9483c71b6c144806703c6487c1a1813527c203fc8ae80c50442156c1d884511bcd0ec690f81350db603fc8ae93e1018a08844388059221e1aac13c827b273e17744268bc51ab2114c1d8858c8443008c355825b040631ec0ef85af08f1078e03386db0c1a0a249c986ab03c601bc0fb80ff0046110c2ad834d101252046eb93a309b2114422981c11026123c2ce862319b609bc110448f843255740f041e380ce1b6c306828927261aac221855b069a2024a408dd727461364228845303822f0440981e3091e1ae42ce8cdb04de12322cec7ff1bba167413980048d73520424787ff272620249d181c11026375c36d860d0d721674139800504e2336a002c7ff016e0a0c8ca87410df200122cec0b50b391ae61c885b91a95192ea4080b50ffe16766db9194891f081c1008fc088871b6c1448442891b188c1ec8596891721342c583e688f3144434a44438c0249ea1efc1af13a50a2603383df05110f862af951c87bf338c2d38bb48513019c67182890db50f5606f885a851350ac30086ab0512157ca4d8069019e03fc591802303be4bec9ad42898c020a241179362859303449f041c19ba6278c0b781631a7106f672d8f1d02ca35ba061c0cb24d1019e0ab80670a3227c436786d10d861b1c061834b069206f416483d507c20704562825a87ab055c0618349037a019c4f885190d9e1b4436186c706960b243b681c08593443c09a81b522ba03fc06280250592157c1c78b86859304d407f921f27da080c2ad800f10e203840da80c522ba443c0ab8d531ab2110c33e85bd155a323c4b18bff204d080e07080232182096c22182c917f906f6061834b00ce146436393230405030e03385190d9e055c47480c300ce146436781571bee06f41439298837b019c28c86c70379057e5f08c3902be30721c2c6970cf5030e03385190d9e055c474932300ce1464363834d26d2019c28c86c718a5019e061806717ca0314069847b06860d2c65f40678a2e019a101c76d1b5505ee11d949c80cf030c1a1834b221e487c03387bb091a1bfc0628cbe81df34244cf406781860d2c1a180ef0daa05ec887921f0e560e1406281b5026a019c8eb82030b7a1064a9c406782ae16ec1ea84f5034a14dc5fb825300ce231a1eac6a713de203c35f8acf0b4209a448090eb04a612044cd83f113f90e1606180ef0daa443c1a583430e56487c1c283d509ea14dc2de91d7233d0f5620c867913de080c353827b117e121c65f4385a43e195409a820301fe008c0fa827a84d3248c4728cd284a7293c644417ba64636c2077c0c306860d2c887921f02ae1b6c077817b27261eec24686ff018a0f9c61081c189f2156c5fb417b82ae07040bd84f717ee51bc2ad417b82ae27bc27c870917ee05ec1df935b0ab5080e1c6870e8383055c09a81b5018a13e457940ef8db6030c1a1834b01961eec9f4910f243e055c32580ef09ee4c8c579417b97e630bc0b38caa81df10646e68497071a16e433e84f92425030e0ab80c30daa1b3c07781f1272619540bd8347067e4ecc8cc8137101219e422880230d7e347c4068c3303820f8c387847311220bfca1e938b094e07dc5bd87ff04a6080c13483d310062d62134c15707e206bc4cd8f7b184a328c6ab8249028a211a101c92325961f620e0c33f038106f60ab81bc82f7055c077880909ea030c07781571012347c35f81f10caa4e4c353817b04060f8c312864d092d080e0bd834101de055c0e0c1f1037b4e4c05d417b818603bc0ab88091a3e1afc0f8865527261a9c1a6817b07c6125c32681b984e216820bdc0c30d9e055c07781f10caa1b544048d1f27260d3419784510d7a1afc07886a709fe02d40dc83ef279a0f541ec889b0bca2a9438780ff004649dca0f85b31826111c3ff843b037a05ec5ac83d282f706bc29488cb0f86266c2ce8715192205ea0dec8e504a2352c6e941b981de02d406186cf02ae07c432a86d51012347c9c9845108561af435f86a708c6035c619927b04d210ec2588031073606e424583df070a0e343ef8487232e435c2f28bcd037a) (ReplayFast.packedGroup 6 0x3ec30684d919b60f6418b437f9a96192a18bc2710476327c05a8aa5114a465425184ad1111019e36a8c61000e497403340bf891a1a52033c44300ce037c18b4067800e497405f844301be209c03386d102ae144406f81530106025c0db8beb06fd110e36a863f03e11006329840116a61044a118ca08803193432c865b0ca60414663942328c219aa02ec05f00ba16a21efc15707a622b44d043b181a61eec1ec8be5092d0e964a7809515790dfe17581cc86ab1aac27c4327a6fe07d20e6c9f103990c5e0a98083030d0bfe0e686950bfa18741f190c70b2d0bd62fe90c685d717842ec8d0e8567081c141915505e90a26224841e84fb114427e41e3824e078a10fc4d711dd002604683e30839001e0038009043e196c7f3821f0bba196c0038d65062d087e133821e84d318748694267801255a400493d504ce001c303826909b644e43f1426984ce11c400342678012001c13386db066a0a4a133c00700124c8c1754253971e184c5f4425196e2520210fd121000d002600380092241080e84084f883f3351c9c741e3823a04ac75841cda24e14620decea91a46058474a41a589161a520afcccb02be377c0c88ea482bf05fc0be8db4826f501ca054009800e002432d85dd026e0c42082d3ad18950026003800909b644e408286bf0fc504166308008817f1b546304009801202fc1a580070686487c887810506aa16f40af83e3047241c413a86510b2641a20afc007068643a2082c00706861b6c082808320e214543a64105800e0dfc36d40bf80120d2c05f8009243e001c082809705d608e483883e304ea19443f190690c3a164a082c4e7000d02fe1a18009800e2de49c98f6527ce4e0c02d813700120d543678679017e46dc32a8d9520e100265bc8105026e037c36d81cd00122de209bc333000d04160038333051e306a033c61f0e4d00269c98186800f019c00386ab00124e4c1648341068e057c09b8ce31012136414781a50d9e1af435f86bb020a040c0378025004652240ed94df0176099ca2883e1286228944638c50834b019c003828f23e5057e00480671eca4f9c9c194cb22fe1384038815f0cf214dc8da415f800e019c355800901be4f9c9c1917f16a647cc31095668013001c1a58067000e0024a498137850e001a040c295292500260f884db16f1001e0038009018611f400480070e0602840338515000e1c0c040800900ce1aac5e581e300ce02040038bcb09b21aac117860114ca4d6a077c07100e60bfa071cd631bc102060048007067e0a4a004c00700ce1aac1a48081216a4ecc8cc8137101213cc681845100121b0c8cb80e30aba3344a188c31043e28d2004c007010242d41a48809274607049d9845100ce340c8cc802309e604dc19f86db11220bfc239855b094e0844aae8aad2902200c0778dbf0a46548400440ef87ba09ea071c203232e156c6eb40818692369c8bf81f0800f019c28a800680ff1b1c1a6401587260e74666400780ce1aac003921f221e057c0fc82890d76005406592a3013a181c010801f010201fc1b8825d287609f49854015800e019c071815f03f20a241a1910f0e561aec110921f01de069435f825324f60acc64081bd155200546e58c41103a293c34b88e6837b03bc13481bd064e293c34b851104a20f4a193cb6b0c2631c20decde5037a0ad63098a4e856743ac8c881db004e0dc2134c67b11ca379434b8c7084a70a2403380e3000e057c0fc8343034a1af435f86bb04a6443c90f85bd0b7616a439582210d5609a4462857f160a230c1288de515521dbc47c88e084a7057c003828900ce038c0fc8343034a1afc93d41a58d76487c29b81a504a604bca208c9484a7487c640910f0b7a1cac11082530a2209a44628251037a184c554428982be1b6a13ec9330b7908864ac8be483f307e4ab4800683f3019c0af800701c60a240fc834309b61b6c29b910f29961aac1b98221243e136c36d85370b7a2c4c0ed84db2996138490a85110db614dc1b98bd50ec623144918cbb1a9a40b40b88e868443443c9808be512b209f411041f989b607e2144c15f240e001a0fcd21f034a1b6a0afc00703f2057c95142859c063b5c0c88f2a82bf019c0af81f9000e032c14284d905121aac991910f07ce2c9c9ad4289819606d402d921f0d561c349678601003e007403f886104ba15740ef42858d5644d43c841f98daa07e2128c91312ee0c9c6e382b283f3057c306800701c603bc0fc855b16d62e3410382511b96030414280c50f762f946138de50742465401f8c5e850b156c5b58dcb018203bc1038b8d0c1a0a14144803d1b3237941d091948513156c1428bf716d6372c06080ef040e2e34306910f2602099423f8445184e36dc1a18cd3232a065c1cd8f2c850b368467c81651b9d09460fc815f000e038c1ee855b22ba04f46f280ef221e487c37f8c2716d6081c5c6860d1b6e188c63883a51b89057e03384e30d56001c0af81c710b6006c90f92f326b5057e589806709c2136ca658007221e487c071815f0daa156c80181db050a0a249808be508fe0314128428989663f3c7398fef1afe407c81383c90569094603384db000e057c1a186d50ab6038c1284285800e443c90f86ff02be019c26d86d50ab60f74071834304a31d8c702819d1db9057e03384e3000e487c35587fd26b5001e0718067000e)) (q (ReplayFast.packedGroup 6 0x1fe2e9862b0bba0b0c19f8317088e03e413c407ba82a005603f8015091a0d2410785d3018e0d742ee865b0ac6098490f8fd700f5083e00a848d27d204fa03fc13f002a12342ae83490bba196c2e9856327d2098418c807b859a001a00ac13f091a174c00a82892852279c2898c550db500562e98311091a083c03f862b07b2005430682b3027e01ec38683b080f7031c018824118624b3c9d3807b06aa1114633908727a2101a107c311027e12342ee85d30586097418b84c70e1a17742e9825d0aba031c1ae8c61041d131e24685d30c56111c259c48d18c10c5e2ee85d304ba031c1ae855d062d111e9fb94370be50c46246890d0886111c18882b30abe15742d9860d018e00c432d8563000e0b3418c8219048216e497983ad06aa114c0219087040e509c61d4453a836310a188c48d06220ec663082028623177409f82c30aba157ca3183ad0ba609744869299170d04fe09f848d01321b542ae855f0b660b4426b413f898e04fc246864d0cb2174c1888c552602114c1d8862a88a7487c2d44311898e04fc246855d0abe16cc26b82d11862032c5f242d18cb615742b184b303c104fe263848d0cb615742b1813f059e135c0ef8c3f0a2213e209fc48d098e0b442e9813f0622315426b845319a2085c4f243118db61b1c32d85dd062245fc12844d78cb61482168c4c7091a196c1dc85a905a2001a03fc07f0db5131e263848d09d5131e246865b09ce131c04c84d7091a196c229852185a6001a26bc48d09ae13ae32d834909cf0b3c00344d78abe15742d986d5098f27bc24694a904a112362a2848c894715742af8a37094512ce22982ce891b152424644a794d622da246c48d0a5e129c258c48f0405129e246813688fb031c1ae855d0abe295423e8caf13362aaa246c52f0919128e2ae855f1489123e07c8bbc891b4c8c5de448b8a8e457223fccad018e15746768bb11142319212fc5dd0aba174c12f89fb0d3911f60638c590ace32ba23cc0c70062312c61b8c9688e709141248b9683fb07f40fd8c76862f30d457b8a670d39098e13180c70aba0c5a238c0c70aba2e7c62c8865195d117e06e8c3901722e52229c0c706ba174c2b182171fad111e06e8c45018230e200ac015018d0ace1598bdd188d1116021803d1791110e063839b073a335a21dd21f03b9101e0598bba86ff33a466c852118950dce06f92c286ab31e460e816318710c5e61a8c3d172a228462842ff940219342ed86590abe158424a947f07c90b866378c4a857f13f404c870c856704ac0948c3a84df010401f8bfa84a32c74a0793fc843f02640504203a86231b20f1c32108bd06ee02f8059080d057e00280070006057c35692530b121cd20afc00502be06940dd86a70d5613e44e141bb800a057c00380030b12494c16782a7021e01a43c841a581ca216a0afc15f02f3494c0f8415fa2fe494c5bc40058da20012043c3d303ce2772040c01b00b60402002c0810daa13f4002808726461152040c15f010200120afc1a502be1a9c1aa415f82be001499180870175057e00386d5000a069404381e3014201ac036932302f225540dd860d013e534c010801f0bfa0dcc0ee833f04d20b2c22483a302bd078e9ad84d909f1057e21d815f0962081c0f181cd806246520ddc03f007a36dc5c981631b5906960028081010e270c0038087179603ec0028cc12646000c0bc8097034a028403594d30bb2174413b8487071a22fa0d2c60123ba20dc9ad4179819e1e42043c087017f49740034087800a01f4003917f02a6532c99183d500362f0c19f8186810b367c0b88cf480cf055c96a90d48013160c4414005851e1b54033880909fa019c40486d50406001c2218005069a0afc03380030daa202410f89f10cbe001436880070d2a021c03388090886114407d851909b20214426862b273e4c844008008810b001c03386d108862024043851909b21a5422880fb0c3a162c0e683e7010a011411b841c810f019c40486d50406019c40486d506aa00140038443069a1b4415f92f900ce000c36a8809043e197c05f80491285001603388090daa13f40338251067e07e41038809088611240e08813010e02dc228800700061b5430680050582069463d955d074613e486386ab03762c142438b7b232a00c401581791a6a05f469241bb800e000c36a844300ce202410f84510892021c00282c1034a13e4355865f18f65574863884d0da20bfc13b41a580ce202436a820300ce001c22180871012112422880050c3a0b0436a821f0da2202400380030daa13e44f881cd04e213640d2865e800b094419f81f9040e070440986d50c1a0abc1668657000a0e8c3ff80b7038209442ce9195007e346a002c8090c3a13e4404860d09b217941288207016e0704137859d0566001468d82e1073a0e847ef4087800e497403388090daa13e40038443062e0b0403388090c46187c22880fb00061b5410f86ab09b2197c66d837f03761aac32f8693090e1dd41ad80871b762e621bfc6d104de02fa18bc067067e07e44048443089207044098451000e1b5410f82af0fd20b349a38657062e125c27c87ff04a2081c31188090c1a13641ed8cdb016a09bc1418bab06fe1d0c8ca88ff0eae12b417c431780ce202436a84f9000e0cfc16682a50cae019c404844308a21ffc12881f9040e11240e088130da2) (q (ReplayFast.packedGroup 6 0x33ac01d8015001a2ebc02180150ca62d4c00491b9185a05a46544043802a33843298b530012031c5f8843101360f242a88cd88077153c004400d802a194c5a98009189e55a45f88c2d02ce00546544009802a312c006806d0ca60054004808116a61bb4231805d0096324c023800b009200ec00a80c70062303c6398ccf19d6046c0ff83510b060d9c3714009801a016c02f806d002a2f8c2648008801b00540068c4b00fe130406c8015175e01fc063800d00862f8c09c805719d60e7c62580dd00da00c464380910586325c09380f900d608341e18c730c1a01044108ca881f300545f1855d0ba6158c2b081df03ba03ec42440d9802a1fb4991839881230054063835d128e097a03fc015001a010c5f1842b002a336409c8057189601b4063807f06fe4ee46678091079222bc5d74091818e0d4400a8cd919d60e7c06e855d0abe266c1b287310f1a0fea03fc01519b233ac063807f07922ebc1b98c6e80ff0f4c2ae855f153e167c5504057802a312c06e855d0abe2acc2d98a030772281430694630f4e07dc64b812700ae005406383930736333c66c93b907b620d45e94057802a31cc0208c87039a031a021c00d00da00544ac8c4b00fe2ecc00a8c6e801b0034048801500da157c3298b530aba003404393c91896338428f8ce907b2031c32686590086127c218907306c62fc4aa18b1e8087031c00a806d0abe194c5a9855d001a021c9e48c4b19c2147c67483d9199e0d44021812901ba0e7c01884a30c52321c10480570efe1da41b480d908c6454c2cf838081b3003400a806d0abe194c5a9855d010e4f246258ce10a3e33a41ec8645158e100460a4091802a01b42af865316a6157404393c91896338428f8ce907b2333c021812901ba031c1cf80310c9a196407c809b13360e5c314843120e6125c6438bf1040a082484f8c63055e0b0c23c400d801a0054675400d921a01b4329801516a64f243c584430abe157406385611896338466c80dd02520f245d78091001a51fc1d6912908c60874a318c7303fa219a048ca03043d003600a80c700da0f4c0f38c4b19c204a4667800d095e1e943af8090801b01b41e981e70ca600545a98ae7018e157456f835f189633840948ccf001a0f245d78665182a104489a918315a10026383805d0096012402380150abe33ac6398ccf182a0022036c06d0a96036207cc55f0aba266c55583291561036600a806d189614d46749403106a0624607409b8aba157c53e406d8db201b203fc01519424b5c082406d80f601b400a8659210501ee2af855d0b66194c00a8b53018e33846758bf10862128a036c0151952312c170816f123e2eba00ac48d00da0054039c05b00b206d2036c015091a01b402e804b0092011c32686590aba157c28486ed180a222443e887f1106167ca1a89a680db005400c806d259e005410184db227101b600a804505e50056036834b00fe01b400a809b013229ac039870d08fe29ac1318341031e0362039c06d01360264535807f00e601ec00a848d0cb64fd407c82cd19c6098c36a847d0be62c5a07cc34700d90366063855d197a2e8462d88a11939026e0368015091a0a3c04d407f84aa01b6067806c80e701ec00a848d0c9a1964144942907562bac24d406d80f601cc0368015091a176c32c865b0aba158c27c84ed243e41ac61881dd06920b32039c06d08be01ec00a848d018e00c41ae864d0bb619642ee865b0ca615742e9855f0ac6191403f826101b20b0c7eb81e1218e01cc0fb82af28520acc929849504de45f409b8c9318061b8c3af84b116d21e4c07c8452826f031c0188ced193227dc67240d980da17742e9826100fe01ec00a848d0c9a196c2ae8317173611fc23884730d3a04dc3648335067e23fc16693a301b104de03685dd0ba609842ae8b9b08e211cc34e801508fe01ec24686db0c562d0c49b80d9818e50d428f8af880ff01ec00a848d0bb6196448684f9091e13b2036c48d00f64fa4246807b0cb6191432c80150c9a4e9c33089e700da174c9fa807f0c561b6c3648335067e0f7a03fc01505fe01ee03f834b00f6033e36780d880f701fc2ee855d0ba601ec13080cf05a22e6c238865b05a20b4c2ee8bd90ab5033e501807f091a13f45f289ee80f701fc00a848d0c9a174c036807b0c560dd436d407b80fe00542ee865b0ba60d2416793c500f501fe09b807f019e2d5412840cf891a005403f8099052a026e32692050db501fe09b807f0aba196c04d82cf019e0b4404c82d5091a174c036862b09561b6a067c07f0136196c1678317278217742e9825d0e1a18ac4cc87f4813701fc00a848d0c9a174c04d82d1013201b431586db067e1b2204dc65b05a6094403e844e80db033c036407f826e243400a855d0abe01fc10c85b9075a500a03fc0150bba174c03dc25d19dd01b600a848d057e33cc27c4015802a0d2c00a848d0cb6001c0368099094d01b62468007002a196c2ae85630966080c88288b6802b123400380150132123403683490cb615742b1843b059901b600a848d027e01b404c870d0d9e080c1ec8b430c9a196426d89cf0a3101b6246813f002a01ec04c807f285204e4224947100da026c101407f8ba618ac063835d0aba157c03f820f088e001c5dc93a701f20abc3bd8a55195e27444cd8aa2841f174c315855d18a230ec623897b0709) (ReplayFast.packedGroup 6 0xf4208bc147022e198c87088111036445c84d8717127a2a5485281bf02ae28fc19281cd860a07160c78f0724023c220dfc663110218f487088170f7e1d2c199813f130e0cac4ef930305da4d342cd82b919862c8208bc147022e141c5974117965e2af48c181170c2106065988a0d082611dc49e414181be4a6a09fc80700ce493208ac11518020c9450f8117877a134490887b710364d14870832d0cc6253c89e8b76822b17ac9a28811222e134426783bd0c5e172c50f4103819e040a058c0090d5a1bdc8cb407b839e52c2036c06d00f602c427d852f0cf6508c06e811501be52b405e813e822b0d145b29323018e0cfc0e0869703f103e6305956a816301ec036852f284613ec07c8a6903da0abc08a80df25ba52b403492d7017a163c6ff888f0162046c34b88d7108503e603d806d0a5e508c07c86d3022a024406f93e7017a046a07cc07b00da14bca1183a30da6045406f92dd27ce52b40348117055e4b5c05e8dff111e02c408d820b0d2e235c07c413f9bfe223c34b811b823652fc0c681891b81046e7088faa822b0d1499180c7068213c46518cb1184a05a463440f985f21d64896886f110a0dac42e40bd81064c7a036c07b00da1b4c05e81410b6902f627d86d300da19ec29788f319fa0d3c05e88a726460a4c04c40bd867e34bc08589aa80db13ec03d852f0da601b40a08af1017a049c0df85f501f203940a98083010b021445340f9914e063c0d0811b2a4102f619f8183059e0fe4153885a80db13ec036812709ba137c05e82930bea03e45788c01027e229a07cc12702a24e1c94a8704817b04a4093406d89f60d040c1932300da108408a93d525ae060403490ab092a190444788b90d264e5419588c680db4c8c036888f117202f430980f8837f2c1c99181a5111e02f4129861316fe33220dec18d01c5045635584ed0bae04520c1c341124e2e1430987d51a0d060699192d700d242ac24a8641111e1a4c9ca8a26814f524c053416186664974149889e82830a8c01a82cf042e0cfc0ad90d5270e17647eb4137898a438208ac00903e2237c45d80cd0c260152082c07f19bd02de0d0818f1d5d01ee27d80b70a5e01eca118421092a124c34983ad0b7641bc03792dc80f71b4c03d40cf912a060c0c48e9280f7002405b852f09f60374067810501be0baca65807b02a5041600480dd00061aac42795070c9e109c2149469058e01c403794df0b7604142b782cc820b0f8411d81d282073cd4a8981611b01033e42a86a3019e4b7426f94df0ade20f206ec10327ce10a44db40438646010c6358bc71d29031e1918c6b178e063c0de40b78da6002427d80b70a16108435580dd020a10cc08a80c7026e0bf4a7394df059603942b79566826f42ac24a84930b16150c41540c78012000c210884f03e213b458280c6820b0cfc1a08735059e0fe415390d102a615cc044808304ed037627d80b70a16041427d85b5060221541a784df01ba229a082c4fb016e142c09b811518022bc40938105114e17d409fc18f2a4104562108855212e053c9c384df022904de95a832f066630044a0878121c2205c408874b213604dc4e08969145e32d44de413793ae29ca042c18f03460212093c1f12646026208ac02906b60eb41c580d9a26e416c1a640cf90aa137426f8114816f14bc36980cf016e035c88480d9024d04560049097029e1bdc9c380290d2a162c1ad40d9a5ae4f5489e873e81af01fc0f840a7813e029c05040b789f61aac19f834102421cd416582cf07f210cca6591090e16137c08a814101062fd405b8927038a035c103838728d62a941c8919b156e22e2067c0cf01b204a2042c0851bc104a68848293024f229c2fa81a1031e3a9c08dce1702e2347206cc0cf09f6137c35580d90cf623cc67e834f022a229a06cc32f09f6137c0a186ab0666045495a89410f0230042f590e11b36470440b80d9137a29cc8b88a2e822b4b5c9ea893b0e7d037696b80dd27a9041699181a5117103e6592816d17210376873873e81b32604a2f89ae819f13ec0f893232719031e2a18c7c8137063c63540998132026c0cd818f0346372204dc09903023c3c0cb8dec8133026404d8a7b1e09026e0c1818d1ba102660c08f9e81232e2ca608b0280f7020c6f9807a810f095ca49407fa64601b41a2407b87c218e2036c11329ea045202ec00901d2534a02dc3210bdd015e0a18a0e809f146c16d404993121bea021c1830fad00ee14f89e08063141491640158a7e2d0a006c5951795002e32881be80130024006813d007600542e9804919d60d2c005915d0c55002e004834b019e0054643804317c6031c1cf8009002a00c4326855d0abe1b6c31983490686325c65b86c919524ee4445832b0016303c9e98b46809300ec006800914062f92021c2210011003600a8ce10ca62d4c01d8009018e00c40068ceb00924fb4a1182af0016303c01f88430085012600a8ceb018e33843298b5300122fc403d8431013601245d783c919b218a41a493df18622462024c01519d6194c5a98ce1018e2fc4218809b024a01ec2af855d010e0e740048031254655a49918099226a30b45e7803d009218a41a48c87009e4f7c1048aff15b2059c44c91528093002495185d3194d003600a803b0012280c00693e117e1003600a800d175e05c465440438692325a01dc0150de2))))) (q (q (q (ReplayFast.packedGroup 6 0xb3a01ec03d022d08a60ab83251051089611a8230843f198c9ba421d828a051c52642198a5a0042108c21104e9083e336955b08dd026e2fb85f11555010e191809b0085083641b8b750051082e485907f12d508167878f3502de05b469e8e332646508c1a24131826242ac18940118dae0042101c0cf1e690086a658020837303cc47b402f8bea00bc45340118a8a0042004c009037107fe004826683fb002413441f980120baa002c0090009057e004815e819b002406641f7801221120f0c0092325077e0048cda83a70024ab341cf8012526a0e6c00907ad072e0048624838b00249ed41bf8012534a074c00901d106a600487e283030024467416180121a6a0adc0090b1104fe00485a0809b0024026412980120d82093c00922990496004877882430024a8e411580124d6a088c0090ded041600490d282070024a2840f58012072a06ec0090351035e0049324818f002424340c180121c9a048c0090bc90216004865e80ff0c942fc4071849e245a036c3312b010046369801080ab052c269403d864a0cb4482403586da0772008c6d9002100860108027078a1fca017c1a11ba900b604285f4802314bc008802f005a13ec01e948f07d626dc991842923aa01c408081f0805b10ac2778451006a055c297805508c6055c28d802d171100d6297803508a20ccc0934055827e041201ac52f09de2e2421f835d006a2e2c5068abf16a217b492e81611362254433482ed012a472c3c293610f7e53e45c1403588a20ccc993812902b606fc39a91e3244600d2017c01100da14bc03f802f09f600f484080d6807b523c26f83e4805f10ac277815706ba146c017867b1696233455c88c914de198c0a388810bee060419286b30c7a104c20b84151032206c8e080f50f0e1c5c0c7822b045a0f2c0ba8f0b0dc204941d08114805f055c28d80d708c600b6093833f0682237c6ba80550242081c060861311764aa41658c0101c600bc016803d1b1101fe228942309f6523c048834501ba124c1ab9323109e031c19f81c102061ebc03f4091a9964b74038837080db0044036852f10aa137c277948f07c901b627d8451087e14bc0368a9d087e11445a585f70222205c3df874b10321cf43c3914906ba2d3c3319265168202440ad8991065627a4449889705360bb4696930305760ae42cd81250386302c4978789048607141e640918cc606fc4c8832b13d2224c44b829b05da34b498182bb057253e42cd812503862d146059361125e1e2404882431b26071604994c6837f0a8c1278fe7114d01b6215851b00da2ae40a38abd0cc643840e28811152a445c49e406d86ba17dc036867b0cc6461440c87872396023c04a889f129501b61ae81470302141c2fb815b0c5a438440c87872396146c21590e110321e1c21b8095037e4d84047889f012a0e940368944837f249419981292121056e15180350e6a4aa41a3833f02b60bf492693110bea42ac5c28927031e06843098eae83030ef42fb84d10f6a1edc3c3881b2396100c4024111a36647ac4029185065a198c4968b3f049e2632071c1f12646038a048d3d52646027c0508345003a01a4088407f80fe0242008c6d9002104fe598850716a1045e5388321129901fe1968acc80db198c87088170f7e20643e985eb0fba161c3f090f529f201040fd83f5037d0046008806d0da62e22036c01100da13bc03f810d8da62d2a06dc87911e501fe369801100da14bc55c81470cf6198c8c288811022104c84d8b2b11e621e4537807f24a61e548b7407fa1b24472030c66321c2205c3df86a10c16168c16c8586802301b4277852f0da600445a8807f08322e2c55f810d02ae4d845068a751706155c30585a300c2254408b8c011362036cac54117800644f48b785b324a62d92086c33324ba0434838407f828e2e2c5988abf022e141c0ab8f471e9e0f2403f8d3c822f051c598893d0f661efc3a986870826141c8b98a0d030204241bd8117170649744d8930305360bb42cd82e503ca165a08bc5570d164d5a008c06d00221b4c2778b4f0cc64384408909b0da613bc08b8a4d10f227a208bc66321c2205c3df874b13d249744c8832b05364c0c176934d0b360ae46618b40802301b4277852f002104363248651021a45ba008c51b0da6045c20c842b028e004433190e1103220443c386cd222e07141de8437110204fc26886350c7a055c0e68099264622d40c78f071e120f2469541cd8cc6118c2f586d30856146c197833f068207340e793931802237c02a802f11fa35d48e087b107ea081c42b86f2839f000c929916e839b447424980cf0d260dec19280f9142d071633190e1102e1efc40c87d308c617ac431885f26c22ad430585a30fba161c87a94f9095218520dfc12b1b1104fe36981470022198c870881b0e2e204488b83bd09a20ccc09f81bf2122026431d9323038a22d20dfc6d3022e0044199813f028e198c8708811222e0ef426884190da6058431d8161014e4d84849818f0cc6438440b87bf10321f4c33185eb052612fca90832b134904563d484ae8023051c08b8abd0022055c5398115064a4d14408881b222e426c38b81cc80232af41de88d711a6051c20c85eb22e610ac199813f0c5a26bc87088811032204420b841522921e1c9b08b810ada00444a78161212100461de8095218a18dc11482250022) (ReplayFast.packedGroup 6 0x42740408551114d017e00c8c570036011402382948097315c0258045008e006c00c821900be1ddc14ac1550aa20d1202fc04b008e017c249888d0096086462b805f008e0a542a38585209211b477b429580be012c0228047023631d42338469031a36f210cc0050431017e00280590096011402f87cf0f9501ce0ce8e9e800b1b64039800522720a5402580450ed50ab634a8110852b1aac00284db09c6001400d8019008a011c0c38153012e0c3c0ef42138312378a002c045008e0d1436c800483cf002466041339242484c22c84910cfa02b2054c0eb145a054a009c29523ae0ee487e82130d26166415693c7026601d405482ad278e04cc8eb8ff30d2616641dc90fd042601d420280132512177c33e81e6855b475c20c8ff3084a43f43498599055a0f940f98836855b475c311889a852b475c1dc90fd04261a4c2cc84bd07fe02a403a4231903e08c2112c22522790976001870b010908660dd8c5683db0d3c2808a4683a306346d041a78a620862083c10712ca126441781a8827f051c49e4107820e44544d64107864a041a09bc6a9066e1db41178287027e306412e4107820e263488c814d135e350c083898d07a61abc30693450db6204488b909b277a0c144c2832f2915041e4d781a7020e20440e881ed026e26b20f6d11907a6069c08387c1035e14a436591130cf5069e88c83d303a225fc3558499105e14144d7898507824214840948b0d220494048883d065e088c4b281530fca03d435e89ac820f1c6c4d784c32232074435781070f861b9409bc1371a85041e1e981af000e25fc57d8527130a127421086910dfa12540a18107034e0cbcaa041d1935e07b440d81d1126226b20f6c6e90d561264417911907a6001c0d789710da219ec1f891430a56141424e898503da0f04645948b01ca049441e815283a342748f5899d0d5e20bc00389710bee2014998896712ca074442a883321cd0a4e0cd81951dad0a2679181951d990a0e5c78bf90b8107560a690630ece20c2057c145063a3cd2053c6d70013029c367829309fe42044568aa713e6296459e90a10f72256c3f58009126d029e84086cf0daa0a4c0d780af0012029c19781af043a0a0c0ea891106420d0c78141d587e21d1c1d3892e814f029c0ea821d1a520a0c19083311a6202544e24283943e07be30d8a4c83ab06bc10e8f2b1e0a443c951872b1b0a0fc436e8321143d00263038b5b000e181c3538008815f420436786a7000e1b540f782931696051c057860716b600261a091dd24ee08bc0828009077e4bec8bb93730e16075419340af8cf623cc49186a70d7e02bc7958f05221e0d2c951872b1e3234cc6c282490db902be19f834106863c040048eff05de06fc0578dc9050634ac052c701014908961b68224820b041404641ef8cf21b042ff829508f612e40f7880919060ab20f7c6790d8217fc0f78288855b19e436085d707ce12ec57a42958cf21b042ff85d70a6e1e6420c91b7242602b414a9253092e0ab41f38809056703149f042ad87ba226c4a993b722ba01ac012802703ba03fc22593468547034c4a942958a6e02b433c86c10bfe07bc9d885d0852721d4151800685134eac2e841919e4a3b3c0c88dfa82fb3b7c0be8f9084073c3c79a816d02de38cc69e925326460d12071c2031e063cd492980e281af480c950869101ad079e0f384852449038e0c680e284ef03342d386cf019a1aec9ea84f3126e339c0318a59064235fa137c12f24a6043c15382ce84d30e8409586ee84cf096c6108ac484c70394901425fa372037c041909d02a9050626d814084af2d84252867a84ab13543ce41e781ae438a066c1e707a5021e04380cc84a74c141db83a90af9079e0f381e884a30ed49704243872a0f248e7879284630fb44ff83e483d32ba40f48a230672090c3678ae70da22b8c11889ca848707a492e8a2283d323140f48ac304a20f4c4e58331053e428c3678ae70cc656420f4c253122a272c1e9868906620a7c8548ae3048625e43528463021209b436781e915ce01242e68663066e0c0c2558ee715be07942d282e71dda1d4486687f908ca3b8a0f4c6cf15ce272c85183d30cc607a2129c3d31396428c11386cf15ce198c5694251848625e40a1814d0c2e2b42121c25104862b9a128cae921464cbc408909b102e1d4c18f825304aa094448a4255866e4dc456184ab03ca1a7c4e54253853a0abc8518ad1029a090c5738bdf063e470419889ca84871b3c574423193460f4c331823123564cb2118c3d303ce268c00382ed22a253e4570422d8a6e1e6434e420b952a1b4c10542298022154a105c22d1526082c54484f9046208a45084231952a2a2c1058a890a0608b427c81af066a2a4411886d122a23eb4887921f00a20d242dd82ac84632a2c0d7822d1526082c5448503152a2a449be8a77066a216400386c303ed082e1168a93046225ac19582431216082c40c88110d9a426c1288a11152a08b4549896b06560cd454880070da245445478a8d0b461a1430580f91a822db2128c29d044e29e2121ca95048628444b5822d152648e4408909b10f226fa121c33528ba47c2118c24312162a541168a93046226fc8f3958d142108c611682311525090e1168a9324ba28444df840f0463198c548422d8d9e2a52115c7b70dd21e849de852702fa44aa08bc65d0882)) (q (ReplayFast.packedGroup 6 0x25c3be82590182462a061c3431d65029602f81511dba030c03b949d014a3882061ceb300be3b740b793d51a4d030606f8c11018102f606f83d5102902960b88d2680ef41ac06f80bd1dba0d2c7648dc300ee0294768407786863ba46e188d11a4e3b7412480b9040e0a0403b8ef318ba068c77d40778e821be43a2802b1b86074c03b82691dde030c77b40a586963b2405987db067a3af44688201048a349c052828083a700fc5d2407580ea04420d8c4130d310026401800883230cc40ea4125904e074a082c1250209035e35480d682ff069ca54409b8bd6026a009c01326c105a6300829082cf059c1928aca82cf23b419689ba825b098c09641338c920852096c3130556480a08fc2b10e9d04060a38145149103fe0708edf1e6a064c80b40e185263cac0d08e92811b1c440808023132604ca026c001185e2f44026817f189901365e88343032e32e2012ca5b0db500069918809068602340b3812d1e3e06c4404811f1e2a3cfc9298e9d05c607ec69d80b9018a04d49f082750bc608dc0008f4d004a4c5c07f8029000614f42a7914107c900969298e9d004a04741a48f28804b0384012803f005630bc0b4809307420e547ab8f511e92486402640018a9a0f6c0008f5082d302e428d803f0056466c04a878f034206447a6412d8696202208fc26b018a4f8469d812d0056494c74e80c5026a4f8478f80b90aa23d3428d803f023e0e840fe87a70cfe0eb40b48f4483fb3d3478f8f57191a08241fe400180023d220b4cf4908d6090a0b3c809068606c492981fd02ce05a40c9901483fb349c0b48edc836306c45fb8a5102d234520d8ce311a7603c4047817117ed064629d8f5482cf349c69d81931b0d0596002907482c7032c3d64133854e0b3201ac60d1135009e01380348253106409940c3889a46e2056c0c50361026680b8ed7033e380a040c08f1ae5010e92993e9017500260218007001249340248081028a28cc4da81091dae05a40b381631a4638749f48ea881033cac04093231a6605bc0b88f05056638b2040c043000e0024024800307a6033405680bb00a2288404093e90186064416782cb0d2e19747a1845d255207f43b840818086001c00480491d2a02ec7958d3302e238b41648f1904920e0c45e4043808604a41758099243e443c097808119ee05941428e2c82cb06646d1816519f502b635686ab01590bae021932311620ba690f910f025e0bdc901412981f20ba4094932319ed0ba67169323050b34cc0b88f2a8253065470e81652646348a021d25300864f8406280f990e600ce0198199032a36e2019cdd1033e3a52004c0cd261a001c004803301f2057c36d40f9a4a649349f493e1018a0a141c188fe8067001c0668419261a00cc07c80c524d21eec5f282cf0ca20f8c24b4033a61a00cc07cc0cd02be002436d4033819a001c00480330ca202161a482ce806749349868803000610640198129010a02b64568c2280674c349268803054e480c0198cd3085e23fa019c003221e487c06180f9059600cc6f492a303b202b2173c33503ed0b963df87730006540432e82e8806700cc22c4137885200a2030c32917010066369801900c204dc36782e505ce28f436882eb094a29c2175ca6d04da0fc451e89bb209a226c08983ba85cf04dc8fd42e58d9e04dc03080190a0a47ec51e41ed83da28e20e2d081210a1af435f81c4826f006409b86cf0da229b209bc5150d9e01841f88019074e292a030c6d300321b3c52b40198da60064030930d14650186368801900c20fc49868337147648ac3f0881b142e1ba48a884ff2285018600c930d14710066369801907a60064368867b07e217dc3578505035e1e5c3398a5d007a181409b40198da21b4c19b801909fe14148a88a53136a018450b40198da60b9419b86870cc617dc8c2881910361b343e986e90872294c52085150782454400c8a1685cb198c66a42e181ea216a16dc15705a7140c057405980b249da168c7d30f0e17b41e78619011e09fc93d421f86c645243c3867121160f320a4c21f029229da10fd30d150d052654386cf150e2a0c542866305a617ac3438463066e1b4c0f483970fba438410f8a7f102e166c347879f0f7e15f4aa0814905a10b4e5408a86858f0b1c56e82db15b61b441698ad685b71b3c56e42d98ea61c7a16ac33903ff08e418a910b0da607fa168c1e915821bac34385050616166c2d182d085a74c342f5853315b2437c40b87bf0f3e07a456086eb0d0e141418587dd0b360b4656a857d13920dec82142c78da62b72009c38d00250b0e199925d050e10bc15fd32304cd02a629785450a9215041144005800a02a2112c00504490976002825c834f00140d34229800a08a2106c0050419008600280208023001400842bb800a302215cc005107d07de00281f682bb00140ae4291800a0a420dbc005036d0a560028bc28433001459c41bb800a10720d4c00503510586002882481f30014a5a40dd800a214a04ec00510a1025e00283c681030014a2b4075800a212a02fc005107501660028836809700143f94029800a00a2023c00500e9011600186a90d22058406e84f68033182c2d18a2b01f1001604b8019000a06ea00dc0090a310066025852f00b2006c00c8045008e017c0aa845480bf143402540598a7a012e10c804b18ae016400c809d00be) (q (ReplayFast.packedGroup 6 0x18402c809504821b3c031805d0d4e01940808245011e180c0df8123843a055c698408f80c60184367805900ba070c032810107e202541228241011e0284386873f205504061f880950bf605dc3f787830e7253fc1e78a4d0b9e2cd2047c1c3048a1a046bf8d830e7e42c2032c59b0b4a168c8758b6f23ae05ca02cc05900ca0404047812282e72d042418b2082c717b40b1408fa5ee04742d3860700c20fc42f686cf00ba1d24143927b0386023c09581638cca16942b594c50b8e1712095c61b1681048e28d806502024bdc37a84f482031b3c031805d121204040dc891a8203018c367806500c2016402e80030bda1a9c30d892f09e6486c11684ff0b4a44c43e287bf05ca12d434181c512490196030805907e2146c367806300ba001c03281010c36486c497406580ba018c03086cf0c0e019407b895d00c2186c0d7860707e2146c02e81230a5641cc37a82c682470c7414e87c70f8641f453c85c90b9e0b4207bd2b307e2146c51789692a4e41cc07b81af14c214ac33b84350f89019630386cf00c2018c9ac821d02ae07bc1f8851b0c3626440d7831d1e06481c79740598a361b3c0318a6f1296181c2da93591696016400382db13550166303950300ca03c40918059059d048e19f8b5c823b345c99a82a7068e089499f40658606018c3678a6f00ba018430385b526b22d2c503829f02962dcc2aa866500ca2cac08e812316fa16cc2cf81571c69048e303950300c61b3c2da86a726fe01661538058823b1b3c03186070b6a540c082c0fb00b1040628d8909123623ac2f3907301ee06bc0a281750a561c543e140b989e616d2059d38d085a1dda030c6cf00c62bc436b8061155e180c05c92f501660d1c0808d17267e0a9c1124101816601845578349020102ce0598061155e180c05c9359153a052c97a8aa70d4e045c99a8911023a089c19081ad02460b3c16589c50ca2075c3e887650f6e4efc105810504ba009c21141238642089c0a580f102ea1c4c84d87d1138904760308aaf0203180c0599359153a052c553806312220c840ab81af1e0502e655380070172486c54e40b9816625d403184cb05b502ce0318a1e80c3018c03086cf143d018636786d500c6017455c80b312ea0514030891101722a740ab86d7154e001c16940b980c6169c57840b3957217a402e85a500c602cc54e8af10b4e1aec27989110286089c19089c50d121f44172876081671b5c0a584cb1572018c02e8aa715e202cc10589c502ae0cc40d78503014e3d041a18f0e81674efc8d184b4815f06bc5724061853a22cc113831b2ac5017605781070dae0f4c367805d00c20cbc19f83410166532c5398abd0e8e253c30380bd052a01f493d40b3815e4974083406180ba02bc08381010dae1b54367925d07a6532c05984ff0a0a486c5398abd165e2c04210801314161b9c198894f29922ddc1bb85b306c6018481b40b3a996050c33d83d314e62af41f891430f8e1f0c38a80b3129e181c44e94c916022ddc117821e81670c8482f405d80ba051436780af13f2041a02ec6cf0dae0f4c080826103ce02bc08386a7025608140b186bf09b201741a082870206524c0bc80ba80bb02bc08381010dae1b3c0f3812b02c61afc1e981af1e06098410280030d4e3bfc02e833f02b602ec9918d2b16b609244a7405d825602bc08386d707a606bc77f8f01040e1b3c080826103ce08140b184d90d7e1a9c02e8241017203c4a118e8d007e047417c875b24f6081c0d7808f264605cc6e4871901661f34293852911a609a205cc1f11c4a4c8c0918dc90166230202ecf011e06041c05c82cb00ba07c205cd42310da3a34695811d0171058e97b848882571b3c36b83d3020209840f380af020e1b541a58343243e0d24135812b25ee4bd429b85d7057a1c42095d10f0e56088433d83d304b23cbc78d8f271e9604ac05c8d372646058c21e40b98172092446041018dae0f4c140806302ae04040d786d50cf613d429b8f0d0696443c90f872b0b7a3232140c6cf0dae0f4c39d806302ae040436a801b04d719ec1e98203221e1cac7a7825987e22af2057c6d50cf61b5c1e986cf055e001c05780630202055c39d82591e6a0c7430d8a1a815f018c3678a730dae0f4c36a86cf015e06bc1578007063a09ac90d93e711b239d2135c67b07a61414597908509e62af49f388d907e238f49038e6e815f1b5c36782af000e0f4c13080af14e509862828ba884b31b5c157800707a61b3c03181570e7602bc0318a4884871064009422b8b662f342288536841303ac10442178456206a10ac61d0121011e17e82fb008d082606f80ab042e0b3a100c3dd10d5073e06581ce83cf13cc0f3947280430444010825c824b0b3c39a871101d617f40924033806606840d1819b1b5907f60d181a11b8507ee6ec819f1d39075681e819f1c19074e29d915c836f091c6944151845e09842ea8266829f353c1f640c381521b6a03dd4b1148636740c4807a81834e1c58940a5a10a06da04bc1a702bd01de91d800680bf025c9918d271dba017c0b88e2080bf017c04b93231a4e3b7403b816f1d65025e04b80c124f20292060c0970696061a04bc0a5012e24a40614097812e017c1a18f651d6601a496b80c0812f025c39a833d12523aca04bc3431d66030402f92d7012e4bba060c9351db9025e19f805f029e) (ReplayFast.packedGroup 6 0x8ec012418593a60bc40c241d583aa3ba20fdc1fb1bb2066c70641fb8346066479f404f99ba013c0fd421984323c346f581991f590866662829682d3493c89e81d9267e16c41b6823502d208620a8c15126461db2117c22509d1072604e81c8845b183406140819fca02045aa8d788393001c36441c38a2a1e6c4fa4149815253c203bc1c90292070c597809d00ee44020e4c3330291070e3698b2e829328ec10589db038617dc192852510f104068d4903b234d027632895308063287c116810114364c34105803114261b4404e8a188063286c986820b094a141428d8515078226cc0848031177e44240d78ef900a20722018d30d041604040a48031237d08b63698a148427140c5b1419f833e084a033c15700ce037c39a417da4a6061a09bc0cf02fa3cd2012c6ab026e0972009c0130049030e00980c28457004c57741678026059a022c013008908960098bec8443004c12b403d802600f210fc01304f908760098c00842f004c2ad4205802618ea0f9c01311e907be00988fe82ff004c0bf41e7802624fa0f1c0131351075e009894c838b004c55d41c380262cb20e0c01314e106fe0098b608373004c51e4195802613da0bcc013169905de0098a4a82e7004c586416f802626520b1c01314ad052e0098a088287004c594412b80262e22091c01314d904760098b488237004c4c74105802613f2081c01312e504060098a1c81f3004c4a440f78026182207ac01309f103c6155802881c72f2c1708b7881b30edc06c40d58026240a018c461102e1e7c01840b9a2121fdc4db40a79bfe210c08d40a19bd6029c050948d02da05bc6d4891f19fd028692980a0814f37ac22a8dd924a63432026c8270099029600084548143199c60b409f81e202a4094409d8a0a198c34384a5042e438204ac095013a35ac1228d5a813b092c1248fb6812b3f247f282471af1023e49d8d60811b006450a40738a0a140c585406587820272031c765021214140a281af0e41002e005859280c3001c0d78f9080970ecc3f3401d8046007407a804a80bb06843fd405b8152421202cc6b50d6e18bc31885c305320c2202bd0050d8e3ffa02ac05701f201cc6ed404f832a06646e1401f8c5631ec17a8d768037004c36d401583e600a2009c6d7002a1b3c8e380150d9e09dc59e80cd00c6296400d80610c1a004c49b805500b6182c58d824316bd004e031801504ee055c367821d019a19e452c801b003e181c3cc80e304060c7445589970832540c08e8013090216cc08288ba8037005436780630dae006c066401f802a1b3c03186d7019a007c00dc27702ae006a00fc063002a1b5c066921b02ae1b5c00a86cf00c60d0c00440158daa0184367806300b2025400a8a6f0642007c35f804f0246005400f80630d9e02e2027c2410d4e06fa00fc05900c61b3c00a8a6f0642090428d801f254602849ea870d1e6634440a58581210a2d2a00fc05900c61b3c00a8a6f064253ac030401580c2016404a82410a361b3c02e83f100ca058c00a801f11361c340278ba31b2e129429b8b20809f01641208061012a0fc40328015003e1c34031908502ae42143678063043a34ea00fcd911fa6028404f806b003e14dc0ee401580ba01841f88059012a01940b182410a361b3c03186bf0d7a023444d870d002a13d4128808f009e35f41908a61145e28fc4f687850fe20f34ab88ca4811f0fc42fd90810a220b5c0a1808f145e1c9450b408f812a0c841138d7d1b0241ec28f94dc802b1afc031935902ae023c20c86bf26b2005403086cf011a017402c8063014e004c05285a30c1e2d1402a8a16814b106403086cf014e004c35f935900b20904386851b11361af404a8063043a457469f81f1076e08aa047c6bf26b20164120808d0e1a146c030889b00ba0fc404a806502c61b3c03181731746023c05280d52162034c0e084a5147e2c3c190814b1a6103566c1919108a2293a052c6bf26b2018c0ab408f80ba018436786bf26b20fc402c809500ca058c0b98241011a1c3428d80630b3646441d784510e562eb200ac0590482023438680610d9e1afc02e83f1012a01940b1851b00c6005404793590202166c2d180a523ae05cc1b791910546249a052cb4503c6285a047c05904821c3428d806111361b3c04a85fb00c6017427a8251011e41cc0278a2f2102144419082270286360428f824c811f35f46b78d13069605b46a8401580b20904046870d0a36018444d86cf0d7e01741f8809500ca058c0318015011e13d496e848b2102013c0e0408fa6b21144080859b232204aa046c6bf00b20904353808d037e01841f88059012a1b3c0318d7b064207ba046c6bd0d7e019403083f100b202542fd82410a361b3c031805d09e605dc6bd8d5f064228bc07b90730e4a363c50b841f160a1a4c16091bb04ca2732032c06107e2016404a82410a361b3c031805d0386019404780a509e605dc0468d7b1ada0c841a58a2f139a30cc8398bb31b1d023627986bf00c2025412086cf00c601741e0889b04a202346b78d6920e60c84517408d91361a9c1a380d5260a040c14590eb0752023400383ec814b05e46c88d7109820d2c05241798e1a524c7fc408f838601841f88059048a023a0bbd2a327aa1c3443688de811f018402c80950482146c0d7808f25461c347c5408f8d02481c6a440658386)))) (q (q (ReplayFast.packedGroup 6 0x27ac14e8938811b0234051c9970cde296414e88032af9002e051800a8037183400d40179152005a09dc169002d036630680d880971834025401f803e005a098c215002d04ae306814e824b049400b4097812e005a094c60d0461048e3068252823b0a3c00b411582be005a088c6b1002d0436a3780168217077c00b4109a39a005a083c161002d03e6aae801681ef2c8c00b40f3822a005a078cec5002d03b663d801681b7183499440bb8c1a16ea057c623002d028e30e80168143180400b409f8bfa005a04ec6d1002d026e36c801680ff183407b40798cc619bc083401b80ce006a03ac2a901e101c628a806d878208ba033c33500da0d1c0ff8335013a442c926807500cd01b603883350da6442c11b83490da601b439a800680e30cd404e86c900e21ab41a6815b0c9204c2038c071013a1b2405d86d3030e05fc084800680e31b4c04e86c9046e027428a929b01da0444003406da0d604248dc400b8ca2002a031c5070361017e10d821080b31ab4161403b8342067a00ec6ab003900661a18182802f018c265801700be006457e806d1022445c09f8b2b0076143c25b805900e206b40c68011045202840949253040101c600b801915fa017c0368811222e018c09f8b2b007612dc287814710361c5c04f817480b3006402f806d1022445c8ec80628077018c02f801900da204488b81470996084c8508ab88033017c01d80190cf64a4c408911706021f2419a86d3013a018c0a384cf081204440e4401980e2016400c803080e3018c02f806d14de204488b909b12460c1a02cc063029a017c01d80591022445c84d893d060a0df419786d329162c5202fc03b064a018c038850300be1ef4537405f80c6141c281807924ba017a03cc6d3015d01c6038803b065a0cac00b80791296245c08481e280f301e416a89aa80f3018c0a3803b23ce093c5b99211157101c603181470996055c53780711022445c09f8a390da61a4428b80a314a501c601d803102764612036c03b100a2ae2031c07101b600ec031867b0cc601e486f881b0dd2204484d806d11e621e41a78439147101e6085807100c600ec33d866311e601fc529407180da0c041a7807100f200ec031867b0cc6437c40d86e901b610e45954079966601b2038c06d02162ccc5b14063807617dc06d820b021601e4479807100c600c2038c03b0bee042c03c80db0416141404d890f0cf6198c479824f12de159407c880a80db042c00d807102162cdc06d8b090cf623cc01d866300da03cc40b87bf0aca262c0848a47021a103c495410d8cf600ec0858b370cc6036c58488f300da03cc40b87bf00e215944c58109148e1d4c25581e50d3d042604e82e680db00ec0388109148e027419a81f700d9042e086909d00e3005c03886d315f901c601d801703d2036c56488f300e228a4031c33100c501c600b80db159207a433d850500e2206c07cc6e90871018e031887881b7036c93880f91695036e07c8a4701b60426192803a81b703e40798811213603e452380db007501c600b803b247247ac956897d00e22bb207cc75d00b6006a079c03b100a2a6203cc627007501262828438802f012428d8017003501b6195898a80bf492c01d40178cf6156402f86910ad2005c024851b20e60de4523405f802e012402f855903d9017e00b88f300921a240798a39021206bc1f9401791e600ec02483352916090c27f8b3300be2c2492e80171305017e024851b20e610ac19a948b083e090c03c810901f23bda024c11d0216048c595887700da04ac4798049021202a402f412b9356048c595840b007619ec250820f157101b60918b2b007629bc03688f2824721dc02d811d02172d2c08e842b0b6a1034479811d0076496c0a3925d13560cac14d810b0b5a16fc33a411d8da621da057d30d1629028e1ba80ae807704ac986814302561b4c0df85050146048c01d867a81f3262488494a6814704ac36981bf0286028c28a811d0826088436f40a3a21604aa01dc8f3053e050c252816b025604740a281090d1a00ec23a837b031603e4113871d01461dda0c5c33102121db425580a303ca06ac16c869e8077141419881090f3a1e8c83e87230eaa00ec41881ab0d3e088c07c80a303ca2fba0b5c3310a0a104c3d5814d04a905960b581651c0e062c80b416b9f0e37840d18f9082cb063caaf4039867600e40b581d082bb20249f3800c8233013c09781b5018a0d0c08281fb207a384c0cb8f5481870004579404f820a000402740c1868603fa049d32303e2046404980a901ea0f0411240938232024c04180df28e20b740a9801109be137406083db043e0d6c0b240c18232024c0ae80c30182020c16e84df01be054c0a0834d216a52b4228820d0375030e04180df05ba137c0a988a304861884061415d8106037c0a9830d20e9046604993231012020c06f8c2b02ca054a049c2b304be15240004041a6462de405480c30126010426f80f481274c8c5bc808301860a3c0498c2109be05741024093a6462de406180930e6a08cc10240938106532c14a811504090106147834d26462e34493808304e60ccc1388d55231e08540ef804102322e140498d068283020c06f81412216054a010c15d058a0082106c029041a0e241ac82ac84870274364423b817645fc0c3421384262d2a11bc09d0d9249340034235846e) (ReplayFast.packedGroup 6 0x540419387069a08e413a907503524e2c155800a802b00b4006910d069a46a400a402d803249740068039011d006600d800d81524434006807104fe0d2c143828d00a653640404015800e00ea006d25d065e019c3568015023a0d2c14390752242192432e805d005a017c92384db16aa01ac0ae8075001a04e422b836d00fe072c00c405f802a047403380d5005a448483a82ab065e4e1c29c805f25360aea02fc02d24ba0054143805d0696019c1f18019840a0062016c32f002a448483a834b005a01d408e8067045a30aa02ec015023a019c02e80d4805b01f4041802c80bb00549298287069602a4006404180ba16aa00ac239065e41d489082ab00f6005402d80a902aa01f4041802d0082018200ac07b20ea0aac328832f270e448492e82390d5a02340148155078a023c1a6807900be04040778014811f448483a82ab0d5a08e49c3808d02aa00a41e2865100ce010490f910f01aa005613a810b07ca0ae400a408d810609e203dc32f017e01c683a82ab224208e40388278805b00ec929802c80f3019c02d80d480e70c3c0fc407180b64a6a035c00d1eca202202dc6d30a1a016c05c809b029208b4841865d085201ac83a923c80d714349c6855117a5018e77281891f31015e7668f230512064c02b401182ae0042018c03100ce055c28b80228063018c2f5806700ee1b4c1e9806b0c3604fc3db881b266200c2035c06714921b4c1e9807300c617ac0d783250ce60fc454d4063838a05e40a5806703820cc4369930d07a601dc0c880631a16075a027d4af12c206240c68cf0807700ec03c403382e60c945184023809e01ac011803301520002035c011009e01ac096800e80d70044034c34904dd013e1a180118046013c00880930431013e04980230a820862011c06d01ea013c011925302b24c8c10c4023809e008c1a1812c8047013c0348119025e0ba490f800f0696044c087802301ce4dfc0fa827b067a09ba034c06d009b03d40264065800645745f380fd01ea116a027c065009e4484007806d06860d2401980c505662f9416780f5223501960498344807701c401d8db9031a3aa202ac07b001e031403481130066034c068806b0a3209ec9cf808d00c900ce0198054811b146426c81e107ce04840fa8591071208d203dc0690226031462480d3047a2bcc18983150c92194432e82ab0bc608fc058802907ce0d4c099810480f3028c471404184c640ec9014015a1660e2400a4019990a0102007c0190686003a030c1d503fa384c0ce8efa801f0064081801906960184413800f042e0afc007821700320d2c93c402fa2a2522c059400f80320184131806102ae0f0400c834b299600bc054910f001e02748a8948b071e036c1f2400f80320d24030834b005e02a490f8b13104e003c83580992646099c0ed8095023e23aa007c01900c20d2c01780a9243e055c1e08b13104e55a446d808f02a6076c0078079034234840db8eba80f3006490f834b00c22c4c0468d28805f055c1e084e5085248f446a8152803300640308079003e085c143802f00c2006403c801f02a2085a017c061003200bc0ab807b069a42d406080d5045a420a03dc061003201e400f8287042d01e603c806102ae136c03d8287001901ee00c806102ae136c06f923d02f901e6030815709b600641a690b51b4e0694991823a805f00e40174041a6f63a9a017c09d0032018410e801f82ca48f4531932301be00ba00cc01f003100e604d8006803f01840ab84e109b6420c0034019868201840ab88270032069499188b9042e2f4c26f87ed01d20ada00cc01906820184a658b1302ae209c020801f017a2de445380af09be02a401c8db30e5e01ec0448005024e1b1406a403996f202a419f834104b6085c01c8079035e351419b88ea80830184413923d01be0cfc19b8040817b0d040308157003e2de426f83e880f301e40b7407b84b624cc9e1401f80c22c4c9c98f65117201bc10b95550179006600c83370439006600f8061003248f499180df16f202a401ac33701a9006600f806111724e4c0d2801900c22c4c45c93930182055c07280dd0a8a00d4855401f86820184413807b2726298c8c781a52352022c04488a70216042404d809d042e007c97f80390a3a265a03dc34100c2055c41380cf042e028405e80e100f605c40b694af0fda4e32070c0a1039a03b2067c827117248f419f809d01be0102060c157104e191c32784dd01c5028e2db8d0480e300ec0c781a31b5d018606080e100e204dc9c98061019e028c99181bc81c313fc03040cf818207c4060939300e2033c030c0c100e201849c98137030a4c8c070880880c303040388bcb015201840608147028a001c10140e18152001a060c343020601c40608f35202e03fc0cb93930236381a060c071018206640d183431e550306081807101c204bc06040e180e205346e780c526460d0c0da80e101524e4c5fb414d80e2066c1a180e11c064e4c9918cd282374c8c6ae41038a7a001a038c071013a0872038c14d020601c410e4103829a079c08d861b02050536369821c823705344af811a829b0cac18e8176820700c4192831d0205051e03c8162828702a45e540a3819e30a49c9932303e1023612081c703b607aa03cc3d300f2001c04680a3261a079c350833722a2027426688171022426cac5895713aa)) (q (ReplayFast.packedGroup 5 0x3b6c0c99012803b0354033800f00060004008801d291600141a580d700a2008c0e18349006e00942528a21173a0f741f182b326460b3c16581331552076402582b4804b03540088067000a070ca4580010066186c105401d81aa004400e800580ce532c0ab80050a2a00ba00ec02301aa019c000801d064a0cb439b881b0dd2012428b88fa803b035400e851501aa019c0b3800102ee522c2bd81b8803b03540088067001e000c06b8167028a0cc41908e950a2e07ca00dc42f00790016006800f01060314159800524d20b3a008c0d50022001c001802b0d52019c8bf86c7003607c49918087009e056c1a6401ba2fe494c02783dd1676007407a40118036008c06a801113720cdc3489109009d004606a89b90d1e194419b80250056298c041800f0022532c589923d028200749af802d0192000c14a8209015603649c5804703ba32cc2bc40258056035404186a9001e0044a658b1302820a1c26e8025052a017c347938b217500ae021802b16f2037c92980d500ce055c91e851517a500ae02188272646035403383d5034a00ac3618bd28087008c06a880917961b1c9918042809f08ec01d4037832a030a015c00f0006038a014c0230027016c0ab4009801e0abc06a8001023a04540d7834d004601cc41394cb16260f5406f923d24a600a40278b93016a2f4c045802b0ae204c40304001801e0024034804d0012000406680d5022a04740118011162603948c78a630836037401b80890262042c0784009809a0004066800f0012004c01181572996106c1a180d5067e047401080cf07aa03ec08381ee8027002400080d506860452004c00107a6018c1a580d5021a07bc03692a30012004a036c34917ce02bc4018df48027200c04a8936801303541a5921f002600241a580cd001e04ec2ba81ef1006424c553401381aa003c00180ed001203e42bb801280130774589800880c700040318023007648f499180df100617d2031c0d5022900b659d828300c6055c991923d01be31fc26d8d00800300040164063816e018a016c023261a003c06681570836442404e94cb0d5200b41e0938d016600bc3f6812b0d1e048c19f88b9004227640f74001a61a1aa400780030a2a03d445681570002376436386c31e7e2bcc0c0891c80d71b1c5eb404d8d560132030c0a7111d0086010807d010625b202fc33f00410176199800a808b0d2414a401d80ce0fbc28a938d005a0f04007810500da000c272923d0c9e0072016c3c10a2a027403382a10836322c007923d000603ac02290ad04da04a4403400d8686002e00680670016035408e400ba4ba002a00ac1150075002e0168019221a) (q (ReplayFast.packedGroup 4 0x1c42009c007000a0134048400d8002047400680cb25320d0c00081108017008c0008038800f004c0118007001600340bd800300020d2404e8735002e00661158bf6802f004c0118007000600341a480010686002c08e921f0e22005c0da81d3018a03dc588827a802f00341a480030026008c003800b243e041407a82cf0ca20b2c09e8133004e08d2009c013001b000404d8010801717842f1800101e5000e00580a900160004011809700160d0c9f08001013a015401180ad001a04d4245834b009a041400b800b08a2003c07d80030046303406382a5251e09ea009c53d0045004600081150045002e92980a50686030a002c09b000300040058011000a0004054925301490046008805d02ad004602d8000800b0004002800b8a7a0d0c00c8028800b002c00080130016001400080a900b2014c5bc400b82860002002c001036600040548b79000202a40658bcb000a002c02c830d1fcd00160098001806a001400880d5291601dc03380010a0a0d2c90f910f001e0d2400e86510d861a3c16780bb05662d9c00d8c9a803b001406a954100610016008801d06960d2406a8067001e000c15780012916001406b80510046070c02b8037004a129425680c3022e019403583f7138e3c5c7498207007e00ac16f8f2a805720e444340259e62) (ReplayFast.packedGroup 3 0x1740008003013a0012001c00300020474003808901062f6a003c0032996003c0a980df00890016002805d000e002c19f800880170174001800701be48f4929800500020052003c0050002045402e80070016003c001882701820cfc0104007800601740ab800b104e00ec991800709be0004079822b003d002e001805d231e0224855806f034a46a4007800102120492003c04122d9000e000809b00060044000800b0142001c0e7810880071ab400786570022000c042400b8002027401180010016069c00b809f0026136407a400b801a001c00592510006006200bc003001a07c4005921f0692)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32554 : (runProg 6 (evenMask 217) (s32554,get4 s32554 0) p32554).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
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
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6609 := (m.poolC false [33, 43] [48] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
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
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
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
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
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
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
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
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h46 h63 h64 h78 h79 h87 h91 h94 h96 h102 h103 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u23 := (R u87 Z1129 87)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u117 (R u103 (R u87 Z2848 87) 103) 117)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s32554 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3858,(R Z7691 u94 94),(R u1 Z5 1)⟩,⟨(R u4 Z982 4),(R (R Z5502 u63 63) u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u103 Z2062 103),(R Z6193 u94 94),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u117 Z2783 117),Z6990,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z208 65),Z4602,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R (R Z1203 u23 23) u32 32),(R Z5668 u102 102),(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨Z2223,Z6470,Z2223,Z2223⟩,⟨(R u121 Z2982 121),Z7158,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z488 u78 78),Z5109,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1447,(R (R Z5787 u63 63) u124 124),Z1447,Z1447⟩,⟨Z2402,Z6728,Z2402,Z2402⟩,⟨Z3388,Z7296,Z3388,Z3388⟩⟩,⟨⟨(R u15 Z708 15),(R Z5381 u63 63),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1789,(R (R Z5867 u63 63) u124 124),Z1789,Z1789⟩,⟨Z2613,(R Z6845 u94 94),Z2613,Z2613⟩,⟨Z3671,Z7439,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4150,(R Z7746 u94 94),(R u65 Z30 65)⟩,⟨Z1018,Z5542,Z1018,Z1018⟩,⟨(R u121 Z2121 121),(R Z6254 u94 94),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u128 Z2900 128),(R Z7049 u46 46),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),(R Z4670 u63 63),(R (R Z280 u78 78) u102 102),(R (R Z280 u78 78) u102 102)⟩,⟨(R u57 Z1250 57),(R Z5688 u102 102),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2245,(R Z6542 u94 94),Z2245,Z2245⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7186,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z5162 u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u14 Z1508 14),(R Z5806 u63 63),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2463,(R Z6754 u94 94),Z2463,Z2463⟩,⟨Z3465,Z7340,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z724 15),Z5408,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u4 Z1836 4),Z5994,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2669,(R Z6891 u94 94),Z2669,Z2669⟩,⟨Z3722,Z7459,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4358 u91 91) u124 124),Z7806,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1076,Z5559,Z1076,Z1076⟩,⟨Z2169,Z6318,Z2169,Z2169⟩,⟨(R u121 Z2930 121),Z7076,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4706 u63 63),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1322,Z5753,Z1322,Z1322⟩,⟨Z2290,Z6606,Z2290,Z2290⟩,⟨(R Z3209 u94 94),Z7220,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z595,(R Z5182 u63 63),Z595,Z595⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5827 u63 63),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u128 Z2492 128),Z6779,(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3546,Z7367,Z3546,Z3546⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5450 u91 91) u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6054,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u53 Z2724 53),Z6912,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3758,(R Z7512 u94 94),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4510 u63 63) u102 102),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1126 u94 94),(R Z5576 u63 63),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2188,Z6382,Z2188,Z2188⟩,⟨Z2946,Z7120,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z421 65),(R Z5076 u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1349,Z5769,Z1349,Z1349⟩,⟨Z2334,(R Z6674 u46 46),Z2334,Z2334⟩,⟨Z3323,(R Z7255 u94 94),Z3323,Z3323⟩⟩,⟨⟨(R u14 Z654 14),Z5333,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1726,Z5848,Z1726,Z1726⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6801,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3593,Z7402,Z3593,Z3593⟩⟩,⟨⟨Z915,(R Z5481 u91 91),Z915,Z915⟩,⟨(R u103 Z2018 103),Z6122,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u117 Z2750 117),(R Z6936 u94 94),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3789,(R Z7633 u94 94),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3862,(R Z7723 u46 46),(R u1 Z14 1)⟩,⟨(R u4 Z989 4),(R (R Z5506 u91 91) u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2083,Z6210,Z2083,Z2083⟩,⟨(R Z2805 u102 102),Z7003,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4612 u124 124),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u87 Z1212 87),(R Z5672 u102 102),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2228,Z6482,Z2228,Z2228⟩,⟨(R u57 Z3003 57),(R Z7167 u46 46),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u15 Z512 15),(R Z5114 u63 63),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1472,Z5792,Z1472,Z1472⟩,⟨(R (R Z2422 u39 39) u63 63),Z6737,(R (R Z2422 u39 39) u63 63),(R (R Z2422 u39 39) u63 63)⟩,⟨Z3417,Z7301,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z712 15),Z5390,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u103 Z1803 103),(R Z5871 u63 63),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2637,Z6853,Z2637,Z2637⟩,⟨Z3677,(R Z7445 u94 94),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4188 u63 63),(R Z7756 u94 94),(R u65 Z34 65)⟩,⟨(R u53 Z1033 53),Z5547,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u121 Z2128 121),Z6270,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u128 Z2905 128),Z7057,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u103 (R u87 Z317 87) 103),Z4674,(R u103 (R u87 Z317 87) 103),(R u103 (R u87 Z317 87) 103)⟩,⟨(R u121 Z1279 121),(R Z5693 u102 102),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2256,(R (R Z6554 u46 46) u94 94),Z2256,Z2256⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7193,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z564 4),Z5166,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1518,Z5812,Z1518,Z1518⟩,⟨(R (R Z2478 u46 46) u64 64),Z6761,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3491,(R Z7349 u46 46),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z729 15),Z5413,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u68 Z1851 68),Z6009,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2681,(R Z6897 u46 46),Z2681,Z2681⟩,⟨Z3729,(R Z7479 u46 46),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4382,(R Z7823 u46 46),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1090,(R Z5563 u124 124),Z1090,Z1090⟩,⟨Z2175,(R Z6333 u46 46),Z2175,Z2175⟩,⟨(R u121 Z2934 121),Z7080,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4717 u63 63),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1334,Z5757,Z1334,Z1334⟩,⟨(R Z2294 u124 124),Z6618,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R Z3263 u119 119),(R Z7234 u46 46),(R Z3263 u119 119),(R Z3263 u119 119)⟩⟩,⟨⟨(R u14 Z607 14),Z5188,(R u14 Z607 14),(R u14 Z607 14)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z5833,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u128 Z2496 128),(R Z6783 u94 94),(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3564,(R Z7379 u46 46),Z3564,Z3564⟩⟩,⟨⟨Z887,(R Z5465 u91 91),Z887,Z887⟩,⟨Z1937,Z6074,Z1937,Z1937⟩,⟨(R u53 Z2729 53),Z6917,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3762,(R Z7522 u94 94),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4563,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u87 Z1160 87),(R Z5580 u63 63),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2196,Z6402,Z2196,Z2196⟩,⟨(R u57 Z2950 57),Z7125,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z428 65),Z5086,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1394,(R Z5773 u63 63),Z1394,Z1394⟩,⟨Z2345,(R Z6690 u46 46),Z2345,Z2345⟩,⟨Z3337,(R Z7261 u46 46),Z3337,Z3337⟩⟩,⟨⟨(R u14 Z660 14),(R Z5339 u63 63),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1736,(R Z5852 u63 63),Z1736,Z1736⟩,⟨Z2581,(R Z6819 u94 94),Z2581,Z2581⟩,⟨Z3613,Z7414,Z3613,Z3613⟩⟩,⟨⟨Z932,(R (R Z5487 u63 63) u91 91),Z932,Z932⟩,⟨(R (R u103 Z2027 103) u119 119),Z6142,(R (R u103 Z2027 103) u119 119),(R (R u103 Z2027 103) u119 119)⟩,⟨(R u53 Z2754 53),Z6941,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3806,(R Z7645 u94 94),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3873,(R Z7735 u94 94),(R u1 Z18 1)⟩,⟨(R u68 Z1004 68),(R Z5523 u102 102),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u57 Z2093 57),(R Z6220 u46 46),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2869,Z7028,Z2869,Z2869⟩⟩,⟨⟨(R u14 Z242 14),Z4629,(R u14 Z242 14),(R u14 Z242 14)⟩,⟨Z1221,(R (R Z5677 u102 102) u124 124),Z1221,Z1221⟩,⟨Z2236,Z6506,Z2236,Z2236⟩,⟨(R u121 Z3037 121),Z7177,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z5137 u63 63) u102 102),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1495 u94 94),Z5796,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u103 Z2438 103),Z6742,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3430,Z7305,Z3430,Z3430⟩⟩,⟨⟨(R u15 Z716 15),(R Z5396 u63 63),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1818,Z5962,Z1818,Z1818⟩,⟨Z2659,(R Z6870 u46 46),Z2659,Z2659⟩,⟨Z3692,(R Z7450 u94 94),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4309 u63 63),(R (R Z7763 u46 46) u94 94),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1056 117),Z5551,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2151,Z6282,Z2151,Z2151⟩,⟨(R u57 Z2918 57),(R Z7064 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4690 u63 63),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1299,(R Z5698 u102 102),Z1299,Z1299⟩,⟨Z2266,Z6578,Z2266,Z2266⟩,⟨(R (R Z3179 u46 46) u64 64),Z7197,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z580 68),Z5172,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u15 Z1565 15),(R Z5816 u63 63),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2484,(R Z6769 u94 94),Z2484,Z2484⟩,⟨Z3498,(R Z7357 u94 94),Z3498,Z3498⟩⟩,⟨⟨(R u14 Z773 14),(R Z5417 u63 63),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨(R u68 Z1859 68),Z6018,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2704,Z6904,Z2704,Z2704⟩,⟨Z3735,Z7486,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4410 u124 124),(R Z7837 u46 46),(R u4 Z154 4)⟩,⟨Z1105,Z5567,Z1105,Z1105⟩,⟨Z2180,Z6342,Z2180,Z2180⟩,⟨(R u121 Z2938 121),Z7089,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4722 u124 124),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1338,Z5761,Z1338,Z1338⟩,⟨(R Z2319 u46 46),Z6642,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u128 (R u96 Z3299 96) 128),(R Z7244 u46 46),(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨Z645,(R Z5192 u63 63),Z645,Z645⟩,⟨(R u1 Z1663 1),(R Z5837 u63 63),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u128 Z2500 128),Z6788,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3574,(R Z7388 u46 46),Z3574,Z3574⟩⟩,⟨⟨Z897,(R Z5471 u91 91),Z897,Z897⟩,⟨(R Z1949 u46 46),(R Z6088 u46 46),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2736 53),Z6923,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3776,(R Z7528 u94 94),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4582,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u87 Z1169 87),(R Z5584 u124 124),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2212,Z6426,Z2212,Z2212⟩,⟨(R u57 Z2954 57),(R Z7132 u94 94),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z440,(R Z5096 u91 91),Z440,Z440⟩,⟨Z1404,Z5777,Z1404,Z1404⟩,⟨Z2377,Z6714,Z2377,Z2377⟩,⟨Z3353,(R Z7274 u46 46),Z3353,Z3353⟩⟩,⟨⟨(R u14 Z669 14),(R (R Z5360 u102 102) u124 124),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R Z1760 u102 102),Z5858,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2600,(R Z6825 u46 46),Z2600,Z2600⟩,⟨Z3637,Z7426,Z3637,Z3637⟩⟩,⟨⟨(R Z942 u23 23),(R Z5492 u91 91),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z2044,(R Z6154 u46 46),Z2044,Z2044⟩,⟨(R u53 Z2758 53),Z6952,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3828,(R Z7649 u94 94),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3877,(R Z7739 u94 94),(R u65 Z24 65)⟩,⟨(R u68 Z1012 68),(R Z5528 u102 102),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u121 Z2112 121),Z6238,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2883 u64 64),Z7042,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z257,Z4653,Z257,Z257⟩,⟨Z1235,(R Z5683 u102 102),Z1235,Z1235⟩,⟨Z2240,Z6522,Z2240,Z2240⟩,⟨(R Z3073 u64 64),Z7182,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),(R Z5154 u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1499,Z5800,Z1499,Z1499⟩,⟨(R Z2450 u79 79),Z6746,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3458,Z7334,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z720 15),Z5403,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u4 Z1828 4),Z5978,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2665 u119 119),(R Z6878 u46 46),(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z3713,Z7455,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4333 u91 91),Z7784,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z5555,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R Z2162 u46 46),Z6302,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2926 57),Z7070,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4697 u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1310,(R (R Z5704 u63 63) u102 102),Z1310,Z1310⟩,⟨Z2270,(R Z6588 u46 46),Z2270,Z2270⟩,⟨(R Z3183 u46 46),Z7202,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u68 Z587 68),Z5178,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u87 Z1594 87),(R Z5820 u124 124),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R u128 Z2488 128),Z6774,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3528,Z7362,Z3528,Z3528⟩⟩,⟨⟨(R u65 Z840 65),(R Z5427 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1864 68),Z6038,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2716 u124 124),Z6908,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3741,Z7507,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4480 u102 102),(R Z7849 u46 46),(R u68 Z160 68)⟩,⟨Z1121,(R Z5571 u63 63),Z1121,Z1121⟩,⟨Z2184,(R Z6362 u94 94),Z2184,Z2184⟩,⟨(R u121 Z2942 121),Z7112,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z387,(R Z4729 u63 63),Z387,Z387⟩,⟨Z1343,(R Z5765 u124 124),Z1343,Z1343⟩,⟨Z2323,(R Z6658 u46 46),Z2323,Z2323⟩,⟨(R u128 (R u96 Z3310 96) 128),(R Z7251 u94 94),(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z5323 u91 91),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u65 Z1700 65),(R Z5842 u63 63),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6796 u94 94),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3585,Z7395,Z3585,Z3585⟩⟩,⟨⟨Z908,(R Z5477 u91 91),Z908,Z908⟩,⟨(R u103 Z2008 103),Z6106,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2741 117),(R Z6928 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3783,Z7576,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z187 1),Z4593,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨(R (R u87 Z1179 87) u119 119),(R Z5664 u102 102),(R (R u87 Z1179 87) u119 119),(R (R u87 Z1179 87) u119 119)⟩,⟨Z2216,(R Z6454 u94 94),Z2216,Z2216⟩,⟨(R u121 Z2978 121),Z7139,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z464,(R Z5103 u102 102),Z464,Z464⟩,⟨(R Z1420 u32 32),(R Z5782 u63 63),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R Z2398 u78 78) u102 102),(R Z6721 u94 94),(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨Z3373,Z7284,Z3373,Z3373⟩⟩,⟨⟨(R (R u14 Z677 14) u46 46),Z5375,(R (R u14 Z677 14) u46 46),(R (R u14 Z677 14) u46 46)⟩,⟨(R Z1764 u102 102),(R Z5862 u63 63),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2607,(R Z6839 u94 94),Z2607,Z2607⟩,⟨Z3645,Z7431,Z3645,Z3645⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z5496 u91 91) u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z2052 u39 39),Z6174,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u53 Z2762 53),(R Z6982 u94 94),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3835,(R Z7674 u46 46),Z3835,Z3835⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3859,(R (R Z7693 u46 46) u94 94),(R u1 Z7 1)⟩,⟨(R u4 Z984 4),(R (R Z5503 u91 91) u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u103 Z2065 103),(R Z6194 u94 94),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u117 Z2784 117),(R Z6992 u94 94),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z212 65),Z4604,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R (R Z1207 u23 23) u32 32),(R (R Z5669 u102 102) u124 124),(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨Z2224,Z6473,Z2224,Z2224⟩,⟨Z2999,(R Z7159 u46 46),Z2999,Z2999⟩⟩,⟨⟨(R Z491 u78 78),Z5111,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1469,(R Z5788 u63 63),Z1469,Z1469⟩,⟨(R u15 Z2405 15),Z6732,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3412,(R Z7297 u94 94),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z709 15),Z5386,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R Z1790 u39 39),(R Z5868 u63 63),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2623,(R Z6846 u94 94),Z2623,Z2623⟩,⟨Z3672,Z7441,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4169,(R (R Z7750 u46 46) u94 94),(R u65 Z31 65)⟩,⟨Z1023,Z5544,Z1023,Z1023⟩,⟨(R u121 Z2123 121),Z6260,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u128 Z2902 128),Z7050,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨Z281,(R Z4671 u63 63),Z281,Z281⟩,⟨(R u121 Z1268 121),(R Z5689 u102 102),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2247,(R Z6546 u94 94),Z2247,Z2247⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7190,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z560 4),Z5163,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1509,Z5809,Z1509,Z1509⟩,⟨Z2472,Z6755,Z2472,Z2472⟩,⟨Z3467,(R Z7343 u94 94),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z725 15),(R Z5409 u124 124),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u4 Z1837 4),Z5998,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2671,Z6892,Z2671,Z2671⟩,⟨Z3724,(R Z7470 u46 46),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4362 u91 91),(R Z7808 u46 46),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1082,Z5560,Z1082,Z1082⟩,⟨Z2171,Z6322,Z2171,Z2171⟩,⟨(R u121 Z2931 121),Z7077,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4708 u63 63),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1328,Z5754,Z1328,Z1328⟩,⟨(R Z2291 u124 124),Z6609,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R u128 Z3243 128),Z7221,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨Z599,(R Z5184 u124 124),Z599,Z599⟩,⟨(R u128 (R u96 Z1642 96) 128),Z5830,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2493,Z6780,Z2493,Z2493⟩,⟨Z3547,Z7368,Z3547,Z3547⟩⟩,⟨⟨Z864,(R (R Z5452 u91 91) u102 102),Z864,Z864⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6058,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2725 53),(R Z6913 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3759,Z7513,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4511 u63 63) u102 102),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1127 u94 94),Z5577,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2189,(R Z6386 u46 46),Z2189,Z2189⟩,⟨(R u57 Z2947 57),Z7122,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z422 65),Z5081,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1358,Z5770,Z1358,Z1358⟩,⟨Z2336,Z6677,Z2336,Z2336⟩,⟨Z3327,Z7258,Z3327,Z3327⟩⟩,⟨⟨(R u14 Z655 14),Z5336,(R u14 Z655 14),(R u14 Z655 14)⟩,⟨Z1729,(R Z5849 u63 63),Z1729,Z1729⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6802 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3594,(R Z7407 u46 46),Z3594,Z3594⟩⟩,⟨⟨Z916,(R Z5482 u91 91),Z916,Z916⟩,⟨(R u103 Z2021 103),Z6126,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 Z2751 117),Z6937,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3793,Z7641,Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3863,(R Z7727 u46 46),(R u1 Z15 1)⟩,⟨(R u4 Z990 4),(R (R (R Z5507 u63 63) u91 91) u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u57 Z2086 57),Z6213,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 Z2807 53),Z7004,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z219 65),Z4614,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u96 (R u87 Z1213 87) 96),(R Z5673 u102 102),(R u96 (R u87 Z1213 87) 96),(R u96 (R u87 Z1213 87) 96)⟩,⟨Z2232,Z6486,Z2232,Z2232⟩,⟨(R u57 Z3014 57),(R Z7168 u46 46),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z517,(R Z5129 u102 102),Z517,Z517⟩,⟨Z1473,(R Z5793 u124 124),Z1473,Z1473⟩,⟨Z2428,(R Z6738 u94 94),Z2428,Z2428⟩,⟨Z3424,Z7302,Z3424,Z3424⟩⟩,⟨⟨(R u15 Z713 15),Z5393,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1805,(R (R Z5872 u63 63) u124 124),Z1805,Z1805⟩,⟨Z2647,Z6858,Z2647,Z2647⟩,⟨Z3679,(R Z7447 u94 94),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4258,(R Z7757 u94 94),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1041 53),(R Z5548 u124 124),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2136,Z6274,Z2136,Z2136⟩,⟨(R Z2908 u119 119),(R Z7058 u94 94),(R Z2908 u119 119),(R Z2908 u119 119)⟩⟩,⟨⟨(R u103 (R u87 Z323 87) 103),Z4676,(R u103 (R u87 Z323 87) 103),(R u103 (R u87 Z323 87) 103)⟩,⟨(R u121 Z1280 121),(R Z5694 u102 102),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2258,(R (R Z6556 u46 46) u94 94),Z2258,Z2258⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7194,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z566 4),Z5168,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u14 Z1519 14),(R Z5813 u63 63),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6764,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3493,(R Z7353 u94 94),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z731 15),(R Z5414 u63 63),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u68 Z1853 68),Z6010,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2689,Z6898,Z2689,Z2689⟩,⟨Z3730,Z7480,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4394,(R Z7833 u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1093,Z5564,Z1093,Z1093⟩,⟨Z2176,(R Z6334 u46 46),Z2176,Z2176⟩,⟨(R u121 Z2935 121),Z7083,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4718 u63 63),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1335 u94 94),(R Z5758 u124 124),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2295,Z6622,Z2295,Z2295⟩,⟨(R u128 Z3292 128),Z7235,(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨(R u14 Z609 14),(R Z5189 u63 63),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5834 u63 63),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u128 Z2497 128),Z6784,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3566,Z7383,Z3566,Z3566⟩⟩,⟨⟨Z888,(R Z5466 u91 91),Z888,Z888⟩,⟨(R Z1945 u46 46),Z6078,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2731 53),Z6920,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3763,(R Z7525 u94 94),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4569,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u87 Z1161 87),(R Z5581 u124 124),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2198,Z6406,Z2198,Z2198⟩,⟨(R u57 Z2951 57),Z7126,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z5087 u63 63),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1396,Z5774,Z1396,Z1396⟩,⟨Z2346,(R Z6694 u46 46),Z2346,Z2346⟩,⟨Z3341,Z7262,Z3341,Z3341⟩⟩,⟨⟨(R u14 Z663 14),(R Z5354 u102 102),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1738,Z5853,Z1738,Z1738⟩,⟨Z2582,Z6820,Z2582,Z2582⟩,⟨Z3620,(R Z7419 u46 46),Z3620,Z3620⟩⟩,⟨⟨(R Z938 u23 23),(R Z5489 u91 91),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R (R u103 Z2028 103) u119 119),Z6146,(R (R u103 Z2028 103) u119 119),(R (R u103 Z2028 103) u119 119)⟩,⟨(R u53 Z2755 53),(R Z6942 u46 46),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3809,(R Z7646 u94 94),Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3874,(R Z7736 u94 94),(R u65 Z20 65)⟩,⟨(R u68 Z1006 68),(R Z5524 u102 102),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u57 Z2095 57),Z6222,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2878,(R Z7031 u46 46),Z2878,Z2878⟩⟩,⟨⟨(R u14 Z243 14),(R Z4645 u63 63),(R u14 Z243 14),(R u14 Z243 14)⟩,⟨(R u96 Z1222 96),(R Z5678 u102 102),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2237,Z6510,Z2237,Z2237⟩,⟨(R u121 Z3039 121),(R Z7178 u94 94),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z5148,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R Z1496 u94 94),Z5797,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2439,Z6743,Z2439,Z2439⟩,⟨Z3451,(R Z7310 u94 94),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z717 15),(R Z5400 u124 124),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u4 Z1822 4),Z5966,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2660 u119 119),Z6871,(R Z2660 u119 119),(R Z2660 u119 119)⟩,⟨Z3707,(R Z7451 u94 94),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4310 u63 63),(R (R Z7764 u46 46) u94 94),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1058 117),Z5552,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z2157 u46 46),Z6286,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2920 57),Z7065,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4691 u63 63),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1300,(R (R Z5699 u102 102) u124 124),Z1300,Z1300⟩,⟨Z2267,Z6581,Z2267,Z2267⟩,⟨(R Z3180 u64 64),(R Z7198 u46 46),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R Z5175 u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 (R u87 Z1581 87) 96),Z5817,(R u96 (R u87 Z1581 87) 96),(R u96 (R u87 Z1581 87) 96)⟩,⟨Z2485,Z6770,Z2485,Z2485⟩,⟨Z3505,(R (R Z7358 u46 46) u94 94),Z3505,Z3505⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z5419 u91 91) u102 102),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u68 Z1860 68),Z6022,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2713 u124 124),Z6905,(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3737,Z7501,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4414,(R Z7838 u46 46),(R u4 Z155 4)⟩,⟨Z1108,Z5568,Z1108,Z1108⟩,⟨Z2181,Z6350,Z2181,Z2181⟩,⟨(R u121 Z2939 121),(R Z7097 u94 94),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4725 u63 63) u124 124),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1339 u94 94),Z5762,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2320 u46 46),Z6646,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u128 (R u96 Z3300 96) 128),Z7245,(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z5313 u91 91),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u65 Z1689 65),Z5838,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2502,(R Z6789 u46 46),Z2502,Z2502⟩,⟨Z3575,Z7390,Z3575,Z3575⟩⟩,⟨⟨Z899,(R (R Z5472 u63 63) u91 91),Z899,Z899⟩,⟨(R Z1950 u46 46),Z6090,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2738 117),Z6924,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3778,(R Z7553 u46 46),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4585 u63 63),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u87 Z1172 87),(R (R Z5585 u63 63) u124 124),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2213,(R Z6434 u46 46),Z2213,Z2213⟩,⟨(R u57 Z2955 57),(R (R Z7133 u46 46) u94 94),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u14 Z447 14),(R Z5098 u91 91),(R u14 Z447 14),(R u14 Z447 14)⟩,⟨Z1409,(R Z5778 u63 63),Z1409,Z1409⟩,⟨Z2380,Z6715,Z2380,Z2380⟩,⟨Z3355,(R Z7279 u46 46),Z3355,Z3355⟩⟩,⟨⟨(R (R u14 Z674 14) u46 46),(R Z5361 u102 102),(R (R u14 Z674 14) u46 46),(R (R u14 Z674 14) u46 46)⟩,⟨(R Z1761 u102 102),(R Z5859 u63 63),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2601,Z6826,Z2601,Z2601⟩,⟨Z3641,Z7428,Z3641,Z3641⟩⟩,⟨⟨(R u87 Z956 87),(R (R Z5493 u63 63) u91 91),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z2045,(R Z6156 u46 46),Z2045,Z2045⟩,⟨(R u53 Z2759 53),(R Z6972 u94 94),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3829,(R Z7650 u94 94),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3878,(R Z7742 u94 94),(R u65 Z25 65)⟩,⟨(R u68 Z1013 68),(R (R Z5529 u102 102) u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u121 Z2115 121),Z6242,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z2885 u64 64),(R Z7043 u94 94),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4662 u124 124),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u57 Z1239 57),(R (R Z5684 u102 102) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2241,Z6526,Z2241,Z2241⟩,⟨(R Z3074 u64 64),Z7183,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z551 4),(R Z5156 u63 63),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1505,(R Z5801 u63 63),Z1505,Z1505⟩,⟨Z2454,Z6748,Z2454,Z2454⟩,⟨Z3460,Z7337,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z721 15),Z5404,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u4 Z1831 4),Z5982,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2666,(R Z6879 u46 46),Z2666,Z2666⟩,⟨Z3716,Z7456,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z88,(R Z4334 u91 91),(R Z7787 u46 46),Z88⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z5556 u124 124),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z2163,Z6306,Z2163,Z2163⟩,⟨(R u57 Z2927 57),Z7071,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4699 u124 124),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1311,(R (R Z5705 u102 102) u124 124),Z1311,Z1311⟩,⟨Z2272,Z6590,Z2272,Z2272⟩,⟨(R u128 Z3195 128),(R Z7205 u94 94),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R u68 Z589 68),Z5179,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1637 96),Z5821,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2489,(R Z6775 u46 46),Z2489,Z2489⟩,⟨Z3530,Z7364,Z3530,Z3530⟩⟩,⟨⟨(R u65 Z843 65),(R Z5429 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,Z6042,Z1871,Z1871⟩,⟨(R Z2717 u124 124),Z6909,(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3753,(R Z7508 u46 46),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4493 u102 102),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1123 u94 94),Z5573,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2185,Z6366,Z2185,Z2185⟩,⟨(R u121 Z2943 121),Z7113,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4730 u63 63),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1344,Z5766,Z1344,Z1344⟩,⟨Z2325,Z6662,Z2325,Z2325⟩,⟨(R u128 (R Z3311 u124 124) 128),(R Z7252 u94 94),(R u128 (R Z3311 u124 124) 128),(R u128 (R Z3311 u124 124) 128)⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z5324 u91 91) u124 124),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1706,Z5843,Z1706,Z1706⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6797,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3586,Z7399,Z3586,Z3586⟩⟩,⟨⟨Z911,(R (R Z5478 u91 91) u124 124),Z911,Z911⟩,⟨(R u103 Z2010 103),Z6110,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2747 117),Z6929,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3784,Z7586,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4595,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R (R u87 Z1180 87) u119 119),(R Z5665 u102 102),(R (R u87 Z1180 87) u119 119),(R (R u87 Z1180 87) u119 119)⟩,⟨Z2220,(R Z6456 u94 94),Z2220,Z2220⟩,⟨(R u121 Z2979 121),(R Z7141 u46 46),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z476,Z5106,Z476,Z476⟩,⟨(R u96 Z1431 96),(R Z5783 u124 124),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R (R Z2399 u78 78) u102 102),Z6722,(R (R Z2399 u78 78) u102 102),(R (R Z2399 u78 78) u102 102)⟩,⟨Z3375,(R Z7287 u46 46),Z3375,Z3375⟩⟩,⟨⟨(R (R u14 Z678 14) u46 46),Z5376,(R (R u14 Z678 14) u46 46),(R (R u14 Z678 14) u46 46)⟩,⟨Z1765,Z5864,Z1765,Z1765⟩,⟨Z2608,(R Z6842 u94 94),Z2608,Z2608⟩,⟨Z3647,Z7432,Z3647,Z3647⟩⟩,⟨⟨(R u4 Z976 4),(R Z5497 u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z2053 u39 39),Z6182,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u53 Z2763 53),Z6983,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3837,(R Z7678 u46 46),Z3837,Z3837⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3860,(R Z7694 u94 94),(R u1 Z8 1)⟩,⟨(R u4 Z986 4),(R Z5504 u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u103 Z2066 103),Z6202,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u117 Z2786 117),(R (R Z6997 u46 46) u94 94),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4609 u124 124),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1208 u32 32),(R Z5670 u102 102),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2225,Z6474,Z2225,Z2225⟩,⟨(R u57 Z3001 57),Z7160,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z492 u78 78),(R Z5112 u124 124),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1470,Z5789,Z1470,Z1470⟩,⟨(R u15 Z2408 15),Z6733,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3413,Z7298,Z3413,Z3413⟩⟩,⟨⟨(R u15 Z710 15),(R Z5387 u124 124),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u103 Z1796 103),(R Z5869 u124 124),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2634,Z6850,Z2634,Z2634⟩,⟨Z3674,Z7442,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4175,(R Z7754 u94 94),(R u65 Z32 65)⟩,⟨(R u53 Z1030 53),Z5545,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u121 Z2125 121),Z6262,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u128 Z2903 128),Z7053,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R (R Z304 u23 23) u39 39),(R Z4672 u63 63),(R (R Z304 u23 23) u39 39),(R (R Z304 u23 23) u39 39)⟩,⟨(R u121 Z1270 121),(R (R Z5690 u102 102) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2248,(R Z6549 u94 94),Z2248,Z2248⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7191,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z5164 u63 63),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u14 Z1510 14),(R Z5810 u63 63),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6756,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3488,Z7344,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z726 15),(R Z5411 u63 63),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u4 Z1838 4),Z6002,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2677,Z6894,Z2677,Z2677⟩,⟨Z3725,(R Z7475 u46 46),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4366 u63 63) u91 91),Z7810,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1087,Z5561,Z1087,Z1087⟩,⟨Z2173,Z6326,Z2173,Z2173⟩,⟨(R u121 Z2932 121),(R Z7078 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4710 u124 124),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1329,Z5755,Z1329,Z1329⟩,⟨(R Z2292 u124 124),Z6610,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R u128 Z3244 128),(R Z7228 u94 94),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),(R Z5186 u63 63),(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨(R u96 Z1649 96),(R Z5831 u63 63),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u128 Z2494 128),Z6781,(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3550,(R Z7373 u46 46),Z3550,Z3550⟩⟩,⟨⟨Z882,(R (R (R Z5453 u63 63) u91 91) u102 102),Z882,Z882⟩,⟨(R u117 Z1914 117),(R Z6062 u94 94),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2726 53),Z6914,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3760,Z7516,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4512 u63 63) u102 102),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1128 u94 94),(R Z5578 u124 124),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2191,Z6390,Z2191,Z2191⟩,⟨(R u57 Z2948 57),Z7123,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z424 65),Z5084,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1365,(R Z5771 u124 124),Z1365,Z1365⟩,⟨Z2342,Z6678,Z2342,Z2342⟩,⟨Z3331,Z7259,Z3331,Z3331⟩⟩,⟨⟨(R u14 Z657 14),(R Z5337 u124 124),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1734,(R Z5850 u124 124),Z1734,Z1734⟩,⟨Z2560,Z6803,Z2560,Z2560⟩,⟨Z3595,Z7408,Z3595,Z3595⟩⟩,⟨⟨Z917,(R Z5484 u91 91),Z917,Z917⟩,⟨(R (R u103 Z2024 103) u119 119),(R Z6130 u94 94),(R (R u103 Z2024 103) u119 119),(R (R u103 Z2024 103) u119 119)⟩,⟨(R (R u117 Z2752 117) u119 119),Z6938,(R (R u117 Z2752 117) u119 119),(R (R u117 Z2752 117) u119 119)⟩,⟨Z3799,(R Z7643 u94 94),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3866,(R Z7733 u94 94),(R u1 Z16 1)⟩,⟨(R u68 Z999 68),(R (R Z5508 u63 63) u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u57 Z2089 57),Z6214,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2859,(R Z7005 u46 46),Z2859,Z2859⟩⟩,⟨⟨Z225,(R Z4620 u63 63),Z225,Z225⟩,⟨(R u96 (R u87 Z1216 87) 96),(R Z5675 u102 102),(R u96 (R u87 Z1216 87) 96),(R u96 (R u87 Z1216 87) 96)⟩,⟨Z2233,(R Z6494 u94 94),Z2233,Z2233⟩,⟨(R u57 Z3015 57),Z7173,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z523,(R Z5130 u102 102),Z523,Z523⟩,⟨Z1485,Z5794,Z1485,Z1485⟩,⟨(R u103 Z2429 103),Z6739,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3427,(R Z7303 u46 46),Z3427,Z3427⟩⟩,⟨⟨(R u15 Z714 15),(R Z5394 u124 124),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u103 Z1808 103),Z5954,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2648,Z6861,Z2648,Z2648⟩,⟨Z3690,(R Z7448 u94 94),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4293,(R (R Z7759 u46 46) u94 94),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1043 53),Z5549,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2138,(R Z6278 u46 46),Z2138,Z2138⟩,⟨(R u57 Z2916 57),Z7059,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z334,(R Z4681 u124 124),Z334,Z334⟩,⟨(R Z1282 u91 91),(R (R Z5695 u102 102) u124 124),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2259,(R Z6558 u94 94),Z2259,Z2259⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7195,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z5169 u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u14 Z1520 14),(R Z5814 u124 124),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2481,Z6767,Z2481,Z2481⟩,⟨Z3495,(R Z7354 u94 94),Z3495,Z3495⟩⟩,⟨⟨Z758,(R Z5415 u124 124),Z758,Z758⟩,⟨(R u68 Z1854 68),(R Z6013 u46 46),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2692,Z6901,Z2692,Z2692⟩,⟨Z3732,(R Z7483 u46 46),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4398,Z7834,(R u4 Z152 4)⟩,⟨Z1100,(R Z5565 u63 63),Z1100,Z1100⟩,⟨Z2177,(R Z6336 u46 46),Z2177,Z2177⟩,⟨(R u121 Z2936 121),(R Z7085 u94 94),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4719 u63 63),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1336 u94 94),Z5759,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2316 u46 46),Z6634,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u128 Z3293 128),(R Z7238 u94 94),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R u15 Z615 15),(R Z5190 u124 124),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z5835 u124 124),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2498,Z6786,Z2498,Z2498⟩,⟨Z3568,(R Z7384 u46 46),Z3568,Z3568⟩⟩,⟨⟨Z890,(R Z5467 u91 91),Z890,Z890⟩,⟨(R Z1946 u46 46),Z6082,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2732 53),Z6921,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3764,(R Z7526 u94 94),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4574,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u87 Z1163 87),Z5582,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2207,(R Z6410 u94 94),Z2207,Z2207⟩,⟨(R u57 Z2952 57),(R Z7128 u94 94),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z5088 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1398,Z5775,Z1398,Z1398⟩,⟨Z2347,Z6702,Z2347,Z2347⟩,⟨Z3351,Z7263,Z3351,Z3351⟩⟩,⟨⟨(R u14 Z664 14),(R Z5356 u102 102),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1746,Z5855,Z1746,Z1746⟩,⟨Z2585,Z6823,Z2585,Z2585⟩,⟨Z3632,Z7423,Z3632,Z3632⟩⟩,⟨⟨(R Z940 u23 23),(R Z5490 u91 91),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R (R u103 Z2029 103) u119 119),Z6150,(R (R u103 Z2029 103) u119 119),(R (R u103 Z2029 103) u119 119)⟩,⟨(R u53 Z2756 53),Z6943,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3823,(R Z7647 u94 94),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R (R Z7737 u46 46) u94 94),(R u65 Z21 65)⟩,⟨(R u68 Z1008 68),(R Z5525 u102 102),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u57 Z2100 57),Z6226,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z2880 u64 64),Z7034,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u14 Z248 14),(R Z4646 u63 63),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨(R u96 Z1223 96),(R (R Z5679 u63 63) u102 102),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2238,Z6514,Z2238,Z2238⟩,⟨(R (R Z3050 u91 91) u124 124),Z7179,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z5150,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R Z1497 u94 94),Z5798,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u103 Z2441 103),(R Z6744 u46 46),(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3452,(R Z7328 u46 46),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z718 15),Z5401,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u4 Z1825 4),Z5970,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2661 u119 119),Z6872,(R Z2661 u119 119),(R Z2661 u119 119)⟩,⟨Z3710,Z7453,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4311 u63 63),(R Z7766 u94 94),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1059 117),Z5553,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z2159 u46 46),Z6294,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2921 57),Z7066,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4692 u63 63),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1302,(R (R Z5701 u63 63) u102 102),Z1302,Z1302⟩,⟨Z2268,(R Z6585 u46 46),Z2268,Z2268⟩,⟨(R (R Z3181 u46 46) u64 64),Z7199,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z583 68),Z5176,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1583 96),Z5818,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u128 Z2486 128),Z6771,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3506,(R Z7359 u94 94),Z3506,Z3506⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z5424 u91 91),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u68 Z1862 68),Z6030,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2714 u124 124),Z6906,(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3738,(R Z7502 u94 94),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4418 u63 63),(R Z7843 u46 46),(R u4 Z157 4)⟩,⟨Z1114,(R Z5569 u124 124),Z1114,Z1114⟩,⟨Z2182,Z6354,Z2182,Z2182⟩,⟨(R u121 Z2940 121),Z7107,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4726 u63 63) u124 124),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1340 u94 94),Z5763,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2321,Z6653,Z2321,Z2321⟩,⟨(R u128 (R u96 Z3305 96) 128),Z7246,(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z5317 u91 91),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u65 Z1692 65),Z5839,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6790,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3579,(R Z7392 u46 46),Z3579,Z3579⟩⟩,⟨⟨Z901,(R Z5474 u91 91),Z901,Z901⟩,⟨(R u103 Z2005 103),Z6094,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 Z2739 117),Z6926,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3780,Z7567,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4586 u63 63),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R (R u87 Z1177 87) u119 119),(R Z5586 u63 63),(R (R u87 Z1177 87) u119 119),(R (R u87 Z1177 87) u119 119)⟩,⟨Z2214,Z6442,Z2214,Z2214⟩,⟨(R u57 Z2956 57),(R Z7134 u94 94),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u14 Z453 14),(R Z5100 u91 91),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R Z1415 u32 32),Z5779,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R (R Z2396 u78 78) u102 102),Z6716,(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨Z3357,Z7280,Z3357,Z3357⟩⟩,⟨⟨(R (R u14 Z675 14) u46 46),(R (R Z5362 u63 63) u102 102),(R (R u14 Z675 14) u46 46),(R (R u14 Z675 14) u46 46)⟩,⟨Z1762,(R Z5860 u124 124),Z1762,Z1762⟩,⟨Z2602,(R Z6829 u94 94),Z2602,Z2602⟩,⟨Z3642,Z7429,Z3642,Z3642⟩⟩,⟨⟨(R Z967 u91 91),(R Z5494 u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2046,Z6162,Z2046,Z2046⟩,⟨(R u53 Z2760 53),Z6976,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3830,Z7655,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3879,(R Z7743 u94 94),(R u65 Z28 65)⟩,⟨(R u68 Z1015 68),(R Z5530 u102 102),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u121 Z2117 121),Z6246,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u128 Z2896 128),Z7044,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),Z4666,(R (R Z276 u78 78) u102 102),(R (R Z276 u78 78) u102 102)⟩,⟨(R u57 Z1242 57),(R (R Z5686 u63 63) u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2242,(R Z6534 u94 94),Z2242,Z2242⟩,⟨(R Z3075 u64 64),(R Z7184 u46 46),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),Z5158,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u14 Z1506 14),Z5802,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2459,Z6749,Z2459,Z2459⟩,⟨Z3462,Z7338,Z3462,Z3462⟩⟩,⟨⟨(R u15 Z722 15),(R Z5405 u124 124),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u4 Z1833 4),Z5986,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2667,Z6884,Z2667,Z2667⟩,⟨Z3718,(R Z7457 u46 46),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4350 u91 91),(R Z7791 u46 46),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1067 117),Z5557,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2166,(R Z6310 u94 94),Z2166,Z2166⟩,⟨(R u57 Z2928 57),(R Z7072 u94 94),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4701,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1316,(R (R (R Z5706 u63 63) u102 102) u124 124),Z1316,Z1316⟩,⟨Z2275,Z6594,Z2275,Z2275⟩,⟨(R u128 Z3196 128),(R Z7211 u46 46),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R u68 Z590 68),(R Z5180 u124 124),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1638 96),(R Z5822 u63 63),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u128 Z2490 128),Z6776,(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3531,Z7365,Z3531,Z3531⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5430 u63 63) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u53 Z1879 53),Z6046,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2718 u124 124),Z6910,(R Z2718 u124 124),(R Z2718 u124 124)⟩,⟨Z3754,Z7509,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4501 u102 102) u124 124),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1124 u94 94),(R Z5574 u124 124),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2186,Z6370,Z2186,Z2186⟩,⟨(R u121 Z2944 121),(R Z7118 u94 94),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4731 u63 63),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1346,(R Z5767 u63 63),Z1346,Z1346⟩,⟨Z2328,Z6666,Z2328,Z2328⟩,⟨Z3317,(R (R Z7253 u46 46) u94 94),Z3317,Z3317⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z5326 u63 63) u91 91),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1712,Z5845,Z1712,Z1712⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6798,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3589,Z7400,Z3589,Z3589⟩⟩,⟨⟨Z913,(R Z5479 u91 91),Z913,Z913⟩,⟨(R u103 Z2012 103),Z6114,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2748 117),Z6934,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3786,(R Z7591 u94 94),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4596,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R (R u87 Z1181 87) u119 119),(R Z5666 u102 102),(R (R u87 Z1181 87) u119 119),(R (R u87 Z1181 87) u119 119)⟩,⟨Z2221,Z6462,Z2221,Z2221⟩,⟨(R u121 Z2980 121),Z7142,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z482,Z5107,Z482,Z482⟩,⟨(R u96 Z1432 96),(R Z5785 u63 63),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R (R Z2400 u78 78) u102 102),Z6725,(R (R Z2400 u78 78) u102 102),(R (R Z2400 u78 78) u102 102)⟩,⟨Z3384,Z7290,Z3384,Z3384⟩⟩,⟨⟨(R u15 Z706 15),Z5378,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R Z1787 u39 39),(R Z5865 u63 63),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2610,(R Z6843 u94 94),Z2610,Z2610⟩,⟨Z3649,(R Z7434 u94 94),Z3649,Z3649⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z5498 u63 63) u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z2055 u39 39),Z6186,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u117 Z2780 117),Z6985,(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3840,(R Z7683 u46 46),Z3840,Z3840⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3861,(R Z7695 u94 94),(R u1 Z10 1)⟩,⟨(R u4 Z987 4),(R (R Z5505 u63 63) u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z2082 u102 102),Z6206,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u117 Z2788 117),(R Z6998 u94 94),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4610 u124 124),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u96 (R u87 Z1210 87) 96),(R (R Z5671 u63 63) u102 102),(R u96 (R u87 Z1210 87) 96),(R u96 (R u87 Z1210 87) 96)⟩,⟨Z2226,(R Z6478 u46 46),Z2226,Z2226⟩,⟨(R u57 Z3002 57),(R Z7163 u46 46),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z493,Z5113,Z493,Z493⟩,⟨Z1471,Z5790,Z1471,Z1471⟩,⟨(R u15 Z2414 15),Z6736,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3415,Z7299,Z3415,Z3415⟩⟩,⟨⟨(R u15 Z711 15),(R Z5389 u63 63),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u103 Z1802 103),(R (R Z5870 u63 63) u124 124),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2635,(R Z6852 u46 46),Z2635,Z2635⟩,⟨Z3675,(R Z7444 u94 94),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4186 u63 63),(R (R Z7755 u46 46) u94 94),(R u65 Z33 65)⟩,⟨(R u53 Z1032 53),Z5546,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u121 Z2126 121),Z6266,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2904,Z7056,Z2904,Z2904⟩⟩,⟨⟨(R u87 Z310 87),Z4673,(R u87 Z310 87),(R u87 Z310 87)⟩,⟨(R u121 Z1271 121),(R (R Z5692 u63 63) u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2254,(R Z6550 u94 94),Z2254,Z2254⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7192 u94 94),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z563 4),Z5165,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u14 Z1517 14),(R Z5811 u124 124),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6760 u46 46),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3489,Z7347,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z728 15),(R Z5412 u124 124),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u68 Z1848 68),Z6006,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2680,Z6895,Z2680,Z2680⟩,⟨Z3726,Z7476,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4368 u63 63) u91 91),Z7815,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1088,Z5562,Z1088,Z1088⟩,⟨Z2174,Z6330,Z2174,Z2174⟩,⟨(R u121 Z2933 121),Z7079,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4712 u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1330,Z5756,Z1330,Z1330⟩,⟨(R Z2293 u124 124),(R Z6614 u46 46),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u128 Z3247 128),Z7233,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R u15 (R u14 Z603 14) 15),(R Z5187 u124 124),(R u15 (R u14 Z603 14) 15),(R u15 (R u14 Z603 14) 15)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5832 u124 124),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2495,Z6782,Z2495,Z2495⟩,⟨Z3563,Z7374,Z3563,Z3563⟩⟩,⟨⟨Z885,(R Z5464 u91 91),Z885,Z885⟩,⟨(R u117 Z1917 117),Z6070,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2728 53),Z6915,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3761,Z7520,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4561,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u87 Z1158 87),Z5579,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2194,Z6394,Z2194,Z2194⟩,⟨(R u57 Z2949 57),(R Z7124 u46 46),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z5085 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1367,Z5772,Z1367,Z1367⟩,⟨Z2344,Z6682,Z2344,Z2344⟩,⟨Z3333,Z7260,Z3333,Z3333⟩⟩,⟨⟨(R u14 Z658 14),Z5338,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1735,(R (R Z5851 u63 63) u124 124),Z1735,Z1735⟩,⟨Z2576,(R Z6808 u94 94),Z2576,Z2576⟩,⟨Z3596,(R Z7413 u94 94),Z3596,Z3596⟩⟩,⟨⟨Z926,(R Z5486 u91 91),Z926,Z926⟩,⟨(R (R u103 Z2026 103) u119 119),Z6138,(R (R u103 Z2026 103) u119 119),(R (R u103 Z2026 103) u119 119)⟩,⟨Z2753,Z6940,Z2753,Z2753⟩,⟨Z3801,(R Z7644 u94 94),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3868,(R Z7734 u94 94),(R u1 Z17 1)⟩,⟨(R u68 Z1002 68),(R Z5522 u102 102),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u57 Z2091 57),(R Z6218 u46 46),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2866,Z7006,Z2866,Z2866⟩⟩,⟨⟨Z228,Z4624,Z228,Z228⟩,⟨(R u96 (R u87 Z1217 87) 96),(R Z5676 u102 102),(R u96 (R u87 Z1217 87) 96),(R u96 (R u87 Z1217 87) 96)⟩,⟨Z2234,Z6502,Z2234,Z2234⟩,⟨(R u121 Z3036 121),Z7176,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z5134 u102 102),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1487,(R Z5795 u63 63),Z1487,Z1487⟩,⟨(R u103 Z2432 103),Z6740,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3428,Z7304,Z3428,Z3428⟩⟩,⟨⟨(R u15 Z715 15),Z5395,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1815,Z5958,Z1815,Z1815⟩,⟨Z2649,Z6869,Z2649,Z2649⟩,⟨Z3691,(R (R Z7449 u46 46) u94 94),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4304 u124 124),(R Z7760 u94 94),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R Z5550 u63 63),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z2140,(R Z6280 u46 46),Z2140,Z2140⟩,⟨(R u57 Z2917 57),Z7062,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4683 u124 124),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1288,(R (R Z5697 u63 63) u102 102),Z1288,Z1288⟩,⟨Z2264,(R Z6562 u94 94),Z2264,Z2264⟩,⟨Z3158,Z7196,Z3158,Z3158⟩⟩,⟨⟨(R u68 Z577 68),(R Z5171 u63 63),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1553,(R (R Z5815 u63 63) u124 124),Z1553,Z1553⟩,⟨(R u128 Z2483 128),Z6768,(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3496,(R Z7356 u94 94),Z3496,Z3496⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),(R (R Z5416 u63 63) u124 124),(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨(R u68 Z1857 68),(R Z6014 u46 46),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2693,Z6902,Z2693,Z2693⟩,⟨Z3733,(R Z7484 u46 46),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4406,Z7835,(R u4 Z153 4)⟩,⟨Z1101,Z5566,Z1101,Z1101⟩,⟨Z2178,Z6338,Z2178,Z2178⟩,⟨(R u121 Z2937 121),Z7086,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4720 u63 63),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1337 u94 94),(R Z5760 u63 63),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2318 u46 46),(R Z6638 u46 46),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u128 (R u96 Z3294 96) 128),Z7239,(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨Z644,(R (R Z5191 u63 63) u124 124),Z644,Z644⟩,⟨Z1659,(R (R Z5836 u63 63) u124 124),Z1659,Z1659⟩,⟨(R u128 Z2499 128),Z6787,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3570,Z7385,Z3570,Z3570⟩⟩,⟨⟨Z895,(R Z5469 u91 91),Z895,Z895⟩,⟨(R Z1948 u46 46),(R Z6086 u46 46),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2735 53),(R Z6922 u94 94),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3775,(R (R Z7527 u46 46) u94 94),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4577 u124 124),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u87 Z1166 87),(R Z5583 u63 63),(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨Z2210,Z6422,Z2210,Z2210⟩,⟨(R u57 Z2953 57),(R Z7131 u94 94),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z436,(R Z5095 u91 91),Z436,Z436⟩,⟨Z1403,(R Z5776 u124 124),Z1403,Z1403⟩,⟨Z2375,Z6713,Z2375,Z2375⟩,⟨Z3352,(R Z7268 u46 46),Z3352,Z3352⟩⟩,⟨⟨(R u14 Z666 14),(R Z5359 u102 102),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1752,(R Z5856 u63 63),Z1752,Z1752⟩,⟨Z2599,Z6824,Z2599,Z2599⟩,⟨Z3633,(R Z7424 u94 94),Z3633,Z3633⟩⟩,⟨⟨Z941,(R (R Z5491 u91 91) u124 124),Z941,Z941⟩,⟨Z2030,(R Z6153 u46 46),Z2030,Z2030⟩,⟨(R u53 Z2757 53),Z6944,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3827,(R (R Z7648 u46 46) u94 94),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3876,(R Z7738 u94 94),(R u65 Z22 65)⟩,⟨(R u68 Z1010 68),(R Z5527 u102 102),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u57 Z2102 57),Z6234,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z2881 u64 64),Z7038,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z251,(R Z4647 u63 63),Z251,Z251⟩,⟨Z1224,(R Z5680 u102 102),Z1224,Z1224⟩,⟨Z2239,(R Z6518 u46 46),Z2239,Z2239⟩,⟨Z3072,Z7180,Z3072,Z3072⟩⟩,⟨⟨Z546,Z5153,Z546,Z546⟩,⟨(R Z1498 u94 94),(R Z5799 u124 124),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u103 Z2444 103),Z6745,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3456,(R Z7333 u94 94),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z719 15),(R Z5402 u63 63),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u4 Z1827 4),Z5974,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2662 u119 119),(R Z6874 u46 46),(R Z2662 u119 119),(R Z2662 u119 119)⟩,⟨Z3712,Z7454,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4330 u91 91),Z7774,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z5554,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R Z2161 u46 46),Z6298,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2922 57),Z7068,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4693,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1305,(R (R Z5702 u102 102) u124 124),Z1305,Z1305⟩,⟨Z2269,(R Z6586 u46 46),Z2269,Z2269⟩,⟨(R (R Z3182 u46 46) u64 64),Z7200,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z586 68),(R Z5177 u63 63),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 (R u87 Z1588 87) 96),Z5819,(R u96 (R u87 Z1588 87) 96),(R u96 (R u87 Z1588 87) 96)⟩,⟨Z2487,Z6773,Z2487,Z2487⟩,⟨Z3527,(R Z7360 u94 94),Z3527,Z3527⟩⟩,⟨⟨(R u1 Z814 1),(R Z5425 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1863 68),Z6034,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2715,(R Z6907 u94 94),Z2715,Z2715⟩,⟨Z3739,Z7503,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4419 u63 63),(R Z7844 u46 46),(R u4 Z158 4)⟩,⟨Z1118,Z5570,Z1118,Z1118⟩,⟨Z2183,Z6358,Z2183,Z2183⟩,⟨(R u121 Z2941 121),(R Z7108 u94 94),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z384,(R (R Z4727 u63 63) u124 124),Z384,Z384⟩,⟨Z1342,Z5764,Z1342,Z1342⟩,⟨Z2322,Z6654,Z2322,Z2322⟩,⟨(R u128 (R u96 Z3306 96) 128),(R Z7248 u94 94),(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z5320 u91 91),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u65 Z1694 65),(R Z5840 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6791,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3583,(R Z7393 u46 46),Z3583,Z3583⟩⟩,⟨⟨Z905,(R Z5475 u91 91),Z905,Z905⟩,⟨(R u103 Z2007 103),Z6102,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 Z2740 117),Z6927,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3782,(R Z7568 u94 94),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4587 u63 63),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R (R u87 Z1178 87) u119 119),(R Z5663 u102 102),(R (R u87 Z1178 87) u119 119),(R (R u87 Z1178 87) u119 119)⟩,⟨Z2215,Z6450,Z2215,Z2215⟩,⟨(R u121 Z2977 121),(R Z7135 u94 94),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u14 Z459 14),(R (R Z5101 u63 63) u91 91),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1418,(R Z5780 u124 124),Z1418,Z1418⟩,⟨(R Z2397 u78 78),Z6719,(R Z2397 u78 78),(R Z2397 u78 78)⟩,⟨Z3359,(R Z7283 u46 46),Z3359,Z3359⟩⟩,⟨⟨(R (R u14 Z676 14) u46 46),Z5373,(R (R u14 Z676 14) u46 46),(R (R u14 Z676 14) u46 46)⟩,⟨(R Z1763 u102 102),(R (R Z5861 u63 63) u124 124),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2605,Z6831,Z2605,Z2605⟩,⟨Z3644,(R Z7430 u46 46),Z3644,Z3644⟩⟩,⟨⟨Z970,(R Z5495 u91 91),Z970,Z970⟩,⟨Z2050,Z6170,Z2050,Z2050⟩,⟨(R u53 Z2761 53),Z6979,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3833,(R Z7663 u46 46),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3881,(R (R Z7744 u46 46) u94 94),(R u65 Z29 65)⟩,⟨(R u68 Z1016 68),(R (R Z5531 u63 63) u102 102),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u121 Z2119 121),Z6250,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u128 Z2899 128),Z7047,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),(R Z4669 u63 63),(R (R Z279 u78 78) u102 102),(R (R Z279 u78 78) u102 102)⟩,⟨(R u57 Z1248 57),(R Z5687 u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2243,(R Z6538 u94 94),Z2243,Z2243⟩,⟨(R Z3078 u64 64),Z7185,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),Z5159,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1507,(R Z5804 u124 124),Z1507,Z1507⟩,⟨Z2461,Z6751,Z2461,Z2461⟩,⟨Z3463,(R Z7339 u46 46),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z723 15),(R Z5407 u63 63),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u4 Z1834 4),(R Z5990 u94 94),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2668,Z6886,Z2668,Z2668⟩,⟨Z3719,Z7458,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4354 u91 91),Z7803,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1069 117),(R Z5558 u63 63),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2167,Z6314,Z2167,Z2167⟩,⟨(R u57 Z2929 57),Z7073,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4705 u63 63),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1317,(R (R Z5707 u63 63) u102 102),Z1317,Z1317⟩,⟨(R Z2289 u124 124),Z6602,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R u128 Z3198 128),Z7219,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R u68 Z592 68),Z5181,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z5825 u124 124),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2491,Z6777,Z2491,Z2491⟩,⟨Z3533,(R Z7366 u46 46),Z3533,Z3533⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5445 u91 91) u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6050,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2722 53),Z6911,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3756,Z7510,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4509 u63 63) u102 102),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1125,Z5575,Z1125,Z1125⟩,⟨Z2187,Z6378,Z2187,Z2187⟩,⟨(R u121 Z2945 121),Z7119,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z418 65),Z5074,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1347,Z5768,Z1347,Z1347⟩,⟨Z2330,(R Z6673 u46 46),Z2330,Z2330⟩,⟨Z3319,(R Z7254 u94 94),Z3319,Z3319⟩⟩,⟨⟨(R u14 Z653 14),Z5332,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1718,(R Z5846 u63 63),Z1718,Z1718⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6800,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3591,(R Z7401 u94 94),Z3591,Z3591⟩⟩,⟨⟨Z914,(R (R Z5480 u63 63) u91 91),Z914,Z914⟩,⟨(R u103 Z2014 103),Z6118,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u117 Z2749 117),Z6935,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3787,Z7606,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4600,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1182,(R Z5667 u102 102),Z1182,Z1182⟩,⟨Z2222,Z6466,Z2222,Z2222⟩,⟨(R u121 Z2981 121),(R Z7148 u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z487 u78 78),Z5108,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5786 u124 124),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2401,(R Z6727 u46 46),Z2401,Z2401⟩,⟨Z3385,Z7295,Z3385,Z3385⟩⟩,⟨⟨(R u15 Z707 15),(R Z5379 u124 124),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R Z1788 u39 39),(R Z5866 u124 124),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2611,(R (R Z6844 u46 46) u94 94),Z2611,Z2611⟩,⟨Z3651,Z7436,Z3651,Z3651⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z5500 u91 91) u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u103 Z2061 103),Z6190,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u117 Z2781 117),Z6989,(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3854,(R Z7688 u94 94),Z3854,Z3854⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32554 ok32554)
