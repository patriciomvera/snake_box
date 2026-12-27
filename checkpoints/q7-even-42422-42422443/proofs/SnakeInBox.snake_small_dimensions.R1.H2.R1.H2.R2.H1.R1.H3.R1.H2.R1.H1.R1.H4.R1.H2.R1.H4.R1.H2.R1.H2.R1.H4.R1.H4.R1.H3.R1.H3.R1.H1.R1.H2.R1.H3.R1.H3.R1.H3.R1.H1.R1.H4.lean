import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s36352 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3293449) (lf 7231844335302459260950) (lf 286725)) (node (lf 88859811120682653817520134) (lf 1008908580038639674) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926090784102505085681668) (lf 8855401024664405458996) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6376087639) (lf 1022413883576811558) (lf 6376087639) (lf 6376087639))) (node (node (lf 1646761) (lf 3490115) (lf 8191210137324945391642) (lf 1646761)) (node (lf 8707709976289488486540) (lf 95669054717996) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121510062301387) (lf 9298239979323086733370) (lf 121510062301387) (lf 121510062301387)) (node (lf 843877) (lf 124809335472216) (lf 843877) (lf 843877))) (node (node (lf 10403111059) (lf 3408249) (lf 990899681167441956) (lf 10403111059)) (node (lf 33538930286629) (lf 13691027532) (lf 33538930286629) (lf 33538930286629)) (node (lf 5704933395) (lf 8855473103149164445786) (lf 5704933395) (lf 5704933395)) (node (lf 16175194287) (lf 990906276626694156) (lf 16175194287) (lf 16175194287))) (node (node (lf 119859250946186) (lf 783720902088310828) (lf 999920078051590232) (lf 119859250946186)) (node (lf 1548349) (lf 9298122878036193493036) (lf 1548349) (lf 1548349)) (node (lf 8191327264458147414166) (lf 1022425976996937748) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8523800663) (lf 990899679691046926) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1204359) (lf 3162391) (lf 7969786155846221561878) (lf 1204359)) (node (lf 3825606697) (lf 1135019265209892940) (lf 3825606697) (lf 3825606697)) (node (lf 12027736550504451858438) (lf 1008908577555300406) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 53332690018337) (lf 1022420481854636088) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1155085) (lf 3244369) (lf 8191147090228696973344) (lf 1155085)) (node (lf 105015240155303) (lf 102266258800686) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707854109071898132620) (lf 8855473095452583051340) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 909411) (lf 7231790286609372577804) (lf 909411) (lf 909411))) (node (node (lf 810731505810817156) (lf 3441023) (lf 999920074696146982) (lf 810731505810817156)) (node (lf 6936804533563976614036) (lf 126458199326806) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48933972369429) (lf 1135039055815114852) (lf 48933972369429) (lf 48933972369429)) (node (lf 1085498367919390896) (lf 6936651389728249266190) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 4228079631) (lf 837765197128482862) (lf 4228079631) (lf 4228079631)) (node (lf 1135011022429913260) (lf 810743597149618222) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 123709622493337) (lf 120956346195990) (lf 123709622493337) (lf 123709622493337)) (node (lf 2072827) (lf 6051252713483388846100) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1220741) (lf 3162407) (lf 7305766419586253045782) (lf 1220741)) (node (lf 11611234467) (lf 1035945571099918422) (lf 11611234467) (lf 11611234467)) (node (lf 5973352521) (lf 131948912345142) (lf 5973352521) (lf 5973352521)) (node (lf 15101305049) (lf 124809335242812) (lf 15101305049) (lf 15101305049))) (node (node (lf 9961448974183116652550) (lf 3342681) (lf 8191210140623480274976) (lf 9961448974183116652550)) (node (lf 62125695688745) (lf 119858847760436) (lf 62125695688745) (lf 62125695688745)) (node (lf 1071978771065159878) (lf 8855446078252865290324) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1958059) (lf 6051252709085342334988) (lf 1958059) (lf 1958059))) (node (node (lf 3825410071) (lf 12482723845) (lf 999920075367235632) (lf 3825410071)) (node (lf 93696104730989123407855654) (lf 16107044964) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134705007206549) (lf 1022420478901846028) (lf 134705007206549) (lf 134705007206549)) (node (lf 2007219) (lf 6789122473134578204686) (lf 2007219) (lf 2007219))) (node (node (lf 2617548835) (lf 963869282075574277) (lf 2617548835) (lf 2617548835)) (node (lf 139650796044462) (lf 9371783754641110941742) (lf 139650796044462) (lf 139650796044462)) (node (lf 122610379350171) (lf 1130517866014703642) (lf 122610379350171) (lf 122610379350171)) (node (lf 2089087) (lf 990883187419037716) (lf 2089087) (lf 2089087)))) (node (node (node (lf 598041) (lf 3424567) (lf 7010483408616565243930) (lf 598041)) (node (lf 90673421238057828838834188) (lf 1080987064797626464) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13758980291) (lf 8265105217603160948794) (lf 13758980291) (lf 13758980291)) (node (lf 1859747) (lf 1022439174357893188) (lf 1859747) (lf 1859747))) (node (node (lf 11879456911) (lf 3457383) (lf 8191147092427720228900) (lf 11879456911)) (node (lf 8855234388183685070992) (lf 16912449590) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 15101206733) (lf 9298167937122211463254) (lf 15101206733) (lf 15101206733)) (node (lf 8389500973) (lf 8191093036038052151308) (lf 8389500973) (lf 8389500973))) (node (node (lf 14563942553) (lf 819207) (lf 990900782289698876) (lf 14563942553)) (node (lf 94905178124558541550665754) (lf 9371756731943835041836) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 103367511432038939215052822) (lf 1022420479036063758) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 958517) (lf 7969786151448175050766) (lf 958517) (lf 958517))) (node (node (lf 88255274414894044227608580) (lf 123154362794038) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1515681) (lf 9371927869829187059758) (lf 1515681) (lf 1515681)) (node (lf 139103322218709) (lf 972865487086747680) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980517089) (lf 7969849205141493235732) (lf 16980517089) (lf 16980517089))))) (node (node (node (node (lf 548871) (lf 3260685) (lf 8191075027137100775446) (lf 548871)) (node (lf 8486285992611741450374) (lf 1080966174076698682) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 117111747289283) (lf 8855419039062914973748) (lf 117111747289283) (lf 117111747289283)) (node (lf 15101321435) (lf 1022431475763118118) (lf 15101321435) (lf 15101321435))) (node (node (lf 1812045835) (lf 3260741) (lf 8191327230915257237530) (lf 1812045835)) (node (lf 26941189349415) (lf 112161729380396) (lf 26941189349415) (lf 26941189349415)) (node (lf 121510062301381) (lf 8043735291414593568844) (lf 121510062301381) (lf 121510062301381)) (node (lf 843849) (lf 124809469722718) (lf 843849) (lf 843849))) (node (node (lf 14161240211) (lf 3187075) (lf 6936768496512700645414) (lf 14161240211)) (node (lf 93091568025198314593337380) (lf 139651667968076) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6107586579) (lf 9372026973210245202010) (lf 6107586579) (lf 6107586579)) (node (lf 2089199) (lf 5682263785514463297550) (lf 2089199) (lf 2089199))) (node (node (lf 2214813711) (lf 837764097616855084) (lf 2214813711) (lf 2214813711)) (node (lf 68723570810925) (lf 9371927868729675431980) (lf 68723570810925) (lf 68723570810925)) (node (lf 9076798001593970114710) (lf 124809334915092) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783975) (lf 8191291195521168441358) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1335435) (lf 3490079) (lf 7010591492808599076886) (lf 1335435)) (node (lf 11879653543) (lf 1008922873689800788) (lf 11879653543) (lf 11879653543)) (node (lf 15503777987) (lf 963882476215304246) (lf 15503777987) (lf 15503777987)) (node (lf 1585320401457315872) (lf 1022424879901212728) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 81000834017446539126980612) (lf 3424597) (lf 7674674284960909033504) (lf 81000834017446539126980612)) (node (lf 131403519221903) (lf 119858445107246) (lf 131403519221903) (lf 131403519221903)) (node (lf 14966989003) (lf 9372081008709192351820) (lf 14966989003) (lf 14966989003)) (node (lf 811083) (lf 6051207673089068548108) (lf 811083) (lf 811083))) (node (node (lf 1237015) (lf 11543814188) (lf 7674674293757002055728) (lf 1237015)) (node (lf 9002857884217955877012) (lf 123159932829786) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12544308434414017740820) (lf 9372081023002843512934) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 958515) (lf 7674521152677973508110) (lf 958515) (lf 958515))) (node (node (lf 6375530511) (lf 981880385204600878) (lf 6375530511) (lf 6375530511)) (node (lf 69823216705591) (lf 954858784151748654) (lf 69823216705591) (lf 69823216705591)) (node (lf 977398781112287384) (lf 1130525562327777302) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 2072701) (lf 7674566191972782178324) (lf 2072701) (lf 2072701)))) (node (node (node (lf 188423) (lf 3440941) (lf 8191210135125922136086) (lf 188423)) (node (lf 12550791339) (lf 1144031961552699399) (lf 12550791339) (lf 12550791339)) (node (lf 14027399367) (lf 1144046255204073526) (lf 14027399367) (lf 14027399367)) (node (lf 15101304993) (lf 1022431477373730878) (lf 15101304993) (lf 15101304993))) (node (node (lf 1140973581) (lf 3473755) (lf 990899680899006496) (lf 1140973581)) (node (lf 11216124826914660876304) (lf 131953475846196) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1071978771065127054) (lf 9298194957620464107604) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 2056363) (lf 7010483400919983849484) (lf 2056363) (lf 2056363))) (node (node (lf 5972893717) (lf 13691297868) (lf 990895284463042616) (lf 5972893717)) (node (lf 3825655861) (lf 138553901154406) (lf 3825655861) (lf 3825655861)) (node (lf 9002984002601856041108) (lf 1022431474018287628) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2023603) (lf 7674566188674247294990) (lf 2023603) (lf 2023603))) (node (node (lf 11476967587) (lf 98964972798004) (lf 11476967587) (lf 11476967587)) (node (lf 12819308705) (lf 7896161322331974303790) (lf 12819308705) (lf 12819308705)) (node (lf 122610245001371) (lf 1130525562596212762) (lf 122610245001371) (lf 122610245001371)) (node (lf 14093884496544365527102) (lf 7231916391796985692180) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1253511) (lf 3309881) (lf 8191075029336124031002) (lf 1253511)) (node (lf 103915460059277) (lf 126452897726564) (lf 103915460059277) (lf 103915460059277)) (node (lf 1794251) (lf 981886980059775034) (lf 1794251) (lf 1794251)) (node (lf 1892455) (lf 1022435875957178438) (lf 1892455) (lf 1892455))) (node (node (lf 14026940557) (lf 3457387) (lf 7674674287159932289060) (lf 14026940557)) (node (lf 3557187603) (lf 117660227125306) (lf 3557187603) (lf 3557187603)) (node (lf 16174948553) (lf 1135024762163855446) (lf 16174948553) (lf 16174948553)) (node (lf 16980484301) (lf 7969786150348663422988) (lf 16980484301) (lf 16980484301))) (node (node (lf 3959644179) (lf 16107044869) (lf 7969930293024530235454) (lf 3959644179)) (node (lf 105016045559979) (lf 918828888695078956) (lf 105016045559979) (lf 105016045559979)) (node (lf 122610110881991) (lf 1022431474152505358) (lf 122610110881991) (lf 122610110881991)) (node (lf 7852564565) (lf 7674674275065304383502) (lf 7852564565) (lf 7852564565))) (node (node (lf 99517413531813) (lf 126452763508790) (lf 99517413531813) (lf 99517413531813)) (node (lf 4765294659) (lf 1035923578652753966) (lf 4765294659) (lf 4765294659)) (node (lf 1135030266232520916) (lf 1130525562998865952) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 139654890127584) (lf 5903651740395191353366) (lf 139654890127584) (lf 139654890127584))))) (node (node (node (node (lf 286739) (lf 3244303) (lf 990882088041611286) (lf 286739)) (node (lf 1384489) (lf 1144016568860000314) (lf 1384489) (lf 1384489)) (node (lf 954873085387358340) (lf 9298167918430513791028) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 17114603743) (lf 1022420481317765168) (lf 17114603743) (lf 17114603743))) (node (node (lf 11476770955) (lf 3211591) (lf 7010501426313609642016) (lf 11476770955)) (node (lf 34637904994319) (lf 123156845821996) (lf 34637904994319) (lf 34637904994319)) (node (lf 121510062301325) (lf 8043744298613848326220) (lf 121510062301325) (lf 121510062301325)) (node (lf 827433) (lf 5903597691702104670220) (lf 827433) (lf 827433))) (node (node (lf 10182836929063844724740) (lf 3416479) (lf 7010609516003201613862) (lf 10182836929063844724740)) (node (lf 101716973740197) (lf 14227898452) (lf 101716973740197) (lf 101716973740197)) (node (lf 14295916691) (lf 8855473106447699329120) (lf 14295916691) (lf 14295916691)) (node (lf 7583965233) (lf 7010429358823966933006) (lf 7583965233) (lf 7583965233))) (node (node (lf 4228128791) (lf 963864887183458348) (lf 4228128791) (lf 4228128791)) (node (lf 16980091067) (lf 1080958476085919788) (lf 16980091067) (lf 16980091067)) (node (lf 6510288983) (lf 1022408384944848918) (lf 6510288983) (lf 6510288983)) (node (lf 974937) (lf 5903633724897170210836) (lf 974937) (lf 974937)))) (node (node (node (lf 1597603) (lf 3244321) (lf 8191183113528157863958) (lf 1597603)) (node (lf 12416589993) (lf 1144030862041055237) (lf 12416589993) (lf 12416589993)) (node (lf 1646665) (lf 1135023662652096566) (lf 1646665) (lf 1646665)) (node (lf 15101321437) (lf 120958627897400) (lf 15101321437) (lf 15101321437))) (node (node (lf 112711552868493) (lf 3408215) (lf 7010609512704666730528) (lf 112711552868493)) (node (lf 7010555477762724118670) (lf 131953073193006) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027382927) (lf 8486466160781729382484) (lf 14027382927) (lf 14027382927)) (node (lf 1958125) (lf 7674521151578461880332) (lf 1958125) (lf 1958125))) (node (node (lf 118207768879251) (lf 12080021509) (lf 8191201142220318539824) (lf 118207768879251)) (node (lf 31339772796951) (lf 138553095848026) (lf 31339772796951) (lf 31339772796951)) (node (lf 121510330785989) (lf 1022398488668962828) (lf 121510330785989) (lf 121510330785989)) (node (lf 811091) (lf 5903651735997144842254) (lf 811091) (lf 811091))) (node (node (lf 10551960982613844508686) (lf 1035923580733145134) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 4228309039) (lf 95664222945326) (lf 4228309039) (lf 4228309039)) (node (lf 52232909905947) (lf 1022408385213284378) (lf 52232909905947) (lf 52232909905947)) (node (lf 1711436586065690684) (lf 6789140490831622602772) (lf 1711436586065690684) (lf 1711436586065690684)))) (node (node (node (lf 1237127) (lf 3211569) (lf 990900779739562006) (lf 1237127)) (node (lf 6862972516324592599178) (lf 119855827943514) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14564335817) (lf 8855355991966666555450) (lf 14564335817) (lf 14564335817)) (node (lf 15101206689) (lf 120959030550590) (lf 15101206689) (lf 15101206689))) (node (node (lf 2214731789) (lf 3375457) (lf 990906277968871456) (lf 2214731789)) (node (lf 16174686383) (lf 13690830902) (lf 16174686383) (lf 16174686383)) (node (lf 62128917192781) (lf 9372081013107238862932) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584194661) (lf 990879888347234316) (lf 7584194661) (lf 7584194661))) (node (node (lf 10268893333) (lf 14362001415) (lf 8191291218610912624696) (lf 10268893333)) (node (lf 11511025036863824265240) (lf 139654889193596) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 48934106587159) (lf 1022398488803180558) (lf 48934106587159) (lf 48934106587159)) (node (lf 1859795) (lf 6936714440123032567822) (lf 1859795) (lf 1859795))) (node (node (lf 8338730055520019054755) (lf 1144013270325116980) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12685090993) (lf 8265105211006091182126) (lf 12685090993) (lf 12685090993)) (node (lf 9224362949183415074970) (lf 1130500274231050272) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 17114783935) (lf 7231952420594004721684) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 1253509) (lf 3473723) (lf 8191147086930162090010) (lf 1253509)) (node (lf 103915728511117) (lf 139646903238756) (lf 103915728511117) (lf 103915728511117)) (node (lf 1679437) (lf 1008908577824047162) (lf 1679437) (lf 1679437)) (node (lf 108203214782563297027211302) (lf 972891875365814352) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1543675923) (lf 3482023) (lf 7674692301558441803812) (lf 1543675923)) (node (lf 12148170915) (lf 126456320278586) (lf 12148170915) (lf 12148170915)) (node (lf 132506252353741) (lf 9372026971011221946454) (lf 132506252353741) (lf 132506252353741)) (node (lf 1957999) (lf 8191183108030599725068) (lf 1957999) (lf 1957999))) (node (node (lf 6107389979) (lf 16912449541) (lf 8191327250706466537534) (lf 6107389979)) (node (lf 105015911276715) (lf 954857685714108460) (lf 105015911276715) (lf 105015911276715)) (node (lf 119311441649815) (lf 1022399588717477908) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980549813) (lf 7010609502809062080526) (lf 16980549813) (lf 16980549813))) (node (node (lf 810742502000967812) (lf 139646903238710) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14161584323) (lf 9298194936729743179822) (lf 14161584323) (lf 14161584323)) (node (lf 1826911) (lf 1022420480512458788) (lf 1826911) (lf 1826911)) (node (lf 3326211) (lf 7010456384819777716246) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1204357) (lf 3227925) (lf 6789194535126662774806) (lf 1204357)) (node (lf 335911) (lf 112159112331340) (lf 335911) (lf 335911)) (node (lf 56630687899719) (lf 918836583665713206) (lf 56630687899719) (lf 56630687899719)) (node (lf 17114587351) (lf 1022431476434206768) (lf 17114587351) (lf 17114587351))) (node (node (lf 13624270987) (lf 3375437) (lf 7010555469509138186272) (lf 13624270987)) (node (lf 91277957943850287122137102) (lf 138550008840236) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130306960629901) (lf 9298167931624653324364) (lf 130306960629901) (lf 130306960629901)) (node (lf 909421) (lf 7010402336126691033100) (lf 909421) (lf 909421))) (node (node (lf 99516071190675) (lf 3539325) (lf 990896382766727206) (lf 99516071190675)) (node (lf 101716973625493) (lf 139652204838996) (lf 101716973625493) (lf 101716973625493)) (node (lf 14698569923) (lf 9372081019704308629600) (lf 14698569923) (lf 14698569923)) (node (lf 16175177937) (lf 5903633721598635327502) (lf 16175177937) (lf 16175177937))) (node (node (lf 6375858209) (lf 1080958477495304236) (lf 6375858209) (lf 6375858209)) (node (lf 12685058221) (lf 9298239971626505338924) (lf 12685058221) (lf 12685058221)) (node (lf 103971162662587912732344344) (lf 1022425977131155478) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1024123) (lf 990874391325884436) (lf 1024123) (lf 1024123)))) (node (node (node (lf 172037) (lf 3195173) (lf 7674692293861860409366) (lf 172037)) (node (lf 3959808043) (lf 1008923973335646294) (lf 3959808043) (lf 3959808043)) (node (lf 598087) (lf 1080983764853276726) (lf 598087) (lf 598087)) (node (lf 15101321425) (lf 1022424880169648188) (lf 15101321425) (lf 15101321425))) (node (node (lf 918828891447050372) (lf 3211609) (lf 7305766425083811184672) (lf 918828891447050372)) (node (lf 8781505959783715618958) (lf 102266661453876) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14966939847) (lf 9298140914424935563348) (lf 14966939847) (lf 14966939847)) (node (lf 1941675) (lf 5903651734897633214476) (lf 1941675) (lf 1941675))) (node (node (lf 117657878806662) (lf 442373) (lf 7305793455477668479024) (lf 117657878806662)) (node (lf 31339772698647) (lf 131956428636256) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510599237781) (lf 1022407284762116108) (lf 121510599237781) (lf 121510599237781)) (node (lf 2023669) (lf 7969687072256372719630) (lf 2023669) (lf 2023669))) (node (node (lf 6509830161) (lf 98964972421172) (lf 6509830161) (lf 6509830161)) (node (lf 12819325103) (lf 8043618181331607306286) (lf 12819325103) (lf 12819325103)) (node (lf 12765696389844702937114) (lf 1130507970409906202) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 16980549853) (lf 7969732111551181389844) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 204817) (lf 3375413) (lf 8191327228716233981974) (lf 204817)) (node (lf 33538393350157) (lf 123154228609120) (lf 33538393350157) (lf 33538393350157)) (node (lf 6107537483) (lf 8855392020763685584954) (lf 6107537483) (lf 6107537483)) (node (lf 811075) (lf 1022431477776384068) (lf 811075) (lf 811075))) (node (node (lf 5436088337) (lf 3375461) (lf 999920074293493792) (lf 5436088337)) (node (lf 16174686381) (lf 15033172022) (lf 16174686381) (lf 16174686381)) (node (lf 12396644407632368042000) (lf 9298140915524447191126) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8389501029) (lf 7231862344203410636812) (lf 8389501029) (lf 8389501029))) (node (node (lf 10805780629) (lf 15033475168) (lf 7674701321951836094524) (lf 10805780629)) (node (lf 1531963) (lf 7822230229749414133804) (lf 1531963) (lf 1531963)) (node (lf 52232641372183) (lf 1022407284896333838) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007157) (lf 8191102044336818536462) (lf 2007157) (lf 2007157))) (node (node (lf 55528894341157) (lf 116557158711350) (lf 55528894341157) (lf 55528894341157)) (node (lf 1548465) (lf 8265123225404600696878) (lf 1548465) (lf 1548465)) (node (lf 121510733455565) (lf 1130507970812559392) (lf 121510733455565) (lf 121510733455565)) (node (lf 9408965512754617893054) (lf 7231970434992514236436) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1384593) (lf 3309885) (lf 7305766421785276301338) (lf 1384593)) (node (lf 130304812884109) (lf 1135033558995271782) (lf 130304812884109) (lf 130304812884109)) (node (lf 12249124497688531386436) (lf 1080966172667314234) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1071983720075411622) (lf 138003474939984) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 10134659219) (lf 3506547) (lf 7969849213937586257956) (lf 10134659219)) (node (lf 837768498751226002) (lf 116561923440716) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 8855446076609772716176) (lf 9298167939321234718810) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 7449927727) (lf 8191210129628363997196) (lf 7449927727) (lf 7449927727))) (node (node (lf 120409073868939) (lf 17046683653) (lf 990910678431367236) (lf 120409073868939)) (node (lf 9224227824150620029082) (lf 8043744281021662281772) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122609976533143) (lf 1022413882368851988) (lf 122609976533143) (lf 122609976533143)) (node (lf 974951) (lf 7674701296663068655630) (lf 974951) (lf 974951))) (node (node (lf 30239724199971) (lf 954865384510095418) (lf 30239724199971) (lf 30239724199971)) (node (lf 46734412128323) (lf 9371783757939645825076) (lf 46734412128323) (lf 46734412128323)) (node (lf 69825498701911) (lf 972867686110003236) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178761) (lf 6493974572352735019030) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 90119) (lf 3326217) (lf 7674566193072293806102) (lf 90119)) (node (lf 88859811120685952419553286) (lf 102261292744709) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 97926681079912863791333380) (lf 9298122882434240004148) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8523604059) (lf 1022418281623388198) (lf 8523604059) (lf 8523604059))) (node (node (lf 7379454317793767374980) (lf 3178821) (lf 990906277566218266) (lf 7379454317793767374980)) (node (lf 8707709974640019669132) (lf 98967589650476) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724082829) (lf 9372026955618059157562) (lf 114912724082829) (lf 114912724082829)) (node (lf 6913040457) (lf 999917871176597592) (lf 6913040457) (lf 6913040457))) (node (node (lf 12013723795) (lf 3424633) (lf 990906278237306916) (lf 12013723795)) (node (lf 33538930286613) (lf 126457528238156) (lf 33538930286613) (lf 33538930286613)) (node (lf 6107619411) (lf 9298194960918998990938) (lf 6107619411) (lf 6107619411)) (node (lf 17114718439) (lf 990910674673270796) (lf 17114718439) (lf 17114718439))) (node (node (lf 981886983751221386) (lf 810742499852582956) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 33539064504365) (lf 9371909854331165917228) (lf 33539064504365) (lf 33539064504365)) (node (lf 9076798002144061571222) (lf 1022431474555158548) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8523800631) (lf 8191237152325639897102) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1335431) (lf 3211543) (lf 990888685111476246) (lf 1335431)) (node (lf 401449) (lf 1135019265344110668) (lf 401449) (lf 401449)) (node (lf 14430052551) (lf 102261292744758) (lf 14430052551) (lf 14430052551)) (node (lf 53332689952801) (lf 1022421581366280248) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 42334217707533) (lf 3260753) (lf 6936804522011184791584) (lf 42334217707533)) (node (lf 97318524477583) (lf 112161863598126) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854107422429315212) (lf 9371981929517390020684) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1007727) (lf 8191020978444014092300) (lf 1007727) (lf 1007727))) (node (node (lf 954846693886673028) (lf 3473791) (lf 6936804530807277813808) (lf 954846693886673028)) (node (lf 9002857885867424759972) (lf 131955757547606) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48933972254741) (lf 1144046255204073572) (lf 48933972254741) (lf 48933972254741)) (node (lf 974965) (lf 7010438366023221690382) (lf 974965) (lf 974965))) (node (node (lf 6375563279) (lf 918829990421299246) (lf 6375563279) (lf 6375563279)) (node (lf 1564735) (lf 9297969756748374245422) (lf 1564735) (lf 1564735)) (node (lf 1008925627905638600) (lf 124809334931478) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 2089211) (lf 6493974571253223391252) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1351813) (lf 3227943) (lf 7674701301061115166742) (lf 1351813)) (node (lf 12550774955) (lf 1080981567239487574) (lf 12550774955) (lf 12550774955)) (node (lf 663625) (lf 139646433263670) (lf 663625) (lf 663625)) (node (lf 123709890961569) (lf 1022439173821022268) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 11745222795) (lf 3359067) (lf 7305793446681575456800) (lf 11745222795)) (node (lf 11215841098488869093392) (lf 123157382692916) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 999913480043151502) (lf 9298167936022699835476) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1859787) (lf 6125039685380314759180) (lf 1859787) (lf 1859787))) (node (node (lf 5972893719) (lf 12483338298) (lf 7010609525898806263864) (lf 5972893719)) (node (lf 93696104730989123407855638) (lf 16912449636) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002018649834406084) (lf 1022421578413490188) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056439) (lf 6936696425724523053070) (lf 2056439) (lf 2056439))) (node (node (lf 2886000675) (lf 963869285229969460) (lf 2886000675) (lf 2886000675)) (node (lf 12819341473) (lf 8265060175009817395246) (lf 12819341473) (lf 12819341473)) (node (lf 121510733439131) (lf 1022435873004388378) (lf 121510733439131) (lf 121510733439131)) (node (lf 14093884496544902529118) (lf 6789194534027151147028) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 598057) (lf 3473719) (lf 7674566195271317061658) (lf 598057)) (node (lf 97318390292645) (lf 1135030260326170720) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698520779) (lf 8855401027962940342330) (lf 14698520779) (lf 14698520779)) (node (lf 7315693605) (lf 1130525565414785092) (lf 7315693605) (lf 7315693605))) (node (node (lf 14026940559) (lf 3342697) (lf 6936804524210208047140) (lf 14026940559)) (node (lf 1466419) (lf 17046683702) (lf 1466419) (lf 1466419)) (node (lf 16174948557) (lf 9371954913417183887446) (lf 16174948557) (lf 16174948557)) (node (lf 7315497005) (lf 6789194529629104635916) (lf 7315497005) (lf 7315497005))) (node (node (lf 14564139161) (lf 1106020) (lf 990906279847919676) (lf 14564139161)) (node (lf 94905178124558541550600218) (lf 94564711317548) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 103367511432038389123694614) (lf 1022421578547707918) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8389566565) (lf 990888684574605326) (lf 8389566565) (lf 8389566565))) (node (node (lf 95119098552483) (lf 6711328773) (lf 95119098552483) (lf 95119098552483)) (node (lf 1450145) (lf 8486511175887282241582) (lf 1450145) (lf 1450145)) (node (lf 139103053717709) (lf 1022435873407041568) (lf 139103053717709) (lf 139103053717709)) (node (lf 2072817) (lf 8191210134026410508308) (lf 2072817) (lf 2072817))))) (node (node (node (node (lf 155659) (lf 3293453) (lf 6789140491931134230550) (lf 155659)) (node (lf 1035920284480454790) (lf 1080966174210916410) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 117111747322053) (lf 9298140896832749518900) (lf 117111747322053) (lf 117111747322053)) (node (lf 140202833862875) (lf 1022435873809694758) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 2885787659) (lf 3293509) (lf 999920073890840602) (lf 2885787659)) (node (lf 34637904994343) (lf 116559775957036) (lf 34637904994343) (lf 34637904994343)) (node (lf 130306155323589) (lf 8265096220299510841420) (lf 130306155323589) (lf 130306155323589)) (node (lf 843817) (lf 138003609256030) (lf 843817) (lf 843817))) (node (node (lf 7748434236364146507923) (lf 3219847) (lf 8191147093527231856678) (lf 7748434236364146507923)) (node (lf 93091568025198314593337364) (lf 117661971955796) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430150867) (lf 1035951066443448416) (lf 14430150867) (lf 14430150867)) (node (lf 17114718383) (lf 5903624714399380570126) (lf 17114718383) (lf 17114718383))) (node (node (lf 4228128795) (lf 918828890909671468) (lf 4228128795) (lf 4228128795)) (node (lf 1423171021246464044) (lf 8486511174787770613804) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1777753) (lf 1130525562193559572) (lf 1777753) (lf 1777753)) (node (lf 17114783959) (lf 8191327224318187470862) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1597579) (lf 3522847) (lf 7674674279463350894614) (lf 1597579)) (node (lf 12416524455) (lf 116557158842452) (lf 12416524455) (lf 12416524455)) (node (lf 127008023044291) (lf 1135019264605519926) (lf 127008023044291) (lf 127008023044291)) (node (lf 1585320401457250336) (lf 1022425979412856888) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 9887797121270329483268) (lf 3473749) (lf 7969822190140798730272) (lf 9887797121270329483268)) (node (lf 105015105904783) (lf 123156980039726) (lf 105015105904783) (lf 105015105904783)) (node (lf 14027415695) (lf 8043744303011894837332) (lf 14027415695) (lf 14027415695)) (node (lf 811051) (lf 6493929530858903093260) (lf 811051) (lf 811051))) (node (node (lf 3691175955) (lf 11543085063) (lf 990893084902883376) (lf 3691175955)) (node (lf 9002857885867424645268) (lf 14630551642) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12544308436063486509076) (lf 9372081028500401651824) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 974947) (lf 7969669057857863204878) (lf 974947) (lf 974947))) (node (node (lf 6375858199) (lf 1008901983103090734) (lf 6375858199) (lf 6375858199)) (node (lf 4228341807) (lf 963865983540707374) (lf 4228341807) (lf 4228341807)) (node (lf 1008925627905540248) (lf 1022405086678351898) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1711436586065756268) (lf 990879888884105236) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 319495) (lf 3457325) (lf 990899680227917846) (lf 319495)) (node (lf 11745452171) (lf 119853479051269) (lf 11745452171) (lf 11745452171)) (node (lf 14564270279) (lf 7822338323837052616762) (lf 14564270279) (lf 14564270279)) (node (lf 15101272273) (lf 972881979761164350) (lf 15101272273) (lf 15101272273))) (node (node (lf 2214731791) (lf 3490139) (lf 8191237162221244547104) (lf 2214731791)) (node (lf 11879702701) (lf 138550545711156) (lf 11879702701) (lf 11879702701)) (node (lf 1071978770662473870) (lf 9371981933915436531796) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1663147) (lf 7231844329804901122060) (lf 1663147) (lf 1663147))) (node (node (lf 3825475609) (lf 13691314252) (lf 8191210153817619808312) (lf 3825475609)) (node (lf 3825655849) (lf 139653412798566) (lf 3825655849) (lf 3825655849)) (node (lf 9003002017000365523092) (lf 1022435872064864268) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056419) (lf 7969714093854136991758) (lf 2056419) (lf 2056419))) (node (node (lf 12013838499) (lf 1035926879268028468) (lf 12013838499) (lf 12013838499)) (node (lf 1564857) (lf 8486457132691753697326) (lf 1564857) (lf 1564857)) (node (lf 9224371956933029675210) (lf 1022407286104293408) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 115457101795695841518534718) (lf 7674638249566820237332) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1384583) (lf 3359035) (lf 6494001596149522546714) (lf 1384583)) (node (lf 103915728511141) (lf 131950321729636) (lf 103915728511141) (lf 103915728511141)) (node (lf 1663115) (lf 8855419042361449857082) (lf 1663115) (lf 1663115)) (node (lf 7986864231) (lf 124809335324742) (lf 7986864231) (lf 7986864231))) (node (node (lf 14027071633) (lf 3285391) (lf 7969822192339821985828) (lf 14027071633)) (node (lf 3959873587) (lf 119859250413626) (lf 3959873587) (lf 3959873587)) (node (lf 16175079633) (lf 8855473100950141190230) (lf 16175079633) (lf 16175079633)) (node (lf 16980484269) (lf 8191147079233580695564) (lf 16980484269) (lf 16980484269))) (node (node (lf 6107127827) (lf 16107217008) (lf 990906279982137406) (lf 6107127827)) (node (lf 105016045559963) (lf 9371864818334892130348) (lf 105016045559963) (lf 105016045559963)) (node (lf 135804653084887) (lf 1022435872199081998) (lf 135804653084887) (lf 135804653084887)) (node (lf 7852564533) (lf 7969822180245194080270) (lf 7852564533) (lf 7852564533))) (node (node (lf 6641602578041397330052) (lf 131950321729590) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97322144410151951708749891) (lf 1080959575597547566) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1135030266232520908) (lf 1022408385884373028) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3162371) (lf 6493947550754970746902) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 548883) (lf 3293455) (lf 7010510428015306260502) (lf 548883)) (node (lf 2751782949) (lf 963882479369502796) (lf 2751782949) (lf 2751782949)) (node (lf 954875284410613892) (lf 1135006070466183220) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 14967070935) (lf 1022421580829409328) (lf 14967070935) (lf 14967070935))) (node (node (lf 13624254603) (lf 3227975) (lf 990882088712699936) (lf 13624254603)) (node (lf 34637770711055) (lf 11543543852) (lf 34637770711055) (lf 34637770711055)) (node (lf 130306155323533) (lf 8486466156383682871372) (lf 130306155323533) (lf 130306155323533)) (node (lf 925769) (lf 6051171644292049518604) (lf 925769) (lf 925769))) (node (node (lf 10182981044251920580612) (lf 3441021) (lf 990895283255083046) (lf 10182981044251920580612)) (node (lf 101716973740181) (lf 126458065109076) (lf 101716973740181) (lf 101716973740181)) (node (lf 14698602707) (lf 9298194964217533874272) (lf 14698602707) (lf 14698602707)) (node (lf 13577312605488510795824) (lf 990873291411587086) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 6375612439) (lf 981879285692973100) (lf 6375612439) (lf 6375612439)) (node (lf 103916399665325) (lf 8855473077860397006892) (lf 103916399665325) (lf 103916399665325)) (node (lf 6510288981) (lf 1022413882503069718) (lf 6510288981) (lf 6510288981)) (node (lf 974905) (lf 6789077440436839301140) (lf 974905) (lf 974905)))) (node (node (node (lf 7158066364012550996100) (lf 3277089) (lf 7010609507207108591638) (lf 7158066364012550996100)) (node (lf 1400875) (lf 1144030862511161428) (lf 1400875) (lf 1400875)) (node (lf 4899528773) (lf 1035945568885194806) (lf 4899528773) (lf 4899528773)) (node (lf 123710025212065) (lf 124809335210040) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 774698310208405636) (lf 3424599) (lf 990895282852429856) (lf 774698310208405636)) (node (lf 8781505959783715651750) (lf 138550143057966) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040845521) (lf 9298122900026426048596) (lf 16040845521) (lf 16040845521)) (node (lf 1941731) (lf 7969669056758351577100) (lf 1941731) (lf 1941731))) (node (node (lf 83573018345606) (lf 12080685108) (lf 7969849220534656024624) (lf 83573018345606)) (node (lf 34638441930791) (lf 139652607492186) (lf 34638441930791) (lf 34638441930791)) (node (lf 121510330785941) (lf 1022399588180606988) (lf 121510330785941) (lf 121510330785941)) (node (lf 811059) (lf 6125012664882062114830) (lf 811059) (lf 811059))) (node (node (lf 10551960982613441822734) (lf 1080959577006932014) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 69823216672815) (lf 1035923578652377134) (lf 69823216672815) (lf 69823216672815)) (node (lf 50033349713947) (lf 1022413882771505178) (lf 50033349713947) (lf 50033349713947)) (node (lf 14020088513050675347516) (lf 7010501419716539875348) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1368199) (lf 3244337) (lf 990906277297782806) (lf 1368199)) (node (lf 1417261) (lf 1035947769988956250) (lf 1417261) (lf 1417261)) (node (lf 972891882211819716) (lf 9298077849736501100602) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 8302034753247350751392) (lf 1022439173955239998) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 3288473613) (lf 3408225) (lf 8191291205416773091360) (lf 3288473613)) (node (lf 11879686313) (lf 14227767350) (lf 11879686313) (lf 11879686313)) (node (lf 53331750395921) (lf 8265123247394833252438) (lf 53331750395921) (lf 53331750395921)) (node (lf 8389533805) (lf 8191075021639542636556) (lf 8389533805) (lf 8389533805))) (node (node (lf 10805780631) (lf 14362402902) (lf 990910677626060856) (lf 10805780631)) (node (lf 12416622761) (lf 8264925065921484406828) (lf 12416622761) (lf 12416622761)) (node (lf 52232775721031) (lf 1022399588314824718) (lf 52232775721031) (lf 52232775721031)) (node (lf 1859763) (lf 7969732108252646506510) (lf 1859763) (lf 1859763))) (node (node (lf 1351717) (lf 102263507337270) (lf 1351717) (lf 1351717)) (node (lf 12685090977) (lf 963865984480493614) (lf 12685090977) (lf 12685090977)) (node (lf 9224371956382669815962) (lf 1022418281220735008) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17114718431) (lf 7674674278363839266836) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 1384581) (lf 3506491) (lf 7010591495007622332442) (lf 1384581)) (node (lf 130304007577741) (lf 139647037456484) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388921869) (lf 8855446063959214129210) (lf 44535388921869) (lf 44535388921869)) (node (lf 135805726941383) (lf 1022435876628267088) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1812111379) (lf 3359091) (lf 7969840206738331500580) (lf 1812111379)) (node (lf 12148170899) (lf 131953878499386) (lf 12148170899) (lf 12148170899)) (node (lf 132505178579089) (lf 9372081014206750490710) (lf 132505178579089) (lf 132505178579089)) (node (lf 8523751535) (lf 7010609501709550452748) (lf 8523751535) (lf 8523751535))) (node (node (lf 50031738707987) (lf 16912523388) (lf 999920076306759742) (lf 50031738707987)) (node (lf 105015911276699) (lf 8855392013067104190508) (lf 105015911276699) (lf 105015911276699)) (node (lf 135804250415255) (lf 1022405086275698708) (lf 135804250415255) (lf 135804250415255)) (node (lf 16443416757) (lf 990895281644470286) (lf 16443416757) (lf 16443416757))) (node (node (lf 810742502202318980) (lf 918836587491065914) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 14161600707) (lf 9298239972726016966702) (lf 14161600707) (lf 14161600707)) (node (lf 53332690034775) (lf 1022424878559035428) (lf 53332690034775) (lf 53332690034775)) (node (lf 3416479) (lf 7674539171474529533974) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335429) (lf 3277077) (lf 7010555464011580047382) (lf 1335429)) (node (lf 3288670245) (lf 1035940073407561804) (lf 3288670245) (lf 3288670245)) (node (lf 12027664485213765386246) (lf 954865381221548086) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1144037465621479638) (lf 1022435874480783408) (lf 1144037465621479638) (lf 1144037465621479638))) (node (node (lf 11476885643) (lf 3457357) (lf 7674638256163890004000) (lf 11476885643)) (node (lf 91277957943849737030778894) (lf 139649520484396) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8707854109071898132676) (lf 1035940071327170636) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 893027) (lf 7674485122781442850828) (lf 893027) (lf 893027))) (node (node (lf 117108257235091) (lf 3359103) (lf 8191210143922015158310) (lf 117108257235091)) (node (lf 134702591025301) (lf 119861129461846) (lf 134702591025301) (lf 134702591025301)) (node (lf 14698569875) (lf 1080990361923141732) (lf 14698569875) (lf 14698569875)) (node (lf 16175177905) (lf 6124994650483552600078) (lf 16175177905) (lf 16175177905))) (node (node (lf 1812127759) (lf 1135001673023848492) (lf 1812127759) (lf 1812127759)) (node (lf 16980091061) (lf 9372026947921477763116) (lf 16980091061) (lf 16980091061)) (node (lf 123709622509781) (lf 1022431474689376278) (lf 123709622509781) (lf 123709622509781)) (node (lf 1040507) (lf 8191029990041315360788) (lf 1040507) (lf 1040507)))) (node (node (node (lf 303109) (lf 3227941) (lf 990895282181341206) (lf 303109)) (node (lf 3959775267) (lf 117656670470230) (lf 3959775267) (lf 3959775267)) (node (lf 5436416069) (lf 1135026961187029046) (lf 5436416069) (lf 5436416069)) (node (lf 123710025113761) (lf 1022431477239513148) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 918828891648401540) (lf 3227993) (lf 7674701306558673305632) (lf 918828891648401540)) (node (lf 8781505959233624260750) (lf 112162266251316) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14966939791) (lf 9371927890719907987540) (lf 14966939791) (lf 14966939791)) (node (lf 1958115) (lf 7010456379322219577356) (lf 1958115) (lf 1958115))) (node (node (lf 1253401) (lf 1089590) (lf 7674728336952530599984) (lf 1253401)) (node (lf 34638307680279) (lf 138553498501216) (lf 34638307680279) (lf 34638307680279)) (node (lf 134704738771141) (lf 1022408384273760268) (lf 134704738771141) (lf 134704738771141)) (node (lf 2056437) (lf 990876589946519566) (lf 2056437) (lf 2056437))) (node (node (lf 1297089471455625232) (lf 837768495663366196) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 17114325179) (lf 8264979110216524578862) (lf 17114325179) (lf 17114325179)) (node (lf 12765696388194831515674) (lf 1022424877887946778) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 16980484317) (lf 990882087907393556) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 335889) (lf 3424565) (lf 999920073622405142) (lf 335889)) (node (lf 33538124849165) (lf 123154362826848) (lf 33538124849165) (lf 33538124849165)) (node (lf 6107521091) (lf 9298113878533520130106) (lf 6107521091) (lf 6107521091)) (node (lf 811043) (lf 1130517868833275972) (lf 811043) (lf 811043))) (node (node (lf 5436219409) (lf 3424613) (lf 6789194542823244169252) (lf 5436219409)) (node (lf 132503030833297) (lf 819254) (lf 132503030833297) (lf 132503030833297)) (node (lf 12396716465226405969936) (lf 9371927891819419615318) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 7315693645) (lf 7305649320498383061004) (lf 7315693645) (lf 7315693645))) (node (node (lf 12416393365) (lf 15033171975) (lf 7969849227131725791292) (lf 12416393365)) (node (lf 34638710399003) (lf 7896017206044386557996) (lf 34638710399003) (lf 34638710399003)) (node (lf 103367511432038939215151174) (lf 1022408384407977998) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1024117) (lf 6789194530728616263694) (lf 1024117) (lf 1024117))) (node (node (lf 88253503491431971867082756) (lf 117656670355510) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1548449) (lf 981880382990008366) (lf 1548449) (lf 1548449)) (node (lf 139103053766869) (lf 1022424878290599968) (lf 139103053766869) (lf 139103053766869)) (node (lf 2089213) (lf 7674692292762348781588) (lf 2089213) (lf 2089213)))) (node (node (node (lf 1646737) (lf 3350935) (lf 7674701303260138422298) (lf 1646737)) (node (lf 6936768500368374268044) (lf 1144040757645852677) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12249124497688531386380) (lf 1144016568390025274) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1108012517094375590) (lf 1022439175163199568) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 10403094675) (lf 3539315) (lf 990896382632509476) (lf 10403094675)) (node (lf 1482805) (lf 117661435084876) (lf 1482805) (lf 1482805)) (node (lf 1728595) (lf 9371954915616207143002) (lf 1728595) (lf 1728595)) (node (lf 8523735087) (lf 7674728317161321299980) (lf 8523735087) (lf 8523735087))) (node (node (lf 102264984453258) (lf 17046741118) (lf 999920076709412932) (lf 102264984453258)) (node (lf 9224227824150619963546) (lf 8265105209906579554348) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 135804653068439) (lf 1022418280415428628) (lf 135804653068439) (lf 135804653068439)) (node (lf 974935) (lf 7969849201842958352398) (lf 974935) (lf 974935))) (node (node (lf 56628540203047) (lf 963872580610506757) (lf 56628540203047) (lf 56628540203047)) (node (lf 55531042021443) (lf 8855392017465150701620) (lf 55531042021443) (lf 55531042021443)) (node (lf 6510338135) (lf 1022435873675477028) (lf 6510338135) (lf 6510338135)) (node (lf 3211529) (lf 6789122477532624715798) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 155655) (lf 3195149) (lf 7969714098252183502870) (lf 155655)) (node (lf 127005338427555) (lf 102263507681338) (lf 127005338427555) (lf 127005338427555)) (node (lf 97926681115941660810297348) (lf 8265123228703135580212) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8523604055) (lf 1022424878693253158) (lf 8523604055) (lf 8523604055))) (node (node (lf 1138699) (lf 3195205) (lf 8191291202118238208026) (lf 1138699)) (node (lf 8707709976289488437388) (lf 11543167020) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121509793849541) (lf 9372080998813587701818) (lf 121509793849541) (lf 121509793849541)) (node (lf 6913040425) (lf 1022439175700070488) (lf 6913040425) (lf 6913040425))) (node (node (lf 14161207443) (lf 3449251) (lf 999920074561929252) (lf 14161207443)) (node (lf 31339638464533) (lf 131955086458956) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839151171) (lf 9371981937213971415130) (lf 5839151171) (lf 5839151171)) (node (lf 1958119) (lf 999920072951316492) (lf 1958119) (lf 1958119))) (node (node (lf 981886983751221386) (lf 810742494416699399) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 68723570860085) (lf 8265123224305089069100) (lf 68723570860085) (lf 68723570860085)) (node (lf 9076770979996205891734) (lf 1130517865612050452) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986798647) (lf 7969930266636251168782) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1597575) (lf 3326231) (lf 8191147084731138834454) (lf 1597575)) (node (lf 466985) (lf 1144026463994478597) (lf 466985) (lf 466985)) (node (lf 127008023060679) (lf 1135009369000722486) (lf 127008023060679) (lf 127008023060679)) (node (lf 53332287299617) (lf 1130507972423172152) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 9887652990688889487364) (lf 3342673) (lf 7010591498306157215776) (lf 9887652990688889487364)) (node (lf 105015240155279) (lf 116559910174766) (lf 105015240155279) (lf 105015240155279)) (node (lf 8707854109071898083468) (lf 9298239989218691383372) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 909387) (lf 5682272791614206427148) (lf 909387) (lf 909387))) (node (node (lf 954862087049461892) (lf 3506559) (lf 7010591507102250238000) (lf 954862087049461892)) (node (lf 9002857885867424759956) (lf 138552827412566) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12544308436063486623812) (lf 9298240003512342544486) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 958563) (lf 7231799294908138962958) (lf 958563) (lf 958563))) (node (node (lf 6375858203) (lf 954858787440328750) (lf 6375858203) (lf 6375858203)) (node (lf 34638576148527) (lf 837765192095285294) (lf 34638576148527) (lf 34638576148527)) (node (lf 8265118743802991411352) (lf 138003474464790) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 2056411) (lf 6789122476433113088020) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1613957) (lf 3309863) (lf 7969849206241004863510) (lf 1613957)) (node (lf 11611234443) (lf 1135024762768031830) (lf 11611234443) (lf 11611234443)) (node (lf 729161) (lf 1144040757645852726) (lf 729161) (lf 729161)) (node (lf 15101305041) (lf 1022424880303865918) (lf 15101305041) (lf 15101305041))) (node (node (lf 783705509597364358) (lf 3391835) (lf 7674728328156437577760) (lf 783705509597364358)) (node (lf 91882494582086001678942224) (lf 12080414772) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1071971074081079438) (lf 9371954912317672259668) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1859755) (lf 6493974566855176880140) (lf 1859755) (lf 1859755))) (node (node (lf 2214797333) (lf 12482723847) (lf 7231970454783723536440) (lf 2214797333)) (node (lf 93696104730988573316399126) (lf 17046683748) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8117540287063797563540) (lf 1022424876948422668) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2023651) (lf 7010483402019495477262) (lf 2023651) (lf 2023651))) (node (node (lf 87650737709102135901454371) (lf 981883683739484212) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1564861) (lf 918829988206706734) (lf 1564861) (lf 1564861)) (node (lf 121510733373595) (lf 124809334964250) (lf 121510733373595) (lf 121510733373595)) (node (lf 14093884496544902529086) (lf 6936768486617095995412) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 79791760605869320014184452) (lf 3178809) (lf 7969714100451206758426) (lf 79791760605869320014184452)) (node (lf 97318390292621) (lf 1135030260460388448) (lf 97318390292621) (lf 97318390292621)) (node (lf 13758980235) (lf 9298122885732774887482) (lf 13758980235) (lf 13758980235)) (node (lf 6778560549) (lf 1022431477910601798) (lf 6778560549) (lf 6778560549))) (node (node (lf 10805715085) (lf 3359083) (lf 7010591500505180471332) (lf 10805715085)) (node (lf 3691421747) (lf 112162668904506) (lf 3691421747) (lf 3691421747)) (node (lf 14027432081) (lf 1035945568885309526) (lf 14027432081) (lf 14027432081)) (node (lf 16175177933) (lf 7231916387398939181068) (lf 16175177933) (lf 16175177933))) (node (node (lf 7969822190145161576596) (lf 15435874311) (lf 990910677894496316) (lf 7969822190145161576596)) (node (lf 94905178115550791936065562) (lf 1144008871808253996) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122610110882003) (lf 1022424877082640398) (lf 122610110882003) (lf 122610110882003)) (node (lf 8389566549) (lf 8191147080333092323342) (lf 8389566549) (lf 8389566549))) (node (node (lf 99517145063587) (lf 8926298166) (lf 99517145063587) (lf 99517145063587)) (node (lf 855787295642878112) (lf 9298167915131978907694) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 9298167940976811344076) (lf 124809335013408) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 2072801) (lf 990910675210141716) (lf 2072801) (lf 2072801))))) (node (node (node (node (lf 286731) (lf 3326221) (lf 6936714444521079078934) (lf 286731)) (node (lf 1035923583082487942) (lf 1135009369605242938) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7822338331541218279556) (lf 8486511179185817124916) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15101321431) (lf 124809335062566) (lf 15101321431) (lf 15101321431))) (node (node (lf 9597722763) (lf 3342661) (lf 6789140497428692369440) (lf 9597722763)) (node (lf 26941189316623) (lf 117659287601196) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724033677) (lf 9298113888429124780108) (lf 114912724033677) (lf 114912724033677)) (node (lf 925797) (lf 5534662810227242549260) (lf 925797) (lf 925797))) (node (node (lf 1220629) (lf 3375485) (lf 7010591501604692099110) (lf 1220629)) (node (lf 93091568007182266614972436) (lf 119860995244116) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14698586323) (lf 1080987063388242016) (lf 14698586323) (lf 14698586323)) (node (lf 1958063) (lf 6124985643284297842702) (lf 1958063) (lf 1958063))) (node (node (lf 6375612443) (lf 954857687928700972) (lf 6375612443) (lf 6375612443)) (node (lf 12685107381) (lf 8855446056262632734764) (lf 12685107381) (lf 12685107381)) (node (lf 53332287348821) (lf 1022401787874983958) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577781975) (lf 999920073085534222) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1335443) (lf 3178785) (lf 7969822184643240591382) (lf 1335443)) (node (lf 11879653541) (lf 1080980467727859796) (lf 11879653541) (lf 11879653541)) (node (lf 15503909063) (lf 1144026463994478646) (lf 15503909063) (lf 15503909063)) (node (lf 12986944728738332016672) (lf 1022431476971077688) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 95117487743115) (lf 3490133) (lf 990893083829141536) (lf 95117487743115)) (node (lf 105015105872015) (lf 11677761582) (lf 105015105872015) (lf 105015105872015)) (node (lf 14966988999) (lf 8265105231896812109908) (lf 14966988999) (lf 14966988999)) (node (lf 614443) (lf 6789077436038792790028) (lf 614443) (lf 614443))) (node (node (lf 5838921751) (lf 11678031918) (lf 7010609521500759752752) (lf 5838921751)) (node (lf 34638441930803) (lf 126458467762266) (lf 34638441930803) (lf 34638441930803)) (node (lf 121510599237843) (lf 124807724097604) (lf 121510599237843) (lf 121510599237843)) (node (lf 974931) (lf 990874390923231246) (lf 974931) (lf 974931))) (node (node (lf 6375858191) (lf 95666437914670) (lf 6375858191) (lf 6375858191)) (node (lf 69823216705583) (lf 981880382318624814) (lf 69823216705583) (lf 69823216705583)) (node (lf 1008925627771322520) (lf 1130491477735243802) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 14020088513050675347516) (lf 8191075026037589147668) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 581639) (lf 3522861) (lf 8191237156723686408214) (lf 581639)) (node (lf 12550758563) (lf 119855693725786) (lf 12550758563) (lf 12550758563)) (node (lf 14027399365) (lf 7896125300132025040954) (lf 14027399365) (lf 14027399365)) (node (lf 123709622460577) (lf 1022435875420307518) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 3288473615) (lf 3539291) (lf 7674737335355692335136) (lf 3288473615)) (node (lf 132503030849709) (lf 139650057355316) (lf 132503030849709) (lf 132503030849709)) (node (lf 1712209) (lf 9298239993616737894484) (lf 1712209) (lf 1712209)) (node (lf 9224444023323630321834) (lf 7305631306099873546252) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5972959257) (lf 14228168788) (lf 7674728341350577111096) (lf 5972959257)) (node (lf 3825655833) (lf 138554572243056) (lf 3825655833) (lf 3825655833)) (node (lf 9003002018649834291348) (lf 124809334849548) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2056403) (lf 990879888481452046) (lf 2056403) (lf 2056403))) (node (node (lf 11476983971) (lf 1080962875541815348) (lf 11476983971) (lf 11476983971)) (node (lf 1564849) (lf 8855392014166615818286) (lf 1564849) (lf 1564849)) (node (lf 9224371956933029675162) (lf 1022408385615937568) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17114783983) (lf 990888684977258516) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 1646727) (lf 3391803) (lf 7010510430214329516058) (lf 1646727)) (node (lf 97318390243469) (lf 131950455947364) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698504387) (lf 9298140900131284402234) (lf 14698504387) (lf 14698504387)) (node (lf 7986798631) (lf 1022439174492110918) (lf 7986798631) (lf 7986798631))) (node (node (lf 14027202705) (lf 3375473) (lf 990893084097576996) (lf 14027202705)) (node (lf 3959840787) (lf 123157785346106) (lf 3959840787) (lf 3959840787)) (node (lf 16174948497) (lf 9371981935014948159574) (lf 16174948497) (lf 16174948497)) (node (lf 15906480301) (lf 7231952416195958210572) (lf 15906480301) (lf 15906480301))) (node (node (lf 3959644171) (lf 16107044871) (lf 8191291221909447508030) (lf 3959644171)) (node (lf 103916399648923) (lf 7896161321232462676012) (lf 103916399648923) (lf 103916399648923)) (node (lf 122610110881943) (lf 124809334865934) (lf 122610110881943) (lf 122610110881943)) (node (lf 7852433461) (lf 990893082621181966) (lf 7852433461) (lf 7852433461))) (node (node (lf 774711505958748292) (lf 138547391594550) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 13356277955) (lf 1144009971320258606) (lf 13356277955) (lf 13356277955)) (node (lf 1135028616763703500) (lf 1022413883442593828) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 3195139) (lf 6789095455934860443670) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178773) (lf 990883187553255446) (lf 77978150488493595035746308)) (node (lf 3288670247) (lf 981896877879017548) (lf 3288670247) (lf 3288670247)) (node (lf 954875284611965060) (lf 9298194940028278063156) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 140202699612375) (lf 1022424879364341808) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 10403045515) (lf 3293511) (lf 6789149504627947126816) (lf 10403045515)) (node (lf 91277957943850287122169894) (lf 126455380754476) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130306960629957) (lf 8486484170782192386124) (lf 130306960629957) (lf 130306960629957)) (node (lf 925737) (lf 6493893502061884063756) (lf 925737) (lf 925737))) (node (node (lf 83418980840614172431630340) (lf 3473789) (lf 8191201136722760400934) (lf 83418980840614172431630340)) (node (lf 103915996995749) (lf 131955623329876) (lf 103915996995749) (lf 103915996995749)) (node (lf 14430134467) (lf 9298240000213807661152) (lf 14430134467) (lf 14430134467)) (node (lf 16175194321) (lf 8191020979543525720078) (lf 16175194321) (lf 16175194321))) (node (node (lf 4228128783) (lf 94566926286892) (lf 4228128783) (lf 4228128783)) (node (lf 139100906021045) (lf 9298194935630231552044) (lf 139100906021045) (lf 139100906021045)) (node (lf 5973385241) (lf 1022418280549646358) (lf 5973385241) (lf 5973385241)) (node (lf 729145) (lf 7010438369321756573716) (lf 729145) (lf 729145)))) (node (node (node (lf 1089541) (lf 3359011) (lf 7231970436092025864214) (lf 1089541)) (node (lf 3154485291) (lf 1144030862041055239) (lf 3154485291) (lf 3154485291)) (node (lf 5436416071) (lf 1080981565829988406) (lf 5436416071) (lf 5436416071)) (node (lf 123710025179345) (lf 1022439173552586808) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 918813498284261508) (lf 3490135) (lf 8191201133424225517600) (lf 918813498284261508)) (node (lf 8781442908838841073806) (lf 139649654702126) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14966988943) (lf 9371909876321398472788) (lf 14966988943) (lf 14966988943)) (node (lf 2056429) (lf 990874390789013516) (lf 2056429) (lf 2056429))) (node (node (lf 963853893275631750) (lf 12080021511) (lf 990896383437815856) (lf 963853893275631750)) (node (lf 34638441930775) (lf 15033204832) (lf 34638441930775) (lf 34638441930775)) (node (lf 121510599237829) (lf 1022401787203895308) (lf 121510599237829) (lf 121510599237829)) (node (lf 679987) (lf 6493947546356924235790) (lf 679987) (lf 679987))) (node (node (lf 1318945) (lf 1135002772535476270) (lf 1318945) (lf 1318945)) (node (lf 8523341879) (lf 1080959575597170734) (lf 8523341879) (lf 8523341879)) (node (lf 12765696389844703002698) (lf 1022418280818081818) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1711436585663037500) (lf 7231862348601457147924) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 1630343) (lf 3260721) (lf 8191291199919214952470) (lf 1630343)) (node (lf 33538393350181) (lf 1080983766262743130) (lf 33538393350181) (lf 33538393350181)) (node (lf 1663051) (lf 9371864826031473524794) (lf 1663051) (lf 1663051)) (node (lf 827491) (lf 1130525565012131902) (lf 827491) (lf 827491))) (node (node (lf 5435957261) (lf 3490145) (lf 990910676015448096) (lf 5435957261)) (node (lf 132503030833321) (lf 14362001462) (lf 132503030833321) (lf 132503030833321)) (node (lf 62127843418129) (lf 981902373222563926) (lf 62127843418129) (lf 62127843418129)) (node (lf 7584194637) (lf 6789140486433576091660) (lf 7584194637) (lf 7584194637))) (node (node (lf 12416393367) (lf 14630838362) (lf 999920075904106552) (lf 12416393367)) (node (lf 12416622745) (lf 9297942734051098345516) (lf 12416622745) (lf 12416622745)) (node (lf 52232775720983) (lf 1022401787338113038) (lf 52232775720983) (lf 52232775720983)) (node (lf 1728691) (lf 8191093037137563779086) (lf 1728691) (lf 1728691))) (node (node (lf 55528894275619) (lf 102263641554998) (lf 55528894275619) (lf 55528894275619)) (node (lf 1548473) (lf 8855401021365870575662) (lf 1548473) (lf 1548473)) (node (lf 123709890978005) (lf 1022420480244023328) (lf 123709890978005) (lf 123709890978005)) (node (lf 17114718399) (lf 990893083023835156) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 1646725) (lf 3522875) (lf 7010609509406131847194) (lf 1646725)) (node (lf 103915460010125) (lf 1080990363332509798) (lf 103915460010125) (lf 103915460010125)) (node (lf 42336231399437) (lf 9298167921729048674362) (lf 42336231399437) (lf 42336231399437)) (node (lf 1108016365720846534) (lf 1130522267685158992) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 3422724115) (lf 3391859) (lf 990895283120865316) (lf 3422724115)) (node (lf 12550824099) (lf 138550948364346) (lf 12550824099) (lf 12550824099)) (node (lf 132506252353737) (lf 1008926170010091610) (lf 132506252353737) (lf 132506252353737)) (node (lf 7584210991) (lf 8191201122429109239820) (lf 7584210991) (lf 7584210991))) (node (node (lf 50031738707979) (lf 16912449543) (lf 7969930296323065118788) (lf 50031738707979)) (node (lf 105015911211163) (lf 9298113870836938735660) (lf 105015911211163) (lf 105015911211163)) (node (lf 122609976631447) (lf 1022407285298987028) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023543) (lf 8191201123528620867598) (lf 2023543) (lf 2023543))) (node (node (lf 1368103) (lf 918836583665713159) (lf 1368103) (lf 1368103)) (node (lf 8338874188302428700867) (lf 9372026949020989390894) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 69825498701915) (lf 1022425978070679588) (lf 69825498701915) (lf 69825498701915)) (node (lf 3514795) (lf 990876590483390486) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597573) (lf 3293461) (lf 7231916392896497319958) (lf 1597573)) (node (lf 3825541157) (lf 1035940073541779532) (lf 3825541157) (lf 3825541157)) (node (lf 12027736542807803314182) (lf 963872580610506806) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1843297) (lf 124809335144496) (lf 1843297) (lf 1843297))) (node (node (lf 13624369291) (lf 3490125) (lf 7969786161343779700768) (lf 13624369291)) (node (lf 97318524510375) (lf 98967723868206) (lf 97318524510375) (lf 97318524510375)) (node (lf 8117504253868195217548) (lf 1080976068271964236) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 893003) (lf 8190993956846249820172) (lf 893003) (lf 893003))) (node (node (lf 117110136283283) (lf 3383707) (lf 8191291208715307974694) (lf 117110136283283)) (node (lf 103915996881045) (lf 123159664394326) (lf 103915996881045) (lf 103915996881045)) (node (lf 1744981) (lf 1135033558256894052) (lf 1744981) (lf 1744981)) (node (lf 132507057660081) (lf 6493929531958414721038) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 4228079639) (lf 810743599364210734) (lf 4228079639) (lf 4228079639)) (node (lf 16980091053) (lf 9372080991117006307372) (lf 16980091053) (lf 16980091053)) (node (lf 119311441764553) (lf 1130517865746268182) (lf 119311441764553) (lf 119311441764553)) (node (lf 1007707) (lf 5903651739295679725588) (lf 1007707) (lf 1007707)))) (node (node (node (lf 565253) (lf 3260709) (lf 8191201127926667378710) (lf 565253)) (node (lf 3959775243) (lf 117654455762951) (lf 3959775243) (lf 3959775243)) (node (lf 5973286981) (lf 1144037459110920246) (lf 5973286981) (lf 5973286981)) (node (lf 15101321377) (lf 1022435875286089788) (lf 15101321377) (lf 15101321377))) (node (node (lf 1171471) (lf 3277145) (lf 7969849211738563002400) (lf 1171471)) (node (lf 1450033) (lf 116560312827956) (lf 1450033) (lf 1450033)) (node (lf 14966907023) (lf 1008922871475208276) (lf 14966907023) (lf 14966907023)) (node (lf 2056431) (lf 990876589812301836) (lf 2056431) (lf 2056431))) (node (node (lf 1677910037) (lf 442375) (lf 990906279042613296) (lf 1677910037)) (node (lf 34638307581975) (lf 139653010145376) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311307415701) (lf 1022413881831981068) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007267) (lf 8191048001141289992206) (lf 2007267) (lf 2007267))) (node (node (lf 15100813457) (lf 918833288956182580) (lf 15100813457) (lf 15100813457)) (node (lf 17114325167) (lf 837765194913890350) (lf 17114325167) (lf 17114325167)) (node (lf 104576584825607806998102042) (lf 1022425977399590938) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16980353213) (lf 6494001592850987663380) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 598033) (lf 3473717) (lf 6493974574551758274586) (lf 598033)) (node (lf 90673421238059478307651620) (lf 1035951068523839584) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6107521035) (lf 9371900854828492554298) (lf 6107521035) (lf 6107521035)) (node (lf 1892579) (lf 1022435875822960708) (lf 1892579) (lf 1892579))) (node (node (lf 9731956877) (lf 3457381) (lf 6936768495413189017636) (lf 9731956877)) (node (lf 16174686377) (lf 15435874358) (lf 16174686377) (lf 16174686377)) (node (lf 12396716473473078722576) (lf 8486511197877514797142) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 7315693613) (lf 7674584201973245181964) (lf 7315693613) (lf 7315693613))) (node (node (lf 14563877013) (lf 15033491552) (lf 990896384243122236) (lf 14563877013)) (node (lf 33539064487963) (lf 8043591158634331406380) (lf 33539064487963) (lf 33539064487963)) (node (lf 103367511432038939215151126) (lf 1022413881966198798) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 958565) (lf 6936768483318561112078) (lf 958565) (lf 958565))) (node (node (lf 88255274378863047984037892) (lf 119855693643830) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12416589985) (lf 8486484154289517969454) (lf 12416589985) (lf 12416589985)) (node (lf 139103053766861) (lf 1022425977802244128) (lf 139103053766861) (lf 139103053766861)) (node (lf 2089201) (lf 990895282047123476) (lf 2089201) (lf 2089201)))) (node (node (node (lf 1384601) (lf 3547567) (lf 7969849208440028119066) (lf 1384601)) (node (lf 8707709976289488486564) (lf 1144040757645852679) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12249124496039062568972) (lf 9298194943326812946490) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 9076870067985174806694) (lf 1130525566220091472) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 12013707411) (lf 3252619) (lf 8191210142822503530532) (lf 12013707411)) (node (lf 31339638579221) (lf 119860458373196) (lf 31339638579221) (lf 31339638579221)) (node (lf 5839167571) (lf 1035947767908565082) (lf 5839167571) (lf 5839167571)) (node (lf 16175194343) (lf 7969876222341210996748) (lf 16175194343) (lf 16175194343))) (node (node (lf 119857170497674) (lf 17046683655) (lf 990910679236673616) (lf 119857170497674)) (node (lf 9224218816401005428890) (lf 963864884968865836) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 135804116066455) (lf 1022420479438716948) (lf 135804116066455) (lf 135804116066455)) (node (lf 974903) (lf 990896381156114446) (lf 974903) (lf 974903))) (node (node (lf 88858040197222780681601030) (lf 963872583764852794) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 55531042054213) (lf 9298113875234985246772) (lf 55531042054213) (lf 55531042054213)) (node (lf 8523620447) (lf 124809335046180) (lf 8523620447) (lf 8523620447)) (node (lf 3227913) (lf 6936696430122569564182) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 286727) (lf 3244301) (lf 990879889018322966) (lf 286727)) (node (lf 783718705347707014) (lf 102261292744711) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 97926681115943860034904068) (lf 981883681524891700) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 123710025195735) (lf 1022425978204897318) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 1006739467) (lf 3227973) (lf 990910675612794906) (lf 1006739467)) (node (lf 1433647) (lf 102266124582956) (lf 1433647) (lf 1433647)) (node (lf 121509793849485) (lf 7896161338824648720460) (lf 121509793849485) (lf 121509793849485)) (node (lf 925799) (lf 1130525566756962392) (lf 925799) (lf 925799))) (node (node (lf 12013756563) (lf 3506553) (lf 6789194543922755797030) (lf 12013756563)) (node (lf 33538661720085) (lf 138552156323916) (lf 33538661720085) (lf 33538661720085)) (node (lf 6107586627) (lf 9298239996915272777818) (lf 6107586627) (lf 6107586627)) (node (lf 16040911023) (lf 5534689832924518449166) (lf 16040911023) (lf 16040911023))) (node (node (lf 2214813719) (lf 94566925910060) (lf 2214813719) (lf 2214813719)) (node (lf 68723570860077) (lf 9298140892434703007788) (lf 68723570860077) (lf 68723570860077)) (node (lf 9076798002144061472918) (lf 1022435872601735188) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986667575) (lf 990906276760911886) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1204363) (lf 3408159) (lf 6936804516513626652694) (lf 1204363)) (node (lf 11342766245) (lf 1144026463994478599) (lf 11342766245) (lf 11342766245)) (node (lf 14430036163) (lf 1144016568389681206) (lf 14430036163) (lf 14430036163)) (node (lf 1585320401457315920) (lf 882806688678707256) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 9887797105876965343236) (lf 3375445) (lf 7231952427191074488352) (lf 9887797105876965343236)) (node (lf 131404458762415) (lf 117659421818926) (lf 131404458762415) (lf 131404458762415)) (node (lf 14027415751) (lf 9372026965513663807564) (lf 14027415751) (lf 14027415751)) (node (lf 909355) (lf 5903633720499123699724) (lf 909355) (lf 909355))) (node (node (lf 954862087250813060) (lf 3539327) (lf 7231952435987167510576) (lf 954862087250813060)) (node (lf 9002839869819446395028) (lf 139652339056726) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12544308436063486623764) (lf 9372026979807314968678) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 958547) (lf 7305586271203111387150) (lf 958547) (lf 958547))) (node (node (lf 4228046863) (lf 963865986695086126) (lf 4228046863) (lf 4228046863)) (node (lf 4228341815) (lf 918829986595913774) (lf 4228341815) (lf 4228341815)) (node (lf 1008925627905638552) (lf 1022439171270885398) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 2056379) (lf 6936696429023057936404) (lf 2056379) (lf 2056379)))) (node (node (node (lf 122887) (lf 3375405) (lf 990896381692985366) (lf 122887)) (node (lf 11745452195) (lf 1135024762163740679) (lf 11745452195) (lf 11745452195)) (node (lf 13490512069) (lf 1135039055815114806) (lf 13490512069) (lf 13490512069)) (node (lf 123709890896033) (lf 1022425979815510078) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1187857) (lf 3440987) (lf 7969876233336327274528) (lf 1187857)) (node (lf 11216124826914795094032) (lf 126455917625396) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1071978771065159822) (lf 1080980466318475348) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 2056395) (lf 6789122472035066576908) (lf 2056395) (lf 2056395))) (node (node (lf 3825410069) (lf 12483354682) (lf 7674692312553558081592) (lf 3825410069)) (node (lf 1515577) (lf 131956831289446) (lf 1515577) (lf 1515577)) (node (lf 9003002018649834406036) (lf 1022425976460066828) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023635) (lf 7231844330904412749838) (lf 2023635) (lf 2023635))) (node (node (lf 11208532131) (lf 1008905281503756340) (lf 11208532131) (lf 11208532131)) (node (lf 12819308721) (lf 9371864819434403758126) (lf 12819308721) (lf 12819308721)) (node (lf 122610245066907) (lf 1022439171539320858) (lf 122610245066907) (lf 122610245066907)) (node (lf 14093884496544902398014) (lf 7010555462912068419604) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1187975) (lf 3277113) (lf 990879889286758426) (lf 1187975)) (node (lf 95119232770189) (lf 126452763508836) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663171) (lf 9371909862027747311674) (lf 1663171) (lf 1663171)) (node (lf 107598678076771388835266596) (lf 1130517868967493702) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 11879456909) (lf 3391851) (lf 7231952429390097743908) (lf 11879456909)) (node (lf 3959857203) (lf 116560715481146) (lf 3959857203) (lf 3959857203)) (node (lf 15101206729) (lf 1080981565830103126) (lf 15101206729) (lf 15101206729)) (node (lf 16175177901) (lf 7674638245168773726220) (lf 16175177901) (lf 16175177901))) (node (node (lf 1269787) (lf 15436144742) (lf 999920076172542012) (lf 1269787)) (node (lf 94905178124557991190806554) (lf 9371783753541599313964) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 119311441748167) (lf 1022425976594284558) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389566517) (lf 7010591488410552565774) (lf 8389566517) (lf 8389566517))) (node (node (lf 99517413499043) (lf 6711328775) (lf 99517413499043) (lf 99517413499043)) (node (lf 1597507) (lf 9371954891426951331886) (lf 1597507) (lf 1597507)) (node (lf 1008927827197329612) (lf 1022439171941974048) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 1974497) (lf 999920073488187412) (lf 1974497) (lf 1974497))))) (node (node (node (node (lf 548875) (lf 3162383) (lf 7674584207470803320854) (lf 548875)) (node (lf 1035923583015338118) (lf 1135009369739460666) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 918844288368394372) (lf 8855446060660679245876) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 140202833862871) (lf 1022418282294476848) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 10403029131) (lf 3162439) (lf 6936714450018637217824) (lf 10403029131)) (node (lf 61026184060967) (lf 119858310889516) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306960662733) (lf 9371900864724097204300) (lf 130306960662733) (lf 130306960662733)) (node (lf 827465) (lf 5682236762817187397644) (lf 827465) (lf 827465))) (node (node (lf 46732801155093) (lf 3391869) (lf 990893084231794726) (lf 46732801155093)) (node (lf 93091568025196665124454420) (lf 123159530176596) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14295916739) (lf 1135030259721994336) (lf 14295916739) (lf 14295916739)) (node (lf 1974385) (lf 6493920524759159963662) (lf 1974385) (lf 1974385))) (node (node (lf 2214780943) (lf 963864884028997637) (lf 2214780943) (lf 2214780943)) (node (lf 12685107373) (lf 9371954890327439704108) (lf 12685107373) (lf 12685107373)) (node (lf 5973401685) (lf 1022405086409916438) (lf 5973401685) (lf 5973401685)) (node (lf 139654554501334) (lf 5682272796012252938260) (lf 139654554501334) (lf 139654554501334)))) (node (node (node (lf 1597587) (lf 3211553) (lf 990893083158052886) (lf 1597587)) (node (lf 12416524453) (lf 1135023663256404052) (lf 12416524453) (lf 12416524453)) (node (lf 8486466154191170060422) (lf 1008922871206674486) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 123710025212121) (lf 1022435875017654328) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 112711552835723) (lf 3359063) (lf 8191183119025716002848) (lf 112711552835723)) (node (lf 131404458745999) (lf 126455514972206) (lf 131404458745999) (lf 131404458745999)) (node (lf 16040730823) (lf 963886875201421396) (lf 16040730823) (lf 16040730823)) (node (lf 109412288176133264657432618) (lf 7010438364923710062604) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 84023517546404981246148614) (lf 11678048302) (lf 990895283926171696) (lf 84023517546404981246148614)) (node (lf 31339772796967) (lf 131956025983066) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311307530437) (lf 1022395190134030348) (lf 119311307530437) (lf 119311307530437)) (node (lf 974899) (lf 8191029986742780477454) (lf 974899) (lf 974899))) (node (node (lf 10551960982613844508694) (lf 95666572132398) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 8523341883) (lf 1008901980485500974) (lf 8523341883) (lf 8523341883)) (node (lf 1794139) (lf 1022407285701640218) (lf 1794139) (lf 1794139)) (node (lf 1711436586065756220) (lf 6493992585651732906004) (lf 1711436586065756220) (lf 1711436586065756220)))) (node (node (node (lf 1171591) (lf 3457327) (lf 7969885235038023893014) (lf 1171591)) (node (lf 12550758539) (lf 119853479051271) (lf 12550758539) (lf 12550758539)) (node (lf 14564270277) (lf 8265060181606887161914) (lf 14564270277) (lf 14564270277)) (node (lf 15101272225) (lf 1130522266477199422) (lf 15101272225) (lf 15101272225))) (node (node (lf 5435957263) (lf 3318163) (lf 7969930276531855818784) (lf 5435957263)) (node (lf 11879702697) (lf 12482723894) (lf 11879702697) (lf 11879702697)) (node (lf 53331750395977) (lf 9372026969911710318676) (lf 53331750395977) (lf 53331750395977)) (node (lf 1941613) (lf 7674566187574735667212) (lf 1941613) (lf 1941613))) (node (node (lf 5973155865) (lf 14228185172) (lf 990899682509619256) (lf 5973155865)) (node (lf 3825639449) (lf 139654083887216) (lf 3825639449) (lf 3825639449)) (node (lf 1761367) (lf 1022439170599796748) (lf 1761367) (lf 1761367)) (node (lf 2056371) (lf 8191075022739054264334) (lf 2056371) (lf 2056371))) (node (node (lf 12013854883) (lf 1135006071070359604) (lf 12013854883) (lf 12013854883)) (node (lf 1564833) (lf 8043744282121173909550) (lf 1564833) (lf 1564833)) (node (lf 9224371956933029609626) (lf 1022413883174158368) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17114783967) (lf 7010591491709087449108) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 1187973) (lf 3440955) (lf 7010555466210603302938) (lf 1187973)) (node (lf 130304007577765) (lf 138547391594596) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698504331) (lf 9371927876426256826426) (lf 14698504331) (lf 14698504331)) (node (lf 6912794663) (lf 1130525565549002822) (lf 6912794663) (lf 6912794663))) (node (node (lf 1204243) (lf 3457393) (lf 7010609514903689986084) (lf 1204243)) (node (lf 12550840499) (lf 12483067962) (lf 12550840499) (lf 12550840499)) (node (lf 132505178579145) (lf 9298239994716249522262) (lf 132505178579145) (lf 132505178579145)) (node (lf 1135039063399170220) (lf 7674674273965792755724) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 6107127819) (lf 16107233392) (lf 990910678028714046) (lf 6107127819)) (node (lf 103916399583387) (lf 8265096202707324796972) (lf 103916399583387) (lf 103916399583387)) (node (lf 135804250415303) (lf 1022439170734014478) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980549845) (lf 8191183109130111352846) (lf 16980549845) (lf 16980549845))) (node (node (lf 810740302977712260) (lf 138546787041287) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 13624713411) (lf 8855473078959908634670) (lf 13624713411) (lf 13624713411)) (node (lf 1135030266232471756) (lf 1022418281489170468) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3227907) (lf 6936669408524805292054) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1138821) (lf 3195157) (lf 8191102048734865047574) (lf 1138821)) (node (lf 3825541159) (lf 981896874993221639) (lf 3825541159) (lf 3825541159)) (node (lf 1630279) (lf 9372080995515052818484) (lf 1630279) (lf 1630279)) (node (lf 17114587355) (lf 1022425978875985968) (lf 17114587355) (lf 17114587355))) (node (node (lf 11476787339) (lf 3342663) (lf 6789194540624220913696) (lf 11476787339)) (node (lf 91277957943850287122169870) (lf 131952938975276) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121509793800333) (lf 1008918473428697164) (lf 121509793800333) (lf 121509793800333)) (node (lf 13282160192310947151912) (lf 6936615359831718608908) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 10182981059645284720644) (lf 3506557) (lf 7969849215037097885734) (lf 10182981059645284720644)) (node (lf 103916265447589) (lf 138552693194836) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430134419) (lf 9372026976508780085344) (lf 14430134419) (lf 14430134419)) (node (lf 16175194289) (lf 5682272792713718054926) (lf 16175194289) (lf 16175194289))) (node (node (lf 6375612431) (lf 1035922481221517356) (lf 6375612431) (lf 6375612431)) (node (lf 139100906021037) (lf 9371981911925203976236) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510288969) (lf 1022424877619511318) (lf 6510288969) (lf 6510288969)) (node (lf 1693418338862694456) (lf 7674521155976508391444) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 106501) (lf 3178789) (lf 7305757412386998288406) (lf 106501)) (node (lf 3959791659) (lf 1008923973201428566) (lf 3959791659) (lf 3959791659)) (node (lf 5973286983) (lf 119853479051318) (lf 5973286983) (lf 5973286983)) (node (lf 15101321433) (lf 1022421581634715708) (lf 15101321433) (lf 15101321433))) (node (node (lf 7527046280383705464964) (lf 3178841) (lf 7231979448788838760480) (lf 7527046280383705464964)) (node (lf 8781505959783715651726) (lf 12080037940) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16040730767) (lf 8486484175180238897236) (lf 16040730767) (lf 16040730767)) (node (lf 1941707) (lf 8191029985643268849676) (lf 1941707) (lf 1941707))) (node (node (lf 117657945956486) (lf 12080701492) (lf 8191210149419573297200) (lf 117657945956486)) (node (lf 65425170178103) (lf 126458870415456) (lf 65425170178103) (lf 65425170178103)) (node (lf 134705007239381) (lf 1022405085738827788) (lf 134705007239381) (lf 134705007239381)) (node (lf 111830139851395718072385586) (lf 7010456380421731205134) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 6509830169) (lf 1144009971790233646) (lf 6509830169) (lf 6509830169)) (node (lf 8523341871) (lf 1144009971319881774) (lf 8523341871) (lf 8523341871)) (node (lf 12765696389844703002650) (lf 1022421579353014298) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 16980549869) (lf 7674584206371291693076) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 204807) (lf 3309873) (lf 990910675344359446) (lf 204807)) (node (lf 26941055082509) (lf 1135026961791287386) (lf 26941055082509) (lf 26941055082509)) (node (lf 5167996995) (lf 8265096210403906191418) (lf 5167996995) (lf 5167996995)) (node (lf 843875) (lf 1022425980218163268) (lf 843875) (lf 843875))) (node (node (lf 3288604689) (lf 3514795) (lf 8191327234213792120864) (lf 3288604689)) (node (lf 11879686289) (lf 14630469686) (lf 11879686289) (lf 11879686289)) (node (lf 62128917192721) (lf 8855419057754612645974) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584194605) (lf 6936714439023520940044) (lf 7584194605) (lf 7584194605))) (node (node (lf 14563877015) (lf 15033171973) (lf 7231979464182001549372) (lf 14563877015)) (node (lf 101716906541208) (lf 810742494550982700) (lf 101716906541208) (lf 101716906541208)) (node (lf 48934106488855) (lf 1022405085873045518) (lf 48934106488855) (lf 48934106488855)) (node (lf 9224480056518695862450) (lf 6936723447322287325198) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 55528894308389) (lf 112159112134710) (lf 55528894308389) (lf 55528894308389)) (node (lf 12685025441) (lf 9298122879135705120814) (lf 12685025441) (lf 12685025441)) (node (lf 123709890977997) (lf 1022421579755667488) (lf 123709890977997) (lf 123709890977997)) (node (lf 17114587327) (lf 7010609506107596963860) (lf 17114587327) (lf 17114587327)))) (node (node (node (lf 1253521) (lf 3244349) (lf 8191201130125690634266) (lf 1253521)) (node (lf 130303739076749) (lf 1135033558861054054) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388872717) (lf 9371954898024021098554) (lf 44535388872717) (lf 44535388872717)) (node (lf 1108016365720846502) (lf 124809335406672) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 3422773267) (lf 3424627) (lf 8191201135623248773156) (lf 3422773267)) (node (lf 12550824083) (lf 139650460008506) (lf 12550824083) (lf 12550824083)) (node (lf 132506252353681) (lf 8855446081551400173658) (lf 132506252353681) (lf 132506252353681)) (node (lf 8523735143) (lf 990896381021896716) (lf 8523735143) (lf 8523735143))) (node (node (lf 120409073868947) (lf 16912539772) (lf 990906280384790596) (lf 120409073868947)) (node (lf 9224227824150620029098) (lf 9371900847131911159852) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 118211661586583) (lf 1022408384810631188) (lf 118211661586583) (lf 118211661586583)) (node (lf 1040503) (lf 7231979438893234110478) (lf 1040503) (lf 1040503))) (node (node (lf 30239724216359) (lf 918836587625283642) (lf 30239724216359) (lf 30239724216359)) (node (lf 1613893) (lf 8855274923874838855732) (lf 1613893) (lf 1613893)) (node (lf 6510338139) (lf 1022431475628900388) (lf 6510338139) (lf 6510338139)) (node (lf 3383707) (lf 8191048005539336503318) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138823) (lf 3326229) (lf 7674638250666331865110) (lf 1138823)) (node (lf 335909) (lf 1080976069681348684) (lf 335909) (lf 335909)) (node (lf 98531217821732469624815622) (lf 981886979388424246) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 53332690018385) (lf 1022439173015715888) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 7453250302387237781643) (lf 3211601) (lf 990888685782564896) (lf 7453250302387237781643)) (node (lf 97318524510351) (lf 11677384750) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707800064226900869260) (lf 1135019264605716556) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 892971) (lf 6493920523659648335884) (lf 892971) (lf 892971))) (node (node (lf 117110136316053) (lf 3408255) (lf 990910676418101286) (lf 117110136316053)) (node (lf 134702859460773) (lf 14362116182) (lf 134702859460773) (lf 134702859460773)) (node (lf 48933972369477) (lf 1144040757645852772) (lf 48933972369477) (lf 48933972369477)) (node (lf 16174948529) (lf 6789077437138304417806) (lf 16174948529) (lf 16174948529))) (node (node (lf 6375563287) (lf 95666437537838) (lf 6375563287) (lf 6375563287)) (node (lf 139100905971885) (lf 8264952088618760306734) (lf 139100905971885) (lf 139100905971885)) (node (lf 119311441764505) (lf 1022435872735952918) (lf 119311441764505) (lf 119311441764505)) (node (lf 1007675) (lf 8191048004439824875540) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1155205) (lf 3309861) (lf 7231979443291280621590) (lf 1155205)) (node (lf 11745468587) (lf 1035945570965700694) (lf 11745468587) (lf 11745468587)) (node (lf 598085) (lf 126450683117622) (lf 598085) (lf 598085)) (node (lf 123709890961617) (lf 120958896332860) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 3154255887) (lf 3293529) (lf 990896382364074016) (lf 3154255887)) (node (lf 62125695688749) (lf 117659824472116) (lf 62125695688749) (lf 62125695688749)) (node (lf 16040845455) (lf 8486511196778003169364) (lf 16040845455) (lf 16040845455)) (node (lf 1958091) (lf 8191048000041778364428) (lf 1958091) (lf 1958091))) (node (node (lf 2214797335) (lf 1105974) (lf 990910677089189936) (lf 2214797335)) (node (lf 65425170161703) (lf 15435874404) (lf 65425170161703) (lf 65425170161703)) (node (lf 121510330671253) (lf 1022418279878557708) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007251) (lf 6493974567954688507918) (lf 2007251) (lf 2007251))) (node (node (lf 123156108083344) (lf 954862085975212084) (lf 123156108083344) (lf 123156108083344)) (node (lf 140200551866543) (lf 8855274920576303972398) (lf 140200551866543) (lf 140200551866543)) (node (lf 122610379350227) (lf 1022431474957811738) (lf 122610379350227) (lf 122610379350227)) (node (lf 9335178535360133824700) (lf 7010510426915794632724) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 335897) (lf 3408183) (lf 6936696432321592819738) (lf 335897)) (node (lf 90673421184014633310388236) (lf 1035951068658057312) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1679563) (lf 8043744288718243676218) (lf 1679563) (lf 1679563)) (node (lf 1859779) (lf 124809335308356) (lf 1859779) (lf 1859779))) (node (node (lf 10805715087) (lf 3506533) (lf 7969786163542802956324) (lf 10805715087)) (node (lf 16174686353) (lf 16107044918) (lf 16174686353) (lf 16174686353)) (node (lf 101553901350691461164236816) (lf 8855446079352376918102) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8389501005) (lf 7969732107153134878732) (lf 8389501005) (lf 8389501005))) (node (node (lf 12416458905) (lf 1089636) (lf 8191210156016643063868) (lf 12416458905)) (node (lf 94905178124558541550665770) (lf 8264952087519248678956) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 103367511405016791359471638) (lf 1022418280012775438) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 958549) (lf 7010555459613533536270) (lf 958549) (lf 958549))) (node (node (lf 88255274414891845003001860) (lf 123154228576310) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1515697) (lf 8855419035764380090414) (lf 1515697) (lf 1515697)) (node (lf 123709890928845) (lf 1022431475360464928) (lf 123709890928845) (lf 123709890928845)) (node (lf 2089185) (lf 7674701299961603538964) (lf 2089185) (lf 2089185)))) (node (node (node (lf 1646745) (lf 3359043) (lf 990896381961420826) (lf 1646745)) (node (lf 8707655931444491223180) (lf 1135039056419192944) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12249124497688531337228) (lf 9371981919621785370682) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7584145509) (lf 120960775381080) (lf 7584145509) (lf 7584145509))) (node (node (lf 14161191059) (lf 3375481) (lf 7674728330355460833316) (lf 14161191059)) (node (lf 33538661834773) (lf 123158993305676) (lf 33538661834773) (lf 33538661834773)) (node (lf 6107603027) (lf 1080983764853358682) (lf 6107603027) (lf 6107603027)) (node (lf 1974511) (lf 990900779068473356) (lf 1974511) (lf 1974511))) (node (node (lf 119859250946194) (lf 17046757502) (lf 999920077514719312) (lf 119859250946194)) (node (lf 9224227823600260169882) (lf 8855401020266358947884) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9076798002144061571270) (lf 1022424877485293588) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8523800679) (lf 8191210130727875624974) (lf 8523800679) (lf 8523800679))) (node (node (lf 88859811084653856798556166) (lf 981886982274367546) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 55531042086981) (lf 8265105214304626065460) (lf 55531042086981) (lf 55531042086981)) (node (lf 69825364451415) (lf 1022439172210409508) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260681) (lf 7010483406417541988374) (lf 3260681) (lf 3260681)))))))
set_option maxRecDepth 524288 in
private def p36352 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b2621784ca89ef13dc04152c792424b164828860a5871dac47bc90511ee1cda45dc8fd1175203e484880ea583242c40252bf870e0e144c14a5181d6020a45eca51149a020a3ffc0650ffe22f226fc06509be29ce53987fca57b22ec539c8fd114120ee47e883a94e329c45398082a577038c041418182c6020a0bfc181004e05fa95cc2df05ba020a95bc237070e0d8a95ac701056d1eae8c787650d3a1eaa2a6c36310ea16f22a2c5450e7e1532959c7a50e1211a43ec87470b954a6e3d285cf0b9a1afc94d52b1a5221744366851b0a3209141208032a55f0bdc17a9244a55b1e741758171236e16dc43ac87510fa2332955c79f075249aa947c787251d22ce48288b2a30714348c152a981da020a953c87d10e94a9616582b2a5470b2c15b48e191e22382913c79f0752489a48dc79f05d60e9c1af447f8caa236444c866704b611fa3e2c91b10d61e6c3e2872f06bd4a863c086050f854a7e4698628a53b473c486529b8e8e1f6294cc5030be616d294bc79f02e217dc2dc5295a4761b32949c77f0dee1f0a948c6c30ea21742947c12d068948f646a923ca51b1c34366528b89c61312944c45f09354a1e2cd8542a313118c28685d90ba1461e3d3918706fa462417a82f724954a163ff8064a30f1e9c365824d049e461a434c8cf10d14a0e281855ca4ef166c93b47f78de61fda474c6f30f851abe47486aea5031b9c93fc46924b9491e3d3875505ea0bdc92385d2921f146401947f38fe6243a919c79d08b21b7c919527d8f4e09241dc837aa4f7092436652798f4e09241df870b0fb21d241bf47f78f3a23543fb923ca4ef142c2c152758e821d542a3521b8f4e09241df870b06ee1d243ec48c38b16151a3fbc8c30f861fdc391921aa4e72474461523d8f3a16e42db86a5247946163d3817908de461493847c98f361f22938c7a7049e05e41be526f80f601fc0df51bd8f4e46f2936c6ff240149ae3c187c691ab1e6448d891f0fee1fcc48688c524d51fd63fa88d4a4d716e42db869d0e4e1eaa934c10102f9499e0808138a4cb1f043f452638ede151a929c58d0ab9169e37092530f85168e2d1807f0b4d498628785110065161e3d383bb0fb116062c387470b01497e37d879b0f060ecc3e2525d8dfe1b3292dc46b08ce00ca92cc79b0f5648ac92bc79b0efe1bdc3e246718cae19c292ac45f246d1ed636f87650f69494e91587b0a4a31974330820891cb1fdc47286aea49f1abc486891d11c9232e3fa88caa49b2444462524b88de491a924c09d02ee491e2368032a48b11942308032a4871f0c8e4d1c911894906017817ca47f0e5c375827ca47b1cb43e1523b8cbe1984019489b91e2226a91cc225043e4392476d18d11d948de3769200a46b11643cd9233923e1fcc462891b0fee24343d587270b6948c6379922f8f361f12916c249056d48ae90b891aa45308d415f8294a44f0bac1af522584720bac1b3522382ae04ca910c90d243f1b4c90ec7990f551f0e3cd87c2a43724343d552199186485e48e890c909f23c4427521580a6081c38391dea42700fc07f81208fff23ac3ff432b8086089c0e381ee86430c843a0832a816700fc13880b2a423144c2e640ff81fe03f43ab520f85de0dda2b5c7490eaa15fa2b2c5650ad61d5a906c223044a425a905c04102b6020a904c1c703d946861c391a0a40f10e485c52058452089c13e50c3887210fc8615203888610fc86252018f4e090c36651ff8e0a117c36651ef80a647ba8fec0fb024147ee1108350a3f305ec0be83750b921b328fbc0fb02b604828fac23f0dda47ce23186cca3e3242c42851ef841600c421751ed8a1a05f28f5c65d0f461e243ab51e981f60c6409051e7a3c202d48f2c6ed04f9478e1e583df2131478601f80b29073242c41c488f80a6223a8efc22700a6071c105488f8416006c041486d9212223a413c367036621b448888268f671fdc48687b2a3bb1e6443588730fee1fd448688cb0b6e16e4393869d0f65476e121828304fa0df404780e7016947663cd8783076a1f2a8ebd1d70f6624343fb886b11e60d7c3558736a3af1a6c34f873706be475647b890510dd474e28685d5235b1e9430491aca3a313f42c6855aa39f247443551cd8f360bac3c18367234a1f128e5d1b50c4d47263f9891ea30b1d542e95157a30a174a779d1571de611dc8ac51c78f4e090c1c7837aa38b1e6c43688730fe61fd448f88cb0f861a942dc51c38dd60e74140519d8caa1dac36e919ca3830bbc19451bf8b1a189a8dec37906f61d0435c87bea3771e9423185d0a3271e948c951b98f421ba423187bf0e7e17428dbc17106cd46d68c688d0a36704b40d751b183d2020a8d7c7a50a26184c8d6c4690b9546ae3d285130c2611a42e951a98ece1b841c487aca34f1e6c8d351a18f3646828d3c7c70f921c8c34c87aca34346843fb890d0f5e1c8c39487c706c2469648f91a3922221b28d0c79b10d6246c1b0872f0f8d467e173835ea33b0764333519b8f36230c46287f70fe6243448f87ab0d321f0a8cbc1710472465c2db519986921e5a8cbc73506cd46563cd87c7123e1fcc46284590dc6464439885b4a32711a428985d2a3231e6c37d82350f8a239e357891f1222239a8c7c79d09fe16d28c6c91d1235462e3b787bea31317443aa837ca30f17448c2c5190a3600ca8c1c5db0b95) (ReplayFast.packedGroup 6 0x1fea9a0c15b02414cfe1248376a67b03fc09042c78ff6215c16352d7a5ae489299dc91f249a489299cc6e10f594cde92687f30f554cd61ff858d09fa1da42925333825e20843f8533189c2117c260532f88b223ba996c5d9265714342e5532985ce0d9a993c525264b22b446f53238dbe4872990c75b263f1b7c981931da432487298dc5930c4d4c6607581bea62f15a42d553158fea189a981c50325f711642da52e98bae172a971c22d03e54b5e29288a9118d4b260808132a56f1b8492c52b188b216e2956c7fb10ae0b2294cc6df24b149ae30385130b9548d611c836689871afc261522987da10ba912c459231d485e0269316a4271e9c98151e9806e4b5a8f3c7a5256115363cf854c88ff1b7423f45a78f32169a8edc7a723b5209e3cf8826a32f0eac8cb51d78f32475a8f1c04f2629473600f92c8a36f0e9c95647ab8f321eaa8cfc1592425455e3d29156923b00fc8f3490b8da648d2484c79f236d24161d491cc92071e6c97d48fd8f3e467a47dc6e725d123e637392e291e71e6c90b48f18f3e4ada477c79d253123ae37a922891c70e9491248db8f3649aa46bc3e123c522be0ad91e886c71e7c1b14111807204420eec03b03b9077e01d81de83b700ec0ed4403807a100a200c03d0801101601e8404815300dc05440a5806e0292053c037014d02ae01b80aa825f0124097411580720452060c047018107fe02581fe8403012c10041fd809607f208bc039022d101e01e840683c300ec0f042038096080a089c03902251076026841c883f013420f441b809a106a210c04d08411f1e3cd87c6900724744014801923a20020e2c91d0389228e48e88ae911323ac444483d91d620f2404c8eb101121564758854912723ac45147ef91fa1fba443c8fd110d210e47e8842903323f440c487d91fa224a426c87d109920ae43e882a87d7235c1f548b591ae22d2456c8d71159227646b889c9053235c41446af91e21aba467c8f111dd2306482890290b7241442d48a9920a22a2446c90511b521ee43d888c914b21ec471489790f62302442c87b1149220643d889690f3233c43c4857919e215a422c8cf108920fe467883e8fdb242c3f6487f921622123f5c9090fd5210648488408e6f23ec39b483591f21cda401c8f30e6d0fae44083ea900321fc1f541c5906a0712032c80300c91fee40080648ff31fec03247f18ff2019200ac7f100291fbe3f780148fdb1fb400a491187fe1b6c3b4847d01420a0c0e98666918b180c1d7817106c21cd43cd83630d5a1cbc35387cb123e244446285bc86bf1e7c1af43678f3e0d9a1b0c79f06c10d963cf83648f631e643d847cb8f361f2a2dcc79d0b7116f63ce85bc8b6b1e742da45b78f3a16da2ddc79d0b75199e32a8666a447014491152d58cba4b5297ac4e325e94b7e37292dea567185c9595215844e4852059c0e70165462e3d0918aa47f090c91f526780a2499a908c7a52421483e3d3920ea413089c90451f7808247da8fec04123f9081e02982068413014c104420b80a6082a107c053041d10be02a842e8fb31e8c3ec420d80a608320f6c04303d9173e3d285ce8b9b1e942e6437f8f4e0dfa2e9c7a50ba5172e3d285ca8ba31e942e851838f4a460a8dcc5dd237102e601f80b8816b00fc05a41d18cc207421fac65f07e9049602081248247010409141218082048233ec65d0cf904d602881348273014409c413780a204da062c04f018902de01f80b6817700fc05d413380a204ca093c041024d19ee32e867a8cf3197433c46778cba19da33ac65d0ce907ae02181ea83e7010c0f941ef808607ba0f8c04303e1103e022840e881b01142064413808a104a208c04508211056022841486ef1e9c1bb43798f4e0de21bdc7a706f50df63d3837ca3531e648d447bf8f421efa982c799260946263d291888047010c01152d98dce4b62948c7a5252149460299250a5f70edc30292fa8fd71fac00a5317886a4b4a98ac0c5012e0264366531380ca044440b87faa62317040bf43f3885e197c1f98756a61f1d5c0859308a61b1b14127824d0eae4c2e28a851700654c2636286c3013e48ea983c04f00a60ad2982c79d0f3e31b2981c4630ba60dd436653018dba076412e52ff8bfa180c67c52fd80aa160297dc6f90efe1f2a97cc6610d8a07bc13f4bf18df61bdc5f852c9805611ac96452f78a16152297ac6ff00d7117c263402380d6008c0f752f3a0ce401c0cd8f4ca5e3007c010817c8f671e643d9488f911e0aca977c3ad074a27c2976c98713020e944c452eb8ec608e4973c3ad25cd4afe01f804307024ba495f89bb07122622974c2d905094b9e37d87c58f321f12972c7630db21eb63cc87aca5c70b64121827e90c304b4482886106854b8642e884b91e2212a96fc03f008a13c425247af8f321eba8cfc239233d4b760fa82bd0529485e28185ff0b6d1f163d692170f8921ae2ff87c28f671ecc43545678ace1d5a96dc79f04720e941af52d9807e010c166823f04fd21c64278870a3ab475439b52cda59a019296bc065259a02aa96ac6fd0ced237647888dc8ffb23f43fe8064a5a71374539ca7300c94b4646d8905122547c60aa80829043242441048f5922223d439b48b99172205e4858816900b20148f882c896c32d841c28b66a59f019405292cda5821fea965c8310375204e42b88cf1025)) (q (ReplayFast.packedGroup 6 0x517c0b3927d12d625bc5828ab1232a4fec54b83cf0796090c1be875305de0bdc17a93531591517ea2f85b8979b516c1c887b9179a2d3a9a9d25b069248041a184bf0336061c7a04bcd979a1ddc3e189211152230456f935309fe2c529a9c7770f3a2ce458a93530b261d7c56485270f2e0bbc0868347064951862da945f88b22c125e6c6a50df616e42da816709fe49f45e6545b91962494a2d8adea8bb1c143c6842d0ce9516e5a79459876a236aa2bc2e511ed51560b89432a8a7247c8d18908a8a30edc3e34b7f8b5e2dfaa27c3af0f921f1c353872f06cd512e1db944aa89b0e1447e544b8df61f22a24c38f2751511e3b287aea88b16bc3ed93d0a8870eac11c8908a8830e14564543f847e0a02a1ec23f056d50ee0da83e4a87308fc366543782e20d92a1ac1d906112e4636c86e1172150ce27f85b6a8631c2c1df87d8a85f0ffc333530d85de4c349074b7f96fe2d32a16c1fb251d50ae92d86cca85341dc1e2908096ff2dfc5975401a43a48ac3e34b7f95be2dfc1da87830f8e48cca0087c1160a177c3f45427a61a0df2a00cadf16fe1e0c9c08b1496ff2dfc5a753ff8f1a1d5a9e9c45f27231c149c853518d5216d25bfd3d115be4d445bf9427077a4f4a9fec5b90d5a11641b38c5096ff1e8c9e883bb0fbe4ffc5bf870b24f2486c12493b307b21ce43a387450f1217a42f582b7056602540be802d01f6082c040807d0b56152422f93fc96ff2b7c9e883bb27fe1df43ef93510bd61c2422f87d90e8a1e2491b875b16fe500490e8913258a22cca14812d2506164459c542998022f5467582e506920ec40fd8340a7ff4f441dd878b27cf1c243ec5351a7a22b7c3ef93e727fe4d441de9427a84e2bca9a8c77d0f324d429ffd3e727a24ffc56f5427874e05c40bf9080a7ff1e2c9d987df15e605c43cc8b3915624ffc471875b284d508e0468032a7671c2c9d953e7a7a21f7c56f83bb071a0bbc90783790d82090c0b387d90eea1e2c3ad8b7f0b6e140c5914b7f918e232c459891716fe2e36370921c96ff2dfc9f38b8ca82f16443cb5351a852508c3cc9425119a4a9ca0b942b0eb64d42a15c59118e5508e3cc9423284a50a6393850319be318ca0b93ff284f4a9c48c921ca84b503c2db5423918e233445992a727be505aa10c7670eca2feaa0fc6fb17dd4fe61dc93f8a83b1d6c90e53d18c624f42a0dc12d2833163c2ae4bf785d62fdaa0bcc6317aa05c447154158b1e14928cdc767233648f2a09c15102654d4e27f878305ca1db4a0993530b694f469e887e8a6a71a94354935323b1504e3c188c7119623dc49286a123b150461778378a81f05c4579540d91aa1f1aa05c6ad0b714f469e88adea80b093c1bd53d1969a4f4459753fd892a1b329e8c7d70eb64f449fe8b39280a24348e7927315e650261d382eb280f05c41b386ad252d501690e8af327ff1a7434f83a705d605c41b38875252d4ff63ad93fd1226230459c875b15624fe4a0185910c322c8a9e8c28727a22ce43eb93fea8071df43cb834915914ffe30c93ff0b222c8a9ffc75b0efa4ffca00921d122622cc9ef8b22a8031a7437093fb0b714ffe3ad88cb122e4ff690e86d916814fee0b391c7152d4fe6124938aa7ef04b482253f591821e5a9a8c17105d64d429f9c69b24394fc643b881902214fbe09c926702060de29f6c80312194fae175928ea7d3020403e85aca7cf04b42c89282a7cb0fb42a453478efa4d1a9f1c12d0f0e494e27e9252a7c31d6c9914bf785ca2fda9efc12d25054d468db85b70d564d429eec6cb05014f6e096878725054f661758360a7af055c09b53d18c324f429eac0e5093d4f4e3ce8ac9169a2ac45798171070a477447153d196462ac45798503047246da9e7c22b04194f3603c807d037d4a560bc817706ea4a529e5c07b081d4f262078544a78f142c2a353c5a43216e29e1c50d27754f0603b84f8a77f0bbc19253bd8e1a0f6415953bb88d2172a9dcc3cd0fb14ede82c818f1f154ed60a98132a7670ef43ec53b180ee16b29d7c7652646486491253ad8d3a48729d5c4fd0a494ea61218376a74f0bbc3ab42fd9152230447b852705fa1e5a9d2c443044a29ce53984daa747232c49287c6a7431ddc3ad937ca73f1b643b1921ca73b1ea43f4539b84864e2a9ccc24d272f093c9305395812247829c9c1e704f94e0627f9380a5d3118c9745391885a13029c7c7650f0216349c6d3870c514e2e1c6920e87e30fc4206538987724cfa9bed19b0b6a1a74352937ca7031d9499b919b0b6a247c9c04363875e08dc1b191a50f8d4e1e46988d10fe646349c2d21d0d321f0a9c1d18d0b6a4e0635287c2a6ff0ffc3b484fd0a4a229c4519369a6d2156a9bec7c326f7247c3f9921ca6f31b6490e53778a1a150a9bad22b0f594dce3838674a6e322b448b5315a62a245a9b7c1870ab94db63d6929d06c14dae1ff852508f2226c4554835916a20d29a2c77b268a4da620b8674a6cf1c0c3c4844b0ce94d9638187890ce94d8e2858542a6c304cc2c2535f922e48729aed24d0b694d6e3b29322a6b3100443d8064a6af478c26253558b1a1d9427e855b243a1fcc458535391ea247a9a8c8cb10694b5e1ff92d6a69f0254062534d8fe624029a5c10126930554099529fa66e4a7a9a3c75b0b264cdc4808796a68b140c2c7918f0ab622cc463534390ae) (q (ReplayFast.packedGroup 6 0x16f2ab8d3f5124155be096905aa6f354bc55893790fce2aaaab6c783245d559e22f84e327214de6a8b8ab326f2556455a85fd121a4634ab3556b845e07ca9bcd51926f22ab2ab4c65d0f1a3142a98d52f156254643f18ab3155a54c448f87f326f154c6aac8ab52a622a9c2f89567a5265596a2e8aaeaac7152424b8546a53f164c94f4c518a163142ab0c8ff0f2d557e3c0955d8a064df2aadd3750f85545ea979516802b21ec00a5531aa6254bc3f38ab0aa63153ca978ab12a621f7430d5355882e4d52a98d55908d254bc55886ff156a1e0455585f12a321f8c55985912ab6557448f87f326462a8c2719530aabb516454f5531aa5e2ac437287e31566248448f88c10fe654c41a3872107b20b7416c8a810dc246a4a808a9d154a0bbc9c58773064609340f6555b8f0254bc5589519125a24bc3d383a30f8e2a7c490891f025a22cc3f9925326462a9455191890dca4a52aacd52f0fba2ac2aabc1530269547ea8f88f6aaab00b410355538c2a1f62aa8c12d2011553e3c483bb29bd55360aa8136aa9701dc09955498f1618542c3c7090b0d491e2e9846f248d551e289857eaa8b079ca875543885a1e342bf486b8f0221aaaa0c5c7230d4b2e3fe92caaa7f178c8c5553d811e0deaa9dc5db231547fe32e91feaa734a9c493922eaa6f1bf455755358c0e4ba2a98d5190f2d0b1611180d3014a54c4162553381a60b0c0529531a5822142a97c68d155954b691786a706bd54ae42d88c111ee0c2c2908796aa531e3433a55278f2a1492a01d403245d549646e88c8aa47227446f552185ca200aa8fc2e5153d54762c192c502520d0aa8dc23706bd54663ae8aacaa2f1f8c558551584fa0a0c16b80b4a72f1d54a78939706f94a262709288a3670ed48d955138e920c8aa88c6d30f61543e17791c10646056c091550d8a1616aaa85d18d245d242e37985f512161f0aa84c2850502079c1228032aa0f1d9c1c287aca36b46d43e148ed91da1f0aa82c3b5153d540e369876724394c363d3930caa031d9490e548389f2038c2654131805a009c0989482a9ff04d4a7ec10502061d5aa7dc08d01ba478405a80c529f3117c38694cea9ef05ec9fc80c4a9eb53943f844a5894a1adc24e44998932121c36654f38026100aa78c2f5049a0df2a77c11106a221a440e54cd88660fa408994cd080153b641f888aa9d719bc0ff54e981b2228426c54e782aa08ac1ab54e5908207f414380c4a9c7122c20754e181a200dc02480f109931fe440b81128987130c26454df8e061f62a6ec7fb10ae0b12406c40110f62032a6dc07d0b55536607684f8a9af01dc2d554d5892213e2996c463265901ae384806aa9a71ce43a38546a9a31ac435f84a096db164c2c88b6ca99f1bb4a1c54cd90f6207aa65c1610b5553260809222a98f10e43fe54c58d6e1b2c13e54c386a60f92a60c6eb09271dc43df44838906124c36654bf829203c42ab812e8a5f14bc29d8756a97b192c27c54bb85e60d5aa5cc64b0b5552de1f6840ea96b041c3ab54b381e2044aa58c1cb03dd52be0178410a947089c10340638a7a048a030c06100ba018c0ed883f103a202ca4ec111001602922d0c5a12946527485e45a1888642eca5185a1217952b632585aca95703ec09154a9900e02922d0c5a10c7e42fa2d0d4a3217a168421885aca94f03cc08945a18b4242f4a51c43d216e110485d8431086e42e41f694a3081d529604780b4a40f026c0be45a18862481ca5390bb086a10ec85c90b7245210a4a5285a10821529e32594a5a93a481c2d1420186720704100549d887e527485b52078b3e481c21f90b7088642eca51c489217d481e2189207087e109c20690b6a943021c060549f8a72048aa4ec535217d1cae3958733293748bca4cd1a506bd525e07480b4a92b08b40f75473a4b651caa49c22f03d950362fa940ca923110431280d925a5523e2898582a91b17fc9d0548b8ef616442f9855aa9131dcc9308548a90f1a64917472f8e5e0d7a7dac039007a00ec7da5485a13e44f689f862522794d369a687aea9074c2c2c1547f8e921d542c15229888e48a2a01c8c112414f460e081da84db09b40f64b7d8db21b845be4b7f808a00fc24f47b9876a1e0ca00476d96fe17049e8863128fe1ef43dc85db0eda345c6608adf0eee516449088b328ca184c66f476d969e2b7ca2c892111522304a418b1515921db42c99402a9070bbc1bc83cb064a043458a875f0b26184c293948189fa2c8aa3fd3d10c621fa2a3ec15d024d51ee121837aa8f31d041be547785ee0df2a3ac153026d51ce38286cc96ff2dfc5975471811e05f2a37c09502f94f463ed93d0a8db066c7a2546b86fe0bdc09c53d18c2e4f42a34c7f50c51519e3ad87aea8cb13f4a0d54638eca4ce2a30c6db285d517e404881aa8b709241bf544f88b211f2a22c7770f8d50960808134a81f1cb435285b4a7fb0b941a151c5924a245c3e487c70d321c8c90e51958eee5002628c7730ead2f363c18ade96ff51145bf8bcd232a178ca078b4f18a20ebc9fd94250e5a1cd48e293fca7f7233446592a7124a513a628cc5108b216e4465892526a54656a078b4f232a16dc2dc872d0e6a13fc35691c518b20ebc4845353a8b22b7a8cac8cb124a2334953944f15e52f36318839128b61eec56f877d179a178c5a79461076a516439a8921258a) (ReplayFast.packedGroup 6 0x5ac6246840ea947071ca5156af8dfe117c37286ccad5b455cb55c17700655aa636f845908f129460a98a50a74f1e9c9d356a785e20bcc92d56a581c2478ab51c5930f2e1cb429254d78a8a150c3b991fc857301eca6b42b185721b0415856a18dea0a5ab4fd20f0ee25a7635c87bea3b31c2c1de824907c60ada8d9c3cf27cd20ae8d9882b124e4762b4ac6052d295a6e1c38aec893b55e424e56998cbe1042b4bc5130c2a172ab4ad459236620a449252b585a24ad2b49c02b005e14640bd85d0ad230f8c390568f81ca5a3604791e0ad171d6caad5689815e027e122809ead0f08e44825685a31a4aaaa59c13d29655a0e26192292cb6117c38284c6ad034b04b2a567f84a607c2b3ed63d085d52d608494b4acf7021c06480a6acf3099c36656778cde1082b3ac483016959ce2258082ace3037cb22566f809a4b2aaf3c0e92bcd59b628e85ac850b190c0df427b84f61ae4142566b80ee0d5aa44c027004200640169488acd306eca4e882eaccf058c1ab56658b8217a2b31c4970169598607280b4acbf153c09b5577aaee2242b2ec0e523c1596e1f684470819596622785a4acaf035423b80a6acab022405356538f1618649f35651886a106ab27c50d0ba1593641781baac97023406e80b4ac93023c48e564781f6527aa63c04d298d591600c80210105590e0e582f8ac8303fc091549da5825272b10d4fd2c410fbe1f7840eac7f01341f4935886230c440f7563d8e0a19dab1dc145294d58e604880930d9958de2b6962eac6b11440ab856d0b4958ce01c81bb105e20c440b87fd000a044aa97c2272a5d132601c84c8ac630fa4337841c80c703ec03140a9810e11dc054562f82ae5092b16c0dd23c158ae25584b70d9952f622894bcac5310cc1f4841b080221fc44856018e1a5802a60c77b09fa1d7c3cb88ff1146157a1cfc39f29810aa614f82a90d99589e07983050221589612b80a8ac13085cb0456238c6606fab10c1570ada04d2b0fc7fb10d20d4245cc11311721662082c575020a04d2b0ec21d066a0d42a4fc15d293d586e10981c103bd586637284a2ac2f1dc40f75615812a48eab09cdc30c4a36fa710c6251c5d35f66be8def1c420c1c6bd5611819635a2af4c4312bd2578ab07c7111bbd583629c95eaac170c0c0a38110ac130ccc1a85607860e4f42b02c14d028a361ab01c0dd2c03023406255ff8e42571aafec043007e0a0aaf8c6c50ea6198439e828104fa560caf855fb81a257e604480a4abef1984a4a55f582ba14e42d655f381b603346b455f1864a07baaf7c0e52bdb05640df55eb82a203e40914d7dabd635f41808d74abd70c0c1828df0abd31914a6a4e3d9c76189471e55e7892202d26f5c21f043237aaaf2c03d007637caaf1c443087e3962af0c7e32b8d5776aee87f8abbf034406c8d48a93b205ca4e55dd902e045aaedcb030d022c02aecc53f092e104aaebc01f00ce02d2aeac3192b854816902820aab471c44ad155d38446086470055a588965692ae8d5cf1bc6379c30f8ddeab9f573c73986211cf5573e31286231d0957366c386251b05572e3888e1cab8f1974ae355c981f60492ae3d5b52b8b1a1c3468b3eaaf70544abd55c38cc2561aae0c65d1a232cdc3408b349a1b38cc3ca8e809a173434685868d1a21343634086871a1956fe8e78858ab7b2b1c3408ac4ab7719946ed55b9809a01246cc4cb181ae4ab2657c65d19621a0465755b78e8a1d442c284ad0b0556d632e95b3968e1a045a055b18cba198410555af9bca56b673b86251d0156ae35685baab5317cc28185b6ab4f197c29a8410a5f301bc03c80e901da4be2ad2c65d0cbe15a421755a3851a5372499c933126e020aad0c92d125e020aacfc4892b3b1134207559b8672363aac1c0412b0556660ad8126ab2f1974ac98b14ab2b019443d8406ab272c4c33f8b10ab231974564958f958e19fc562558d889a03a424684f8ab1747dc2a354d581d253529a1d3430585562619582b2ab0f08bc0f75585828a0864a70558381f6023c91d55818a7251f2abfc6f30eee48ba3ffc7ff0b3155f635886b9056d55ee07c8120aaf30fb4208457d88d2131a2bbc5770afa1d5aabbc81702215576115820aaa6303e40a88134aa5f071c0f5551f81ce4782884c2932211522e281948aaa330cac33b551785ea09341bb55058dda0a0a9eac179280943de0ae91fc9deb3bd487b825722614de607593d4a6ab039425051b58e3e0f9254ec5930eee46d43144a8181be4d3a17fd52f15624de455387dd156a1814a8b8ab326f22a9ca9882ff15022a749e18aa8953b5464aaf4a81a6f22a9c3c0951715665464540955d15512a0617f9379154e1e04a8b8ab32a32176455186df2a0a500217fd379154e1e04a8b8ab30f32546455284fd05fe0e041c7838d15022a7437094632ab6244c350951e85ff4de455387812a2e2acc5529381155254c4496892f05fe461c54f92672add243e365824d121e172a17fd52f15621f9c9bc8aa70f02545c5599519270e2a949c08aa92a620d6455585ef271e46fc2c6847108c6133417f95770f861a643789355098155de9bc8aa70f022484459819124a50bfe27e87810f321f1ca008921123e1a6c36c86e1115222cc3f988f50a4a149c2ad87af08760fa420182ff071621e444552478eaa491aabac6cb049a093c8ab55738a06)))) (q (q (ReplayFast.packedGroup 6 0x117c24f5795889a105264bd21d273e1b7c64b579382e25c9aba0d6b32e815e461cb93a8af1f063c7ad578d877e4cfaa90c77d2a415e2e3818674a8731bacaf09438a5af13fc96b575389fa5d4aa0cc4fd28315e2623184a0aa4f0ffca93578791521d943cc865507fe23dcbc1c7910a494bd622f86ff0dca130497a95792f06127abc2d62d09895e0e05780b101895e0602a930b0aee042abbfc6c30ead475e175876523ad5df62708652a4970bc4925577bad6a1d5abbcc4690b9d475e27e91d6aeef05c45994205840a5c02bbac4430ff95dce38684c68533012c0238298a3af1e1c8eb57718a2646bc3209542aedf014c02a867caed71df4bb5576d960a54d4591576b85ca54aa475c1fb11d50a5e0c681890b6a1ab414b4209838e082226ac4d501a21c4c352847a9c630b947185769807200f429457679142221c201576588d218242e7424b8496091c0195763a96a05ea992d3250ccd5d86237846d2d6a00cc0f38322aa47548ca274e319c6254aabafc5130ead5c763af971ca82b13f4a0a575d82ce173abadc70d09815b5eb6b9726aeb321bc2dd97578d5223dab8bc23f2e2e5c4c90a827caeab1c0c3c48676aea7163c29357518e125cb2466c79f118e233447b92a70d560d9aa95c75f2a555cb622f972cae9f010c01f827aae9b05c4598574b83ea19daba4c02b005e05eaba3c1971ebd50663bd9418ae8b1b543688c9eae87117c2504185805e0612ba0d4b5030947ce37291f2a8af1df4a2b573fa13e3d8e7b1818f20454006850905d033e3fe27a3cf4703524002b9ed00503523d2ab9dcf431ffa06a485a56e19e9a401c0d490d89e4342bc790903ca15f064c0c78f749e3f3c7c8578ffb03523d0278fd6e12062065c78f57399f223eb40d48f0aae6f3b4c74881a91d4d5cd60ad94aaae67090c177839306f95cc63438b48ae5f065c78e572d89c2131aabac24906f5491eaba924706f9348669086811a495cae1df945aae53233c389572789fe5c9a488c8dd11362442b93c4590b755c96b1c80b4ae47545404782828177039c05d57218d621afc24d569dad3a0df2b8fcf732166063c81d524180564902b8ec77b0b1e1e5a215c055085600cab8dc0e92d195c6638682b2a6af1b0436286cb26ad5bc6b7885caa2a7027404784a0a29f454c7ea8523229d5c5e140964b05615c5627f85baae270a04b25943cae2315ac9118588ae1f0bd49ba837eae1b1e7427f88f4ae1755d4923837eae131b9437f845f25ea1304b169579093d5c1e22f86e525ea58b4250535d90d6140c2ff935d123d5c1604780b8ae070bbcb8180fb2382524c192570385de543c0f6807d045e048c192486384720bac0fd8341052a213c43152dd8dfa1c8496e92d4aa271ce4a89539384824e4ab80c7070ced5bfeaa6813702a20c92b7ec4630dca4a52b7dc6a7245d492e3aa82f32496174ab7cc46925295bde2378032adeb146423685caade7118c91b53c588b24f149cf56f18ea21b3248dc7ad253a246ab77c6e72ddb090c13e56eba6ea53c2b6cc4f7121a1a9cb6c56e9847e1b9c366454d8c0605c43e487c70d4e1a94396854cadc71eb49159458aa7b46a4915944aa4db1b9c234926caa6b144ca9a54958dda5414a4a8280a6eb00a4016817c812302e4048953c909b0e2411a82bf23524c04426891889ef4dd491744f589ea13dab6fd507253a5132a8dc2e70706546ab19c1452c6551ce32e9472a84f1e9ca1352958f4e4a52473c79b11cd4dee369937aac7f1b4cb6f4433886658fa487c24f121d57c635995f0a9df051ca775491829a5242a0dc78728350fce02a83f2a32f1e7c8cb55398f0654e2b60c07729555a2e22296c0a7571d949d5561d827e5872aa0c7772d1553062c794c090571814415413180e204c2a70c13f29c1504e07c94128b7f16fcaa0472b8d421caaa32c78728c94b5e3b492d6ad730bacb71556d8de655b2b49c1472d7129460288a50ac4f051cb13562581a65892b18c43f2c6102a606780a8ac0f11b4b4942138426581ab73c145022553ae10c94ea8edb17c43b6569f8bfa5162400c6591001071632d81c487d719641f554e3889a538ab44c3952d3d11962329688a9130474a444311845e0c42b1ac6352c69018e0ae8062a7a3084c9e852f98d664be2a50c0c9294109b6116826c97231b4c5c848e38f3e238a457c041115d2a8617f8aa0ac030374b00562d811a58b2b72c159295555e62239578ab4f113cad354df8f12537aa9fc6e92a7d48560e39214a413010c9045539875254e491356e3846e0ea41af48e78cae239c92b56e1831e064c7b7537ba6f655b2b5ac2f32d695b7e9ba956cadbb111445cc149117150fe166943eadb74a9c48c87aeadb3473c1af56d790ea0d92b6ad1c90f955b4e34c869f293506061188180ada31c1c33c56cf845a07aa18dc15b024e0c6cb2054ed81d202ea203c43f0cca02d48f0847104a6101ca7696c8ad9b1c349a756cb8092050c3fe56c9843219940e081dcad8f003c06056c58d6e131ab61c70d09895b06112814f0ff95afe3738720ad7b00f444387fd00121002b5dc0e72d1940de070934ea06b40dc21f90349e43065c79056b9860a045ab5bc0e90922529281cc6b10d8209f281bd039087240dab59c09d01361b3281cd6b3088640e2b5ac2f100655aceb59848920755ace1f68431081d) (ReplayFast.packedGroup 6 0x2304459982f0efa31c43af978d24360b8c2f888f726a23944c0e8cd291d731c4c1788eb06f21d24be648ebb05e1f6c6879837182233dc66f982f0ebe5fac48a8913109e2304c1c8cdd06922e7c5af8c0f181a0ec447558398c2e537ac1bd653305d343e638982f0c2e486a66fcc7105de0de40b395170a3a60dc687970299bb5c7466e8cde982330445f25837b05e31c490786c105de0de4a8b851d2fc21f6439c9702afc3185cc174cf78fba60ba67accf519ed3046c1787db07623042687cc71241e1b04c1787db0e721f743ec85f10ebe5f8467a84ff0ebe16dc465891717221a346874cf58d1a33d2bf0cd1519ee5f845c8583580ee0b82c17d82f2a431f8cc14533b8c0616da5bdd80f16f52f0e5e18603267538fe1c491a91c7e54829f6c65527da4e7ac17cb3d305e1df4c19d7a5167560c621383f4b04b0bdc0bb8378a7ef057c0df4c118a3a168c93393f719c12f463be8913121a22cc8c6982d301e2f425a9c77d0ebe2d4c1d9982d1242247c3f997eb18220d24172982496a72f945a98be3076a4adac17cb29305e2cf43be983118e160bec1787e9167a31c416882490e020acc0fa93f92f52244c459983505ca60cac1ac77d258a22ccc198349076a0d02c19d80f17fd60be59e982f0a3a5f4ac17c79b0fd21df4638875f0dca118cc178381071a0f64c1982ff305a248448f87f30f5e343c608865506925daac19c7a704921c0498382b32f4e198432e875304160dfc03997a0b05f118c372877d18e260bcc18c2ff302a60b2c17c7a727121d4cbd3582d87665eb2bf9d7f32afd4ffe28993feb057118c2ee97b70e7e172a355c34907520bac3bb879f0e561aacbb5571785965c5ac03c3a905d6172c2e885f102ce601c3e34c7198e260a659c98278d1a2cd2c12d2c506822cdc0fd8aaab04707ec43792c50681608627f84fd19a5607e016817ab01f1814a324c718fc631c2725c5130c2660148d54c719c96603c63853519226243447b927326a160763be858f2e3a0cd42ae580f874e2b62639c657166d31c6c0787dd18e61a346385817a9fa04e2c07cc211c960ed463b53058a26174cc0b92109c972bb49828e4b301e1f74685581b8d0e2cdac0cd1df04f9603ec078b3cb02f118c2f7580f9c962cdcc0a92569c97392ca6f86150be22b6428e85a30f3e20d458e4e4b9c962ceabf1c6132acd392e3f48ad9167a0bacbf1877d0a3a60642d1865d0f4a606c2f7916f1c96605c2c786fb301e2f42c0dc2eb2fc61df4c0c865d0ebe392cc0b96db0d421becc0084fd17a1606656c875f0efa2cf428e97d3302e1a64a0085f12acd605e9179815923e1fccbd45813871213dac08c6f326f5602e06692ac9c9714742d1875f16f6392cc05580f88d25ba2c05cb8f16f613f4c0057e5a3be0aca982d3050ebe14742f48e5130162ca427f8ad90efa23dc4898b3b30025f94c06c7dd167956aead58366b0172b641758aecb0134aacbda89210d4223da725c58f1c955f8e11b83872fc64a741af5807a34a0d9ac02c78d085a550ca648588b0071a9c1b357138e0247d4b8951d58d5a1aa48ea8908b0031e6447a88f7123e244ca435521aa42243241ac2eb0b1e13f43be875f074e506c7258834919b0e9c175817111995ffe3bb88e8af6b1e743e189212f6a247ab84c4e32e1159860479660affb0edc91757fb8dfe138cbc2957909355ede37497b6ab7f0b9c11b81d906ca56fc18757f9875e546a9b7c60526dd526e1d686fb0472526abfbd6b302f55fd637d860324855d5e47b88c70b69510e0b8879f2886233443797570b795fce48f91a32a355fc63cd8cf925fe13fc0b893fb0f8e16f4bab8920afdf1b0414057ed8df65502a43d48724390d3e3af8595069e1e5ab7bd6f52dee172aa96d18d239e54b2bf5d21d0dc22a42bf4c6e7050119c637b8670a5cf0e1c11b86e125cd4eb692687f3275a5c52b6cc3af070a0b9cb6996d92a0d5f9e2f89368afcb48743698b38a6d31dec2c784fd11664da2bf1c38728c523f61c288fcafc34864a1957df92264e7a66ed71d0d0e3372beec3ab2dbd2e465c8921cafb7248446d542f8db650babecc6cb08da11bcafe8032aec71e2c3ab56978f4a1e2c30a969724221b0c2379762923708dc48d57d79152244c9914315862a1d5abeac5f128015f4e2f791aeafa3010c0208328af9f1c2caa957cd8c2e4f9aaa9c78b2aa55f2e0b391aaa85f0d1c1ff875f111a22a4a1781d30f2a0c84086852aa6774cec3e357c9a132406c0c78f5eaf8f1bec27b57c586fe5f0e3a487d8a84f1e34a135243a4864892be0c1710c064fec2db57bf8c0a334abdec8cb24495c4e1669712af7713fc39b57b983f619c2bdbc5dd0f7d5ed647b924d26a15ece37f97b189c61c8239bc79b0e6d5ebe2ff9380a74717fc9d188f2af5b1bec917579ba5225e6c2e857ab921a4634abf578589c65e14ba1550baa162432bd4cb3b273e2cd2b6dc7a50e0247d2395c86f0e551cde355873711ee4a9c395c9212a591aae355872a91fb5b6c47e57a78e0249eabd2c60327015ba638096e8af47113c2d645158dca011401f97968497160c2c0874d0ea2145c28a805504955e860bc817724755e7ea958912a5eb138c97a579d86de1b32b83c4e32e0d5e6e28c851b0497092c36657438dca138cba153f78b1e4fdabcccf7d208e063c85f579789c6)) (q (ReplayFast.packedGroup 6 0xe041d482eb0e6e13f427f84fb2a5214743558399174617bc5c08b8719b208dca2e95390dee340a5c0c469235e2e04c034ba38dfe1b9427183d90e411aae5ae8b990efa1d7c1c083a905d61cdc27e84ff0d5654a428e8ba31816300c38082d118265afc27197d296bb1df43af838107520bac39b84fd09fe1aac1ce839b0fc658fc48f91a327b25ae40b38b5b23562d72b1fd57f24ae3004ad5d45d168d2e661c0875f2a520ea43be82eb17321f943f395ab07325eec9ffcb871a0e08dc9ff55ab8fca2e641c0875f07521df417597bb0ebe54a43558c0aaa531df45ec550bb01e2c92609c35907412e8e3be82eb29361aac5d14b998ebe0e041d4877d05d61f9c3f287370d5613f45ec8b9919de300c37983992a722e0611b8b8097331df41c0875f17b21f943f3860718260e64a858b99046e54e437b97711a49542e1d4957f123e468cbe593d898271df41c0875f17b21aac5a6868d18252f6617583a92da61eb45ec8be4a9036044a408cd2a8af08fc15a53ff8de654e29fed64b05694a8e3c6970084df01e4b35426384c609bc3664d13adf60d9a67bc6fd0cf110963c686fd084a19d2435c7c118ea21ac67b8b310752344c3f38b2e99ef31d43e08cf710d5489e27d8cd299ef33dc6338b2518ce0ea43f3875f30222c8a88fc7e7169933de3f38cf7223e347634686871a39447e3f38b4d19ef0ea43af98110752337263fc6fb2d0d319e1da8c6090d733dc63a87e70ebe31fc4358c6f1906321463386d3243a244c4598cf490d71df43af911f0de6489c27f97a518ca163c2ff886b124222cc46092832e3a0cc4bda522798da0ed4689511f98d63204bd78c6298ff31d43f3911f076a31fc641511f99ee31d488f8af698ff1a1ca2e8c7ea23f1f9c3be875f223e604457a511f98d65e946404cf798ea33dc88f83b52425447e63a8cf7223e484e3468b449a3b392c68e511f9a2639463468b429c7f1e342c14d138ebe604267bc7e719ee33e61da8b4e99ef1f9c5a787e719ee31845914cf78fce2d343f3875f19bb153cbb686df24b2392c5a34c998c0e5dc263ac32f15b1313e27f860327410d7648f87f3275a0d743d74c0586924ff25ffc12d20ad2f96b6984f697c713fc6694bd9921a1a9c8e7922697a3117cbfd4bc38b924a525bfc2390f652dee3869438865f60a43ee832f16792d4e11a82bf04bd299632e93fe865f0cbcc144a5b8e0e54a2197c7e3065d0da67258b36865f1f043f4832f14b60ee428e83690bde1df43af8a65192e32645f28c4f2fea46bc67c4a658efa0cbc1d1890d17a24634c168bc3235e2f6252dca5b06d2299467c851d0bde46bc6274a6596520da419783a30efa1d7c64b890d231a48bc35388db0be2473c28e85ef235e2ffc175836708d25d721b4c77d30660da252dc5af0f821df4bd28cdd18e90da61978cf706d233e462786ff14c62994b7e91aa86d32ca41978cf707721e9c52d838d06d20e3c5a9865d0dfa47ca52dc46317c60cbc67b86e50efa3014c168921123e22cc3f98d130dfe138c5bd8b7f0ea61b1452d96f906f92dee3af96f3171a2dea689c32f0dfe344c3a986c514b2296cb7e837c9a27144c3728613242530161978cf707720bfa5f1c32f19ee0ee45f18cf9189e1a04bf18d1297c71df45f18c0517b12f8e36c87a70dca1df419783a30ebe14749cf940124b224345e885f1231a4c14c16837523fe2f8a718c91f1a331fcc9cf4cf7865e0f1467b4d0fada6343a67bcb350f820cbc1e0877d0ebe33dc59d96d915d9343e27b86a70f6533de5948ac3065e1df41d1875f0a3a33dc68791ab189e1b6471894010cba17c471f4d0f8e021b9419783a30ebe147468793111a32313c718865d1c7f5b6cb844d199a322cec718c6d924b22cda68cc7a50cba4ffcb5982f302f5343e23187a50e021b943be832f07461d7c28e91af189e1b6468786c52faa5bc2687c4630dca5b6cbfd4cf788c61df419783a30e7e33dc2e985f1302a1f1a67bc32f07961cf439d87010dca14740bf97492d6647ccb6d817b048e03ec19081ed010201e4208968d2f2d33d63be858f0c024f7a602cc05273d3386175879d02e22334bac95aa99bf040c09c47b38f660d7a48dc38712353376175877d065e0e8c3af97f11a31334ec00869b0d42542c90e4c7382ce238a638c6bf0569313e670832f0746313cc078ce098c3603c627c60511665f6a608c6f32c7d303638187892e953016915982c97ff313c63086df0c0a50025cfc85b06112d7e37e9368865f0cbc56c48eb8ebe5d4a197d82f0fb62cecc1788eb29be31c43ee8799065e0e3c1c683810ebe5fac4898b5f069231ccbb54b5f981a1a1c60748eb98e20cbcc1787db2fc214742f48799071e0e341c0875f07aa5fac4898ac30efa0d24718432fb05e1f6c59d982f18e20cbca24874927ce17c44758c71305e0cbca2482f7238e05f404e87d311d631c4c17832f28921f748e381670ea648dc5af4b858e164a8a5afc75f192e2434939943319e923ae638832f28921d24be6982e865f31c4a8b982f0fb61df43af851d19be23ac2f48b3b0f325fac489890d306e60845af8b850fba0cbc0b3837b06f21b0417187490fb217c49a8432f8a3a168c93988c10f3260bc3be875f28665c542f886a929be515c401820f19ba2ffc197858f223d2e163cc8c051c7e2e125afd8211226) (q (ReplayFast.packedGroup 6 0x5ae423192870a2a54e43ad81dd07521df41758b992a6e08e49139806aa6f2ab466984fb0b961b64bea4b9985b2118c37687a50e0208fc983979b04fa07a45cc5287802a18745d19264954754dc4a4894b18262c14b5c850d2a7207743be83591602195436c95b5250e2a8aadac6e705b21dcc286823f2e2e581c1e5823d023a0bcc1925537ad721434a9c8c130eb607743be86ed08c6462499698070be208cc34f8239255657f449188dd2b6a0b6413e828103a607a40588b99155a24bcb4386812a6d2e6637682d904fa1c0498396db17320f2caf855b58f4a2d0455895b50d0247d43838b46ad731d6c00a877d2d720ea457e8d132da71b6458056b998261d6c00a83a90efa1bb4b3582d92d0a2cac3408b2d0dfa5ec2b43c7730cce0fdcb5f87378a9613bc39b5685802a0ea43be8171281959ae5978b412c7f1b64689553996ba0e143ad801507521df41758abb2a722b042318cd309f6601c2e5869f2fa954e65ae83850eb60ea43be8d130db22b12a94d3870c4d521e48088ff0fe64634a435497899a189aa20d22f02ce600aa15c16307c94f6637f942aa50f60b4a9c89229a2717d4a004c138eb621ae1d498108477012c0248344802b0ea400a823b002a2e8c72845b38ee6150c2a3840b0e6d16c61758c1315311426b2584c684771d6cc084015802a2ce400a8d1310d62d74666875b03ba0ea43be82eb0f3e25bc4b58a9728821dcc11d8ab1047e0b2c5a086550db2474c59785b1160a177c376827d0502074c0f380af24c2180c95589231242237447b86670a060fdc9438b22847b09f414081e700665f6404785d0847708ec5978b410caa1b642d9423b98fe059cc168923047214342ea9189300e2c1422a8c0f168100564358d1327b21f9c175877d07521d6c2d88ccd0a3a07743cf8a9112b6255c16c86e7166a195436c85b3155608fc13e81d30c064aac4918921123e237447b91a30cce142428389090d1e100411e823b002916ce175879f305a31fc49185b312414f664358d130fce33343ad81dd0efa2ca454887a505b21b9c9ec8aab0e0208fc14095c10e425b6cb1c949686d318141b48b1c973308fc37387a517325c4c32e91dea7b360b463f891f02ce1fcc8c48c969a27344c9ec4c0f8caa1b6c60753d997462d322d9c8f70b66303a689cba30fce2cea2d8c6df28024c8c66985b1121a46348e78d1290d754a443583a90efa0bac3af8be327b121ae5d1835910d654a2a9cc239181e1154c035529961e4ffe3f38b14a7b32e8c88f8c74a33311a430485d2999b0e1c5ae4cc78d7e128a607c79f0df608e43574ba3974633341d48c0f198e55fa666cc0f0fca609a609c23712112e8e1d48c0f2afe24943fa81dd18261f94a9f8ba316522bf42688687165a517458d85f9124d303e3f287e3181e2ce42fa92ab198f247c92691a32811304e1d487e51826331cabf891f249a468c6669409161d33366098ba31619331e60987e31629304e3f28ba30efa1d7c63a8c0b182630563468b2a98271df43af87e518ea302c607cba30fc62cba605c2eb0f3e17d427f9808981316448cc4ba383ba1df43f18ba30a1a176c8c586b70dd6601c11b8b8097471f8c60187e30fca2e8c3468687167e319c7258b1e974731d42c9875f03ba1df45d187712f6e231449088c10f2e2d04a178b0496f71e845bd4c03962a2fee3468b109747164c3af877d172a0d243cb88ff0bfa5a125cacac9170f1a345624b75889e152a5aac2eb06ce238c11b8b5496e311ac2634737823e020a395c3f70a951aae54b838315911546b688b4883bb15440ee838116ba1cdc54c8399159507761c083a905d61df439592c510b6526c35583490ec20c2c1848343068208640ee881d296507760e081dc924f164431345518aa20e04b5c92a7124e23162fe92aa8aa31cdc1c08b5d0aa22cea2a6c8c5234a15322a8cb7123a60e045ae85510e6e2e8c5c381710e6e15441c08b5d16e2474c5d18b870efa0bac1d48361254e2dd4493957f2556495c2f88bfb0a16166caa18c1507322e525c3cc0b07322e1a5d1c3812d724a9c49392ab0be208dca9c86f70de62dc48e98b5d0e6e2e8c2ff8bfb0a16166caa187e71a492fee3f38cee97470e041298b5d0e6e1f9c9ff4b99847e1c0416682b296eb4a9c49388731196140c2ff87cb0d4a16f25b8c7370d560e045b88b5d19861f9c66686f32a7208dc1cc8b7496bb1df45ae4b718e6e1aac1c0877d0aa22ff45aec75b17b115463b0855096b317d497d48c38a16166caa141dd908a20fc0ff868103b91cde1c086ab073a0e6c39b876111862d642868b708e6f0e6c1ce838107520bac3be872b10b61cdc5ac834906121f8c5ae8b81952e2dce3468a9296bb0ea4bf981d916812d663f287e3150608dcb5c9539254e1bcc4938c0f181217d495548c396b208dca9c86f30fc62fea39bc3810efa0ea4175873709f61cac460885b16ba176c3b78b7106920c2c3cb810d11852dc62ed839b073a1df45b8823715052dc6234980696bb0e043be83a905d61cdc27d839b073a1aac5ae8b5908d208dc3de980696bb0e741c083a905d61df4395885b0d560d2418487e307522d745b8868d16e52d76bf981d9198d15461c0877d07520bac39b872b11824b1442d86ab06920c2c3cb834301e211142a888b88d571f045ae8b990fd22d745cc877d0ebe) (ReplayFast.packedGroup 6 0xa40168182a3ff1c1439c873b0cee47fc14ec229039a0a7410353b1a8ba30729a8c2712d754d362278045009e03840c0530782b247f297fc2f706fd02e605c9705049e0df296dc7172c714b36214878e973f46a41c481d9173e244a946c24925194a8e04980b8a51f0fdc086854aa50f4b34afd52278e0208fc16693fd050147d607884c8a3e71164357454d875e1532741c7a72f4d39fe3d291f49bf30934b874d1d8f4a47ca674c5f52abd04c60348130918718344614ce18ed25182338c77f0ce133363729796994b1e84a1c431183960c42482c04b29e90bf63b082fc91171a0433a8d28906b1a0433a8d268e6f0bacc11823a8d3713fc9a887ad0d361a7447b88c7231d196e016825086cf0e8c1b346598dc2246a305c60b25d1195e3eb905889a70e0c5ce432f920a1f7419784fd0e6e2c8c201c68d163d0d2e30b93ba865f241439b875f0a3a1df4175879f106a1ea49f68ce1199a0cbc2d1859309a633a432b869b0cb2196c73f921d0bde244c23888a9116623042928797087e0d2c201888b107e077c6fc8abf194a2b1a674c75f0f3e23dc489921d0da61f745644ce18ebe1df43cf82eb106a4fb43d489050e6e147417d8ccd065e168c2c98ce10cae1a6c32c865b1cfe48742f7891308e222a445988c10a4a1e5c21f834b0806222c41f81df1bf22c7c6528b3e99c31d7c3cf93ed11ee244c90e8cd38da6304e3ee8b40906b304c32a89050e6e1474666832f0b46164c3ed883519d1304e3be89050f3e0bac3af88f511621cdc666832f18261f6c5924ccd8fbe241226ac0d709a920d6482879f199a17c43eb8834999b17ec7414ca58e061e24bc58677082e528c2ad8b558be24eca482c737002a2d5400a877d05d61e7c482875f27da2d12482c905002a2d4264fc65d0dfa1c84b1c8c7f85b2547a639c7e718e9304e2fd941a981f1774605c6e909252fc600a8b4e96ab13f45934ab3809a01242af4aaf874e0d9a39bcab30fba1cdc7258b5517e22acc39b86150f164ecc3d4851d2b661b4ca80890d239e1a1c9828c73155d2fc63ef8ab297af1f7c63a4b5595661f6c3ee8b54974732943468c9e96ab1cdc68e8b4c95671cdc00a8aa9968a1a047258b4a920b1f8c4824aa380f64ec2249c39b0925241600a87eda4262d3a39bc7ed0fba1cda462c3bd2ca51cde39b8b2f0e6e30523f6c01516661cde3be875f09fe11ea2d8c7a30f161d5c2c4856b02ae53f409944d38efa0d241c2934d0f2d11ee1d38ce084770bac96d41f98c1a5df20fbd18303bb1adc8c54169903252ca00acba3002a1874482816915460ea45d1890502d2247c0ee91a30b622cc20b6c6ff098905a64828ba30efa11ec0b4982d156505a61d489051746077423d891f23462d540b38921116605a48c48b172356542a0b4c3a9120a2e8c0ee847b123e468c5aa816705d61df449092c5047624943fa88b3002a25c45598b0723562c942fc85910c4e18a40b68169251e133c269936f036e07dc0fc87f90a0a1fb22a8c4d10daa1c4a23dc015118a07744828ba308f608dc54c447b8f3e0bac49087370caa1df43ae88f709f6247c8d188b3258a241400a8ba307520d9c0b384692356174c59285f10b224a3c09681f50ac21a0420b855083bb24145d181dd08f62aa4559447b83ba241400a8ba307521df423d922f255660b45f885f928ba2f5a23dc7370d1a1a0423d879f05d624843ae877d0caa23dc49287f51182077448280150c3a2e8c58b8ab3169a2d242c984fd18fe0b6437e8797164a059c98285f1199911ee23d81dd120a2e8c8c4816718fe2aca23dc9210efa0bac3cf87370caa1d7447b84fb08f51cde4828ba3168511ee5d18015120a077449287f516861a0494382d912462acc5a48b0718fe303c37e816708aa5afc2e984cd0be2184c31385911649077648280150c3a2e8c23d8aa305d61df45d18015120a11ec5a1875d0caa0b2c0ee879f1242304c56588f709f6334c3468b4d0e6e2c5c6058b308e6f08fc38093070dda09f40f4828101625d3c3b995372d7e123439b4cd385d61df41d48921258a24943fa8ba3002a241423d8b43059608fc30e81dd0d1a2d3437387010502592c97f82b503ea0d04666c795292e5afa23dc015118a248c44d81dd120a2e8c5a187a5059608fc340868d16922d3432e87070dce5b6c39096e905022c1c266845501421b6c23d4c138ec20d24482801517460ea43be82eb12424b1446083410f2e07d42c88b2516864a8c3408b4895535d3463f4aa3a5fe4aaa482c3a90efa0bac3ad8ccd120a5a145478aa915462a22554cccd0eb60ea43be82eb08c650ec54ec6d9152524163ad83a90efa0bac5548905153a1b7cb694aa38dbe2a76234943a920b0bac1d4877d0eb62a8c66984fb1552118ca1d86990d3e24140b385d30be21b642ec9487002a07743e0835918260b649138b110b261e5c1a38a9ca877334c27d9401243a17c448685d3231a473ca2052278dda0b649134c138efa0ea43ad8c1305d62c54a408b410db24964ad54a9d878250ec54e4aa987521df43ad8aa31826005430e8ba303ba17acb3582d92a6e2aa4c168c7f123e1fcc9cf817116552aa6554963f155954de37692278e0208fc14084910e412a8e3ad801507521df455186df173317f4a004aa38eb60ea43be82eb2d722a8c5cc8af919a613f48d78afa9733))))) (q (q (q (ReplayFast.packedGroup 6 0x279c4f787f914e6205c1ff95270a56140408849efa8ba291a34cc31f0ee21a64a2c83b5002a247c3f989ef18c231ec6328d1b8d023096a2e8af093df1a64a2c891f0fe6005418f87710ee64e7c62d4699863e1a6448f87f3273e27bc3b98771186127be34c89250fea247c3f98921063e31ec18f88c10eee1a4434787590b261e5c454877105f6279c4f7918e8d331ddc94987c30f8e1a6437883af0ee61ce46128c1b1a36244ca804c258ee2309268dcaf126d24ec2673c3af0e5d334e2fe944a98f71b64a804bd9870e2f62621d12f1ee60a348894be982fe5294121828097b7174c31985d08e5f1f243e386a70e5d2f4e9cf89131152245444d84ff07fe4ebcb54861f0a492f1697a9708972313fc1ff852896d30ffca918ce0955b0ed4c084a3d875e4682503c6f30f91209e0968826935f1804981434b8ee21dcc39f834a914b1dc43b9873f0c3a0d2e2f7834a8ef310a433a46978c2e280a338d273239e465a1aec7011a390c7e18f877316210c7eb3587790eee0d7463a831f0da65404486918d0bfa23a218fc9af155a59ac3bc835d18ea19c4a8086cf063e26bc50386fd0bfa1ddc2c98759270e189c26696d48ce326bc3bc87772cd60d7463a941b0d2e19c45ed46978eb21de43bb966b06ba31d42c9891311821e5c11288a913ce245c3fa831f135e281c37e86690e7217f4a9c862726d2052c06c84430d2e22940328e4b1479281e5f593f92d0d26be3bc87772cd60d7463a8593063e1ce437d89af245e248c48f8925109e1fcc3fa95010d3e1b3c36985fd0c4e133496e8b40935f0edc3bc435d86ba24348c689af0ef22da450389af16d21de41da8bb096d30d74486918d0ef2293e3bb8a4b8df65ff2503d57f0fce2faa501c4690ba50d761ae966b26b62c04b358759063e1de43bb8a03165654d463d435d935e1de43bb966b0eb2281c5258aef155a2cac37d83ad06ba2f8a525d66b0eb24e6cb9983a302ce487434c86d3245e247c9d687e719fd281eb35935b16021cfcb5c4a03a6b64e042ff921d171a2e442f88b7d2ace2da24d7d3f9135e1de4b3586d3140624348c68bc52afd19c6a348670940759ac3ac921c93c71d6439c934526d21a74489921c8f571b4ca80477997a659ac5a28779121a334ca8047798ef217c45a2954f063d1de6939966b063e2d1438187590e821ce41c683bb06f21f749cd8167172250cc48993692f9a594c66a468ba94619da22dd72724324d6a18fcb3f08b62fa418f966b0eb21eac38787e718ea164c56d86f90ef20cbc0fd8c431406281c1d9925f290e1a2c344925912461e5c34f86e1109e339a3d5c45b0d0e5a1a22dc31f2cd61d6422d87ab0eee1bec4f18cfd1496293c61b83b324be07ec4918921123e213c46087f30d0e33fc34586890fce31d42c99501171a1e5c34f8ce7869a0a6cc05829493c71eac5f4831f2cd61dc43ac89e30fd2346c6738c41076e1b4c92c4ce7a4be247c3f9868726b63274633953519cd346e61f8d1b16c70edcc0849e3967e1f9c63a85932cd61c3c1c6831f0f561bec3bb82fb0eb22d8c1d1922f290e49644918921124a1e5c34f86e1109e22a43fa868b0d12278c0fd834d05360a5402380cd255a279e01c803d0a55278e4f389e30bfa463a5b1c2872cd61d643a0939b06f2545c1078d1f16c60edc95b4d1f876607ec88c85c10bfa446a3d5cbe91689116e1ac8be92cd60bec3ac94f31a3e116c3438d2288b71c3c3f38c750b2617dc94f93af266e06dc0dc88d32636116c3d554f3989e59aa1aec35d245d51a61978c36a31f18a4313814b01b2587a634c7590e720eec9c587dd27361b045c887d9122e17c4a344be9967e1a1c609488787764e2c36087d890ef0e341bc47aba75e13fca238b8d0f560e2c46388771152206444385270a4a044421d94f288b713fc489890d115249cc292918f0876136c22d9766863f5a1463a831f17d21f7c5f64c238dca3a0a5f4c31f2da65a145eb431f863e4fe45e9caef065e2b6a5e2c3af076a308a4d7c7e72d0d19c69fc8c68863f1cfcb35968518ea2fa4b6c831f0c062f6a18fc73f2cd65b642f889af135a1d6439c92e9178a1b7c9ad9259122a0e8c47096f10b16163c5e985830afe105c33881f50d0e2fac3a084eb0dfe15f48d58427012a04040bd80332a2e093418f81d0ade31cfcb6c85f125d22f149ad89131182245447087590dbe49643bb86870f2e2fac27584690dfe130420b867106662ec2b6cc77727024a4c5ed891f0fe64d6c5e296b98c124ba2b42caad2d0a5ae43ac966b0b261a1c3bc96d30dee17f43e193870c4e247c26687f3243a1b3c9fc96870e025b561688720ada74fe46215685ad0a2fa4b5ccc3f065e4fe457856858d0e5a149fc87dd2d0f31e41978c40ad0b1f745f5566b8ee22d0a479c5ff2daa23ca63dcb1f18ce2b6a621cc43065e31eab1fcaeb065e2b5aadad7ff2abf13448e55525a44a549467055398eca164c3bb938caa6f1c2426052a18de64a82a85c4c129eb112c2175497877a5f3aa40c09502f5503625986cca63b0b64bf452fb8dbe1cb4391931d25f5471691991c50f8e232c3968b58a6bf234c468924d231a2d6439687c691ab235491e940d0f92232c391869926bd51862fc878111d151063b39400a87714342ea85caa8730e74a9d541b8bea4e02921c5f524854ff621184c2a777) (ReplayFast.packedGroup 6 0x19ec18f860f0d0211f43b9825f197634141978c6f27f22f842af945d19b5097e18f860f0d0211f43b9873904be332c66286fd0cea105c9cf89131166522ca2e8cb484bf0c7c30786d90d0211f43ac8bab09fe540448a8913109622a429283f70cca1b9439e873b0dfe138cb578ccd0e4208cc0508265057a47fc12f8b9691170c7c340847d188a1dcc39c86fd0cea55e439d888a8d331f9c452847d063e1a343b98ccf0d322fd4307855f12a351746784699a7f21a62452c31f0d0211f434687e71a4d19ee18f868108fa19ec5a5469998920cbc641467b863e1a3423e8bcf169d183e3b9847d0ee219ec39c831f0c1e55e43468d2b0d0234a43b9847d0ee233445d58c750dfa0c7c39d873928ba33cc3bd888b0d3232a2445c6e509c6327c66646998bf64dfa33dc771063e1a3423e87e71a55183e340868d1a5634a437e888a8b2b1f9c5a7455f8f320a1c27e877b0b1e11f418f87590e7216549cf93ed122622a445988c111d65c74346810d068e183c1c68321294619ec96a841718920cc42af460f88fa0c7c39c939f12261a3464187e716be17ec63a459588fa14ae1978ae28a0311f41b38773191e140462a832f18590d9e1b38bd70ee60d9c3ef8c8a86cf1654280831f0ee6183c6258699114a32249cf8171121a49cc8e785b7252e14ac39a86ad06cd1a662fd945d190d183e34c85f70bf61404307945d19211a663ac85950b260c7c63d89131152279c48b87f5121a49cc38185010e724da43148627037206dc34c868f0d1a1a445398a1728aa27d234cc5010c1f183c1978e4b1851183e7258c4c8bcb1f7456f45958a021dc43b98c8d18a60cbc61545018ee2140423e8ca90fba2e8a280c47d16121c0c2ca85010776537c2f889e32ca62bea280c3bb0a0115a62af841726c914062ca87030a020c7c3b887730e72537c2f8939f12264da434c8c910c1e2eac2f2916f0ad24d9234cc69929bd16563b98af88a031dcc2808af88a5716dc2819653190d14061d1831f0e821ce4280852b0e06537c2f8939f122624349b492730b2a059ca199653192116561d188768a5711f429545018b2a0e8c23e831f0e724fe434c8501178d1a662f887032aa64e7c489936915f516561d1847d29be14ae28093f9178d14061d88c2c88fb1cfc28085f10d322ea42fe8c7525d22a9c23e852b075e0ed49fc8c188a5711f45ee831f0db214042f88ba90e7e1a642fe8c7525d21d642959259160514ae23e85010be22ea439f86990bfa31d4974860528ba2bea23ecbdd063e1b6434c85010bfa18143bb875907fe4d6c34689151226243446e889b115223048c68ce10d021a3c348803b0a56165491786a508fa11e406a92d312ca51744a845958a020c7c3408aa70c0a0ebc1da93f927622bc2295c5950f2e051c2954ba7876a2e9a553c77717ba0c7c280939f121a463452586050d0255945534bdd8a021a6418f85fd18ea18143b886810d1a1f9c6914bcf89c631825e5c58f18612ea6280860317512ece5e28d009753140418f87711752181466c945d0d02340a5d4c777063e31645d48bcb17652ea618f86d9187614043ac8605076a2ea45e7945d24b22f7261dc77127f230ec9fc82870a020c7c3ac86d918b22ecc30283b518be517492c8af098b3005456b4c3187fe4d6c9b893aa98371a0418f46998a0217f4280831f0ee61a64655868128ba32da5d4cc31063d1a66280831f0ee61a643028cad1c961a0465f469998361a642808777063e1dcc3028ba917962f22618ce3124bd2f2e7188a4a9753306c18f86d90d3214042f887770ee61d6439f9199300a4e7c486918d14962ea45e583b524b1306e280831f0ee21dcc6618c1b197218146598c9918d9306e30185008d331dc43b98c1b27f21a6260dccc90ee64fe460d8c2f98ae00546174c1ba7f21dcc3ac8c311836604462c4cc9a7f230c43b983b5183531663f38c58996f180c65b4cab8c0618146554c6d8d02332212ec26101a6097261dcc6d002a30ea630c6e50e7a1ce437e92d51a3a0a743904c1fa4e64e0a5d5c59318e927be22c935c8a0314044f78c750fce2eac630831f0ee2444c5d587770ee244bc4f78c1f17560c7c49088b30d1a0c7c3b88adf19ea1a04691ccef28ba349260fcd23183e1dc418f8c611756348c8898777225f5ffc3e383b727f22fca889c68d1901307e5d5850113de31d418f87710e72248434686811a0e349464c870526d233ba5d5c31f175638c49494bab863e1b643bb87591756500260ecbd527f2318a5d5c31f2fbe0c7c7188baa9767307c9fc8bac975727bc3bb8c610e721f0c37886fb17664da41da945d183a4fe45d54bb395e24fe41da8bb29ee7109c2604d2393de14046394c618a0227bc63a87e718c1347e00a8ae098cb1a3456f4c61863e1a3400a8ade93df27bc618c0150ee62b4a4f7cc31063e27bc3b98c6518c23162632ce312ffd31864f785010ee61f9c62b4c5b870e2b9a618c7710ee627bc34ccc5b002a30c2280c6990a0227be4f787710ee62c5a523c5910ac127be3bb831f0ee61d6436c9401076e0ed49fc8ba88a031a643bb831f0eb2140436c9401076e4fe417f45018a021dc45704501a8b20c7c340891f0fe631ec3b88b490ee21d642c98777063e516449088c10d1a247c3f98c7b124a1fd4313862901b222a43cb834d0d221a3c1da8c6105f6)) (q (ReplayFast.packedGroup 6 0x95c7684c3b8d625b12514cc75145130d61c4893298631ddc2fa875f1756307cab04c2b97561e5a614c50329193076384845f0995306e37f8055009e117c9454a0b8fc6282a60cc7030f125dba5fac19103163fd25f9c44b08a213025eec6ff08d21e9439096a5098929965dc8a65169e2f745f985fd17c12fce2f88469230617f468a4bdd8fca2d32532caf317722d3c5ee8a6517e52fbe02880550b1129962f88adf076a2fd4234943b14ca508466e4a658f4a0bbc53283b52a6a1d6c5f78ca124b21b6464e4bef876a1b7c9919259121a463492f93f917dd2fd656f8759076a33725f9cb4f0bfa2ce25f0cc7519812f765dc8b4f0c0a2c8a5e7c7492e212f1e376928897732bcc1dd8bb8978b48ec3d280f50eae1464286954500652ee6b298bb8977f187c85d4bb9977217ec5914bb98fbe2ce25d9c74727cd2ea615491e297470154b394b5f88be12341f684c496ab037c581c26f07c921de177887695f30e44bdb874106ed2a9e37587be904f0bac4134a7d82aa509253dc0650ffa220440896c7083929ce9339048852b1be414a4a498df61dc2473c6f7046e1b8c4734a358dd60e5c12194790f7d28c61d491d6942f0e9c9f549e787b2486a4b2c0c5269e50124a8c1891efd23c622f977291a71baca1c48a5889210ba449c7810c0a1f2a438c0f50f4a1b0c237977a8f8b1e94bbf85d28ee7195436c924f25c91dc63e287710e5252623b8d22f0e461f1234cc6d30f59183e36d87630f590a561d2823b03f621c414a43fd847e0ff22b4c0f52946081c11583228abb0bd4126837e8ab70494ae4947687fb1c2c9524367811e00ca1a5c7a52ebd0c7e07a804300820c9a18dc0f506460c6c194429da41219da07bc62322d103d617d8759063e0a74307877b09fa163c1a5879d01ee4e7c9f68913115222cc460868f0a4a149c3cb83fb01ea051c34084fd0c02156cabb841c81ef0c7c346834b0c1e0a742c7854f0ef619543b980f70ee21d6430087dd0aba0d9c20b93df025a23c445894c10fbe0eec1c6970d065a168c9f7904486cf0c7c3468771188d0d2e1b3829d01ee1cfc1a5860b0c1e31d418f87710eb21ce417d83fd2f9a1f741dd88d286cf1a64334831f0c1e0a742c7889318620d9c3cc80f70e0613f43bd86550ee61d6439c88a5122622cc46088f726d21a342b485f127662f1456f48a5863e224c36c95010c1d15a63bd8797066215a2449c0f7063e1dc434687dd1a0d1a66307829d063e1dc43ac82fb0d3231d460d8d0307fb17ec1fe48879e96069c802405790321fbc02b81108abb1a349b28d2087fb13f43bd858f0f3231ec9f68913122e22a445988c10fea1a3c4f38ab30aba5c743488331231d0a7618f860f12a20cbc340829d01ee1ce41fe8615110e30921fec3fd063e183c34c8c75114a1a0414e80f70eb225941b3889313eb0f14b29436781ee0d9c64a496587fa0c7c3468681053a259414380f70ee61864a2e8bb287fb0c7c307869918ea0ff44524951863e03dc3ee8c64914b03dc30788a506b20c7c3b887dd11a71a3447848a58c1e03dc3b888a512a20a7407b83bb2ca5229614e80f70e721a1c469829d0ee2517463e455f84860e4c8f2429d914a183c14e855f13ea30d214ec0f70776285c4b282870c1e03dc18f8739071a221c9c595170fa61f7c63a8bab0d021a346758c690cee06d414e94c3040d285e18f8771114a1a3467749f5865e318a4f1c32f15bd259607b87df0abe183c07b896513c60cbc3ee8c3493c725942af80f70fba30724b2c55f01ee1ce44b28615276603dc4f187dd1769278e07b86150c1e1ce419788870fba2efa4b2c9650abe183c4f189f5142e2eb41978bb8942f0c7c3078c7507fb31ec48982fb0eb217dc1fe49f5863e183c63a8c7b122603dc17d87590e7227d45aa83fc93eb03dc30789f50fba30e24fac32f0fba31aa4f1d3f9063e1a04452945d17dd25962af80f70ee225943ee8bf292cb03dc307877127f225463ee88f1988e0cbc64048d38c32221a449cc7b1226230445483ff285e5a8a1fec59309fe22a429283fd0a4e4b5c9cf929f266e24340a288d324e64c6ca1980d901e6044440d88930d1a136a452c7dd01ed222e0b894370e6a16da1a5c699069603da2dec50302e216f241ac38711e21cee94e92e48d331f7c07b460f81ee1dcc3ee8b150abf1a3418f45018dce50fa278c1b70372587a23ec1c904a1116e37284f104bf118c2eb849a81ef0c7c346847d01ee183c12f8ca70d02349c3b98ccf1796254207bc31f04be1d643b9847d0c1e157c22d8501273e243493982fb01ee1164a2e8cb511de1f9c66240f78d221a3c27f935b1796244c454976901ee5174524445b8d221a0434782fb194629f453d8ccb01ef0ffc27f86d926b6116c48a8913113622a4bc396a9289e2e4429280f701aa0524989455f84be0c7c307868108fa1dc43b9855f1946341466587e7175630c4be98cec8cf70e341be455f8fce1ce437e8675082e157c307825f0a021dcc23e8cc527c2245c3fa8913118222cc51a8a31063e1a4434782fb0eb2517465a877b0b2217ec3cb918f025a15822afc25f0a020c7c1ff8bab0ee61ce437e86752af21dc42f7917928ba168a12fc67b063e183c340868d08fa1dcc39c869904be2d1c6678d091a2e31ec48988b30e0a20d4a2e8417291633c212fc88b0d32) (q (ReplayFast.packedGroup 6 0x4040df9557071a191c935817e9043069c1e18e44883318d43a9810d0e7a0c940218e29028e013c25a809518c648ec7308d9701de3484088881510423644097406181a60f8c70a400d801a03440658d451aca00fc02784b518c639840c98d96801b18d47148225028e198400682fb060a0c0c6f98e39008607bc01181f1065609d403c82531c0a351403080a5010a021c91d8d6502024d3c6cb828708310186403880b10ae3802006c6351c52051c42a8d2b1c8a06ec6aa880710a636341e68635021a1d4c39e83271be638a40a38e1521ea0034b8d8d44801b00e412b80a5293a261400680610ff143d636286b31a4a09fa6c6c635021a198410b8e151b1a07c4195825325f238141618287051a4d3c6b24d8d8c6a0434714814700721d4c39e83251b220d44a778867000a03c46c692849b23197433091df1c0a0ce46cb8101026601f46434d558c6a38a40a388190222045c2c980f11cba53246cb48558c6a38a4418883310aa35546f98e0105f63642700c6351c52043410b8e150442051c01c866103e20cac1298e05298e0b0c72b828d096235926c8c6351c5204346aa8df3042e38541108831105e205c0a380390222001407887fd1b1b21946cb4d55906220bc41c8817028e00e410e83050222001400887fd0d1e077a31ac63507c2376c1e58e451a5706640ca8d279cc212d46b24d25ad6e397a691c071026531a6152934e9047063473046358c6a20e401c8cb91c0a012c34488231c2a08541f08ddb028a3494143828d1aca580c69383e1197238144118e15042a012caf180391a8a348c6344d279046385465c8e050072012c31a88390d1208541f08ddb028a3964af18d25051a359402782870e221ff445088170cc2197c9a7809500f601bc03b803301de524426e96e71cba1874b364d259cb21c44af182c69a4719841298257292637ca411c8231a4635940ca8d249a2f03cc68b4d238c6a20e465c8e050d12205c0278d271be60f746ed81451a4600fc046923b01de30fc71c8d29860e0442691ccb91c0a18d441c86891a4e37cc6a28d2307a238e2693c04f046218d496086610086570c0f6826d05f6094c6a2949d2bf204f46dd8c631b2d348e12d82128d13396433080db019e035470a8d651a8a30fc13686891c7237cc12982128c6b32e401c8e050096348c6cb813d043234a43fc86351a4e396231ace051a46365c6948635112211442248e5d1cae155cb3b4d2781b6036470a882387ba376a31ace051a46365c09e82190072012c4118d290ff21d143a9874b0cba1cf431a8e5d2b6e0fcc72b8d27297d18d67028d231b2e04f410c80390096208c69487f902c634ac2a78d211cc218d42d54d2b81e204f40978d27867a39141e38d271c2934a66cb95e30872395c25684b11cc206a46b24d2781ae0f246ed4d25878e3912691ce0507be385410a804b0072219469287f901ae348a692c1451a470f846ed4d218a9e197432f85550ab23974a7a8e569a3b012c10c87f883fb35fc6828e050ea6197439e834703fa085c0fd8df3064e0c1456341fd83fa052c68a41fd83fa365c20c8d1483fb504c0fe4d1587c6376a65dd4131b2d07f61a3821703fa0ccc1e68e4490cb10c465d84391083323c72b42178ea61cf413583252bed07f66bf8147042e37cc0e0830503fa210443283508d130234a8f441988320ce410b804b06a234746f995e503820c040fe8e39108a1a2406580d101ae35946a28e15187f023405946898cba1fec344868f187d106619c821700961d143a9874b0cba1cf443288671042210468a820300020044097854f0326063c7308d65096a396406c92850862106268ec339042e012c330835105f657dc0f88e1504a6035c16188531086345410180010d121ff268bc1450221106620c83f31cad345610b833903f9341e06580d71ab9340e68181870312354a682c65d0cc208a41054ced99da374a679ccf31c01340e6c7819b1aad340602086610cbe025407d803299eb0bac11b87b299e70ce46c94c8581f204ca60bcacd16c32d441c28af689a72d8464284d3182d33be6c8866f1b3133b6acd8dcc99d71b143a983cd07b20dda66ec65d18b13366306957b24ed33166628e64998333046ee4cd1888a110c7394cc98cbe567a662c66f1c1133063378dcc997710fc2228e5c99731974330955c9923197432f8613085d0b6e35986c52bfa1aec04182db2d7e324413e4cb78cca37ea640cc811c3532ce54d8af7070e2d425fccdcf04aa37525b0cb6107120e1c5fc4cab9a8238e423b8e3a995334dc6e782571b95329e0f683170501328e6c68d55031e36aa650cdaf1b66095c69a4c9f9b96374c1808dd4993b38746fe82571a99326610e82211bd932561fb8548815b010c3a9873d064a03e40564c9180861b14359828103d203a40414c8f8cba197c2b8842e991b14f463e40ada4761acc32f9509015a46c2645d5bb1b9532261828dfa990f0e640f64c8381ba020a640cd790a46385263ec44f2d3109ae330826b045a07b263dd60f1b9d31be173876b046e076498092e1061131b66fe86651cbd31a66ed8d451b7603440a2928698cb37d43328e5698c70404b0a4c6186060c1487a4c5f8bb2462423186e50936128c279968c98b32d143408b4a98a703d4be8930c989b2d2c3438b4e989731d46624c4988a24aea622d093213e) (ReplayFast.packedGroup 6 0x105c05e89851b77332407586511b2f34ac0df48198cbe377c2268cc91a4e5a642078d3708e200dc04380c9014e201c40c887d0a3a011c21c8d971bc632346b994b31b1e36ec6e981471bb708943fe4dbb997210e420b8cc10842153caa64d978872011c3a8873d0b165a2c2a38dd32baa372c10f96cb2826363a6c8c417017a1aec36184cd098932ee65d93109b1b1f9c0df4d7f9d02155c6d14d65870e1eb26aac7510cbe1cf4209840f089e151a6a2c6bb0d665a42695c0450ea2197c03f807d00d201dc0b09699081e16cc6954d2d8c7a06fa695c7510e7a102c2a381592c8a0482693c65f089a5ac2692c3cf0fb134563268d149a47197c04784972796598a1b3c05102020d9a690ccc91bc934560758d0b82c206fa65dc6c50ea60f3c1ed8376930b1aec36184c4914b1aec263482384163832011c7dd19b900462258c8e801b397c0068011104636ec006863100463982411c00d0c62208a410c7450ea2014402a858483bf013ca11400d801a35fc4528ddb02b2077c41086bb0d862612452c00d1afe229465d4d018e3e5362648c0e5037d311e24885ee9883057422885aa930b06fc93780eb01be324426248a5801a35fc0c3818f1b761a246b248658cba342a410c8212b8d215607c923a9043208472f48418cba576a410c00d1afe2084af0855290431aec3598e5d0f2a38a441084e307be1c82410c7e30bd51a0e24d8635ac9613122a9c5390bd10a3e17d957a83fb1244a7641df9cbe39840068d7f03be0a3c0fe96471cba18846ed84e582b24c620fec1df0e8a1d443a9873d0f8a07f46a284912bc217aa0fec1df001a35fc14480a1051e077c730800d1afe1d143a886c50d66397431085531bb607f42c183db07c638e470a828104b22a32147ce6103be0a3c0068d7f0e8a1d443a9873d09ca1f143448d650d0618d2344c04f1a01154e2a785530832395a31ac0bd1cc200346bf80410d761b0c2658449083256dc52881971bb51396af0828f0ea21d1473081df0c6a15fc2588d6517de00346bf80410b06108c0a885eb09ca020c341c197279a376a31ace5d0832395c2a98b1c8833197432f88a4851f077c0068d7f05131144afa41df801a35fc35d86c303be376c0ac81bf01be131a0fec1590082014407c930901be06fa0efce61004606346dd41db97561662011c00d1afe01040c981971b2e35940288c62802319246ed400d801a18d4714810d0442087470a82171be500360068e590c6a38a40a380111b2e03c40ed8d4503be044440d8023107a1a0a0efc6351c52198417d8305060637cc71c827503e1076e0088d9701e201240068e590c6a38a40a3810d007234b435d86b30cc20354011811105f60c141818df3042e0cac0f88e151c0a578c39082532bc20ce438891e9188253746238473051e0a243b94023809218d471481470072206caf192848023003472c86351c52051c08680390ea6197439e802303fa206c34481db1aca011c3fc8839104237cc19383050222004420c81de86cf198432f803f06cd20860068e590d1200e401186351c52051c0ed8d65008e1fe496081fd1036014408686bb0d8a1acc330865f0086085c70a882105f60444077800b01e600cc6dd808f1a8a029412992090e42381415a8711051a2ac2410c635021a085c70a80471c52051c01c8661065607c470282532b45076e0068e590d1207f440d802300a218d47148147007219844108e1503b637cc0218c631b7603cc08882fb06060cac0f88e391c0a094c13a8d1d1a8a4b0403041db83fa206c4108e15001a3964344802300a218d4714814700720c14b1381111b7600140088c630ff200fc41c8d4504ae076a410c0510c6a38a40a3810d042e37cc1829627022236ec0778d2318c51a2606d80d91a2a38520fec00d1cb220f40fe868381b6033c3448e151aca38142cbc22908630a8c92841fd8072003472c80230c6a38a40a392850096381431a8e2903fa0cac6f98305126907f608687530cba1cf48ef8326804710c4220843510823972006c00d1b7603cc31a8e29028e008c17d8111103a21a408687530e7a0c9c192865d23be3814b048e4503fa0f0c6ed41fd801a36ec07986351c52008c17d822529de04343a9873d064e19748ef8e050672365c02581470222205c41782171c2a206c01c80d703764a1430e818d0862165c7308e5d02ae15b42d54023801a36ec0118ddb031a0624693402387c607f46f9800d1b7603cc31a8e29028e008c088881b101238543418d4504ae0182341c68329da124472f468383fa37cc0068dbb01e618d471481470046044440d883d044a197412981e108331a0456341fd801a36ec07986351c52051c0118111103a21a408682170656385470291fb06660f3c72240618112034c0524023801a36ec31a8e29044a051c08680390e8a1d443a9874b0cc21cf418283031be638e40218217004607c419582751c2a094c7028d4501a6012cafc88070ffa531c4328e5709624c3a006c6351c5200346ed806106060f6c71c40618c6a04343a9873d00c20c9c6928e29083207f455b44199be6351436286b31c2a09fc12b8a8280c300346ed8d251a8a018431a8e29044a051c01c865d0cc210640f8832b04a63814a4e804b0ff22b1c3418ac4883310646b286350ea6043439e8325001a376c36188551042365a42ac0eb02a6)))) (q (q (ReplayFast.packedGroup 6 0x1474a708d9a83f302b406880371a8a00340598cc90cbe14fcb4c84132af201fc23894ab2c260224053880703f2531c73486251cc907e60fc82251c4102ce45d80b30cba19842d9807901da082c34245b3815a39140a6865f001a22ec226840f08e21d4439e96990a8e02cc32e86610b6636ec410820b0422353470e8c852b6e48a46cb95b91cb21a2472b4c8591760034226873d10421974330820b00fa1d44b4c8c850a8d20862d980b30d0b3534ae980ad016636ec722814d0cbe003445d844d081e11c43a8873d2d32151c022865d0cc200dc72e95b72452365c6b987f923d24b0412980a72cf6021404486852476047407d81f119411a160278d6c8b673914059865d1a0a16cc02880551042259c4b1895319de155c3428e5f1a8d16ce682800d11761134b4c865f081e02cc02285b31a9a397e68280ad1c8a053432f800d1176113420784710ea21cf4b4c85470cba00dc0688e5d2b6e48a46cb8d730ff24b04053967b011235b43448dc49cbb02b40688037029a003402282d5010a029c9608e0d088a34722d9c7510cc208446f585b303dd396601b91e90ffa094c12b8807241259546d74e57806e1ff48f4880704a6095cb3d92091ab1391600688bb089a1d4439e96990a8e02b472b8d6b031e391272bc8bb001a11343a8873d2d32151c05686891b86061c722d4131b3d38e6053967b011235ac3448dc291773a040568e77001a197c35980b30d86128420784470102355445d82251c66197433095d5041637aa66ccd392baa34fa45dc8bb006e3364aea8e298f2a34fa45dc14d1cd60364ad695c70e1e485a0fcc225043e38b4aea8df683b7153c2ab95311b3502ce056800d1a4e02cc08dc0d91ced02ce00687510e7a02cc2a395790e8a39ac08d8dc506ce16146bf8e28823702b408d8cbf2cbe02b40068d272b5a334405996051aaa11c473b88bb1d0206d471481f903b538a632e8b210d022c7a65fc1871b4502ce0068d270d761b0c05986892b06215602a84c481671acc05995d5001a349c66880ad2b5a1aecae387211c5221540a68e8090ab1aec359800d1a4e1c8407395d5015a32fc71c8deb10aa0234b1682cd018921566ac88551ab538e611895b09c5308c432e86611b8636bc0a6821f10aa082c6d848558076012c96542d580a22152059c2d52b8e003469386bb0ea61acc330873d0e4209b419180b3011a38a216ac11b001a049c09095c7004e349c02286bb0d8a1acc330872105aa02cc136951f0816545216ac02700421aec35987212a3e039c16a80828237003402287510cbe1cf403f807d00d201dcb4c840f0b66151c08d93411a1938a66908cbf1c2b35ac3ca8d5e9c0f110426c92bd0b3122ee45d94e89be710dc9654dbb81ae034469e4d97887211147344d73809a012c7034d45829a34ae0a58e2e99b300ec01b8d38997f0624056431781b25842147c039007635d20b4ccbf0d0232f2056c00d051e05a418b80df015a193c6cb40ad87b634ac06f804f0e8a1aec36187510ea61acc32e865f0e7a06fc328863d07c60f842608447245255e420785830a8e128466c962d015a0c8a690cdc30f2a36d2482cad5002a2ba218bc28f062e003241dcd7d2b2105a61478169001a35b418bccc91a890a3e0b4800d1aae348418b8dcb043e00ec02780450cba19846ef84431ae632346f189051b9e37cc06d8dbb10765b2c6c780f924760234654955d1b9a0a3c9e84dbb8d1236ac4038de50cbe14fcaec84131a6e11c40449624920b35cc6ef865f120a035469b95d91bc9241618b8dcb0b2e37340e080e11ae632346f18ddf0886087c01d804f008a198432f8dbb1a6e023401980f91b1e050c482833d0672375c1e58dd29b7737340258ddf0886372c10f803b0cbe38543fd884507be374c6dd80a11b9a087c36186b3094214fcabc95eb198208046c74e15991a378c0a781431ba6363c118920b1c2a102caf54e158cbe36ee209853f1bc935ce6ef84431ae636ec69b80d51c5238540a381491ba64d346f14e15862e372c2cb8dcd0382012c10f803b008a197c3fc92c1102e38e46d596551c2a529a71cc5971b9a0384027809518c6363c482833d18d2375a714cdbb062e1aec36286b318f61c84654827f152d385628e8471082503766eb8dcb0b2e37340e080ef011a03746b987510ea6363c085833d26a253946ea88151a5136ee6dd964a862f0c5c6f24df38f2a374a18bc3171ba6569c218c7951bc50c5e6908ddf0cc208bcae195d503da0bec18b8d731be6378c0a48de50862381624b964a886300e412984430d8a1acc69b828101aa527468e84311b9937ce02780450d861acc32f844f2b4e058c2078c83094135166a295c69b23085412c828d2a6532ee4a38015127d206636e838725d518ee31d84e482d3003440c8cbb1bba364432f8447081e55e432e9229017a1aec36184c70af2363c0b48dbb892e37920b4c4710a3a1b0c3598d37094259ec29f880702d235ca6c8cddd088e55e43a8873d199212b46f381a91b1e323ca098546997700346dd800d017a1aec3618cbb1b22131265dc0bd0d761b0c26280450e8a1aec36187510ea61d2c32e865f0e7a015422392292af2131c20795a50af2558c2a38cbb261d364635d86c30cba131c914865f088e103c30695790d6614fc9aa8d96903300346c88df31031380609e91f49be7) (q (ReplayFast.packedGroup 6 0xcce199800d0016569c6468d5509c61384432433389b2039c1998351044a088c707433388860cca1a8c351001a002c02f8c7d0a3a58cc05644d98d761acc073872106a2003400595a7191a3554056805f028a00e42388c7d0cba0ccc26c844310ca166c91495cb1042137a26cc0e70cba1984108820b2ba50d4607380ad01b2035c70c41db8016076c6b395a51add076e25884b51cd9039e073800d0016569c6468d5508e231f428e80ad00be353406884d91cd60d440ed8dc489b3003400595a701ce1acc6468d550d86128422784b12b4a323c6b68e890352368a1a8c0ad001a002cad380e71a9a03446468d5500be051401c847108720d446b6967b100e4b04a638d1d044a383465c8e3286a3003400595a701ce353402f8c7d0a3a02b4022804f0b2e318c70695851b450a3e06881dbac76517cb2a40e7801a002cad38c8d1b12076c9a8800d0016569c05680e703f335b40c48dc481cf02b40a281db26a2039c006800b18fa1474ad3844f191a01143a88753009e02342cb923b01de042c0ab8c8f010635cc735821103f210e426441db81ce0034693800b089e01140ed934d051e0602199c00d0666002a147c6c30d7621520edc0ad00be0514006800b191a1984136828f18fa1474ad38d7d022e206c0ed81f906a2188c6fe8e331d120874ad28e6b009a10d49424351801a002c6938333ab4e39da135c439250907e6006811b9a4e002cad3811b0159076e006800b18fa147402f80ad028a19841368c8d1afa045c40e886901ce349c0ed805b01b20c5c716808d0b2e0d447048333018a0a9472441db801a002c63e851d00be02b40a2866104da32346be8117102e593202fc00d00163234ad38d88801707e4005805f043232e4705405f801607e40ed805e81671984ae9826d1bd5017e005821904d607e400680b3199202b426c8e090c4a017a26cccb903f1125e36286b30cc237b465395c280bf017c02d82110cc232e46bb8d3b1bd6570c0f682fb04a659a2205c0e118d1076e0ed866104da32e4ae9426b801607e4aea81db997237aa005c1f9001a02cc05681db001614fc0ad94ab1b86061caf58d9e8017076c1358e69001602b400680b3199239cc06c96051b0e00e4a638831190909ae00580ad001a02cc66481db1ce603640fc834719a2197c2239579081e14fc2ef8471092e581426c88971142256c3fe400b83b600340598cc919a202b432e95cf04d6352c00592292af215e428e853f1b3e5384ae6400b83f20d1c135889703b6352c056800d0166332473980d919a2208473485b308e2002cb4c840b1b86061cb2a8d9f100e1ff4af59604801700340598cc9015a147429f96052b9a1fe496080a700161322205c00d0166332466881db04d6352c0fc8347112e208473485b308e202b473980d90cc201fc040840b295658143fc92c10156094c0f68dfb04b60f5471e45b3815a00340598cc91ce6036432f8413081e147429f807f2c0a573403294e119de22042648d9f2c26004ca12854f2ca109ae056800d016633240ed8e7301b207e4668865f2bb2125cb0295cd0826103c28e807b088e208467794a52c25076e00680b3199202b42d980ad191218940fc800d01663324668826b1042053432f88bb00721fe403292c1102e22046508413081e147403d81db19de584c66294a51a91331673296e729c2045c0098d9b05f6107ca738cc4994300340598cc904d602b43128e6508e2125c6a480a70016003cb73858d083522ee0568c890c4a07e400680b3199233441358821029a0d1c32f95cd0a7e57640ad84131176225c6a484712d021fe2644d5c70fce570231ac6bb0d8618d2642c1bb0159225e01c803b006e33646984821997235ca0edc54f015a05340068cc91cca01342ab8d9b02aa50946df8cef03b6360a2d9c0c7062e577c046966284d700340598cc9015a197432f8447245255e4207854f0a3a11c424b85df0b66577c13545b38166003432f8447081e125cabc853f199202b4ae786252b9a16cc6a4426b829a166470388971a9200dc4ad806483f30034059826b03f202b46a28cc919a2197c410851d0a7e32147178e2d1a7e35ec31280d9092e00e420784471c5601343ff87f90aae205c6ca963b06ce36d2642c00d01663324410853f194209ac0fc80ad1a8a334464480b3001a14fc28e8cc9015a1e5473980d9190933be07984c8994300e43ca8d8699130034059826b03f2011c3ca8d4b1c0a35aa642c0b3015a00343fc88170f2a361c6a5963b1a46370a410c00d016609ac0fc865f0826125c342ce291a9509ae36286b30cba19841088223044a087c10c8e0f1bde380c0f6826b240907e600680b3199220840fc80ad01a200dc6a28cd10d0a59bc7154821815a034401b8d45001a02cc32f88210f2a361c29f84132af211c473494c7100e38e245dcd83295636fa410c1f9015a351400680b3199233443428795104239a2342c65f088e55e420785df2b8107e60568d45001a02cc6648cd10cba573c0fc95cd0d0a38bc11288211cd248a4abc85790a3a53846cf4821844a02b40688037001a198402694c70ff2201c40b88210a3a5b9c08b969300160bec6fd967f0149208601b87f9102e198432f96990826020423880a723d2002c129811103da3222342c0ad001a02cc66486250f2a38b22d9c0ad001a197491495790af2) (ReplayFast.packedGroup 6 0x1d2c32e873d01ba013c046805f2c5a042caf080c501f217a40df926f0b82058409883f3098103e600583f70e8a1aec36186b30cba197c12f86430c6605fc12584c1085e02041c795f080b7017402c805b01f2031c01386b30d86002c1fb80b50936056432481be81f305643a986610e7a017c09080dd04da0f5c191405b80b2017402d805f01cf0f7406ed5f31aba033c70c405babaa016402e80c70d8a009c1e983dd1239016602e800d018e002c3a887530cc2016402d8ddf019e036c6ab8dcf011a165c02f962d04da30fc6e6810b04a6372c07380dd2b32147420340dd993e33b455b405b801a016402e80f9001a36ac02e805f1a050166006805d00b2046c6ef405980ba003402c805b018e198406780db1aae373c02f868904da31a406e411bad6e379207cc0272bce3792073c00d1b96165c6e681c10ea61cf417d832327a220dc07383c71bad017e01f86610cbe077a02ec05f01a603e402e811b2b6e10640978e171b26034c70d8557001a373c06395ed01a6002c1fb87510e7a15246408b0a825f046c02e95b70832003432e812f1a0a0f746c78de3198237742ab8b20825f017400683e30862374a08dc11b00bd017602f805d023703540068ddf01a60f8c70c405d801604bc02f80d3019235742588e1707d2364c08d816108a203e402e87450ea212d42c48e1f0b4a156428e841b1122205c70e94b30a7235e2097c3e30237017c06980c9001a355c6e784b5096200342cb8cc11bba013c6c78451018e002c1fb87450ea219746f385890ab2339451f8c8b030208b410b815d189103e602f800d01f2046c326863f1bc9046e06a800d0c9e377a07cc7450ea203e4306858281f3017c00680f90236076c0f0812f1b1e191c6d141e19bc6191c74041db80160fdc36186b30c8a128a097c61d01a60324006805900ba002c32e86511aae373c6ee859707d2155c660841f1926339443683ff116e166208dc0f900be035400686bb0d86377c73b8633098103e602f80c901aa002c1fb87510e7a10646cd8d691ce612f473d8555033e36fc34485491b06148c657405f80be351c0068d37023634bc06680f88237003469b84b10235017e699805f1a6203c40ed81e1025e06a4697412f8ab2002c1f4800d1a6e016402e8a81083606ac4408d43104a0ab40978d3b06720f2469f41e1833e34d20edcd4f001a34dc0f081db1a9907860af81610d09076e0068d37018e588a08dcd4901b603e61f18d3c80bf017c6a480db1a7a00341f18d36815b0564b11405f801a34dc056805f082e1aec36185f1099502b60068d371a661a2469a819f00bf18ec6a7400d81a2032c02f95df1a5e003469984b50326353a006c0d100be0034aef80cb1a5e165c69d84b11a8e19bc07c804f18c602b207cc00b0cba010c53386651a7102b6068805f019634bcaef8d35096a06346a7405f801a0364063805f062e30fc027808d0b2e38ec70480f9023636fc056818b1c91046e330826d1bee560c6c1821304a65aea07cc0d900be1984006826d1bee0c5c2cb8e090382013c01f808d247603bc61f805900b6031c41b883d103603e46cd94e501ce0ce472483c71c5903e671d803f05aa34a46c140e780b6031c19e94e480bf002c065805f01ce359c1f4800d0cc209b46ac8665007e017406386bb0d86132c07c805102361144b1a81570a3a020c20282291106356c4369630823700fc02f8661001a09b40658d5901ce03e41b38d670016199436287530cba046c65c83d11ab635841be96310cde224457888392c360e0cb64411b8196017c70a40f98196359c00586650e8a1d446a980f908a235ac2c28557163d03e60658d5300160034332865d01f235acadb855719ca19bc6828d5a81f3032c6a9800b0cca003402d80c70cba34146ad96310cde22545348845030208046af40e7801a032c02f87450ea2106422484ad1ada039c2c1863f0e3e5352073c0cb001a017c005866104da35643328419089212b46b684911ade153c02c805d00b60fdc3a8873d191e35ac31080e70a3a15242cc815101f2048445f94ed05f620fc12981e081cf35ac00580e70a4657ac6a840e78c8a32f202fc05f2d6e12d41b38da303263a2202fc661001a09b404684b50962017c063818d0b2e002c3a286bb0d8a1d4c32e8db11b5e36f4b1881c1015a19bc44a87d906fe36dc578884519ba0eb4a7540ad854a031202fc00d018e371c0c580c5054a394a006c0d701b2341c6dd8e19011a579c70e400b801a02b4073800b023636ea005c00d0016569c0568c7d0a3a32346aa847100be0ccc6a6828f1b8a01140ed8da300a258dc6318e89032e35b20edc00d0016569c24b83331a9a017c63e851d015a53840c9843903b5125e073833306a308441118225043e125c70741db8666017c006800b2b4e32346aa847118fa147405681db051e353cad28d4683b702b4006800b191a569c19986b31aaa1b0c25081db031e0034005844f06a239b46478da686a356946cc96371b790cce006800b18fa147402f80ad1a4e0ccc1b383512c76206cad3844f191e39ac026815700a2051401c80451cee10d40c492851ada08446414333801a349c19980ad00be051401c80e70016569c26c881b1cee38746d1862300923a24ad28e6b086a088c94244d980be00340058c7d0a3a569ca598da286a3003400595a71b89))) (q (ReplayFast.packedGroup 6 0x1f8c4414035912a1a0421a82e9006a17fc19e93f913d2005457845ff81ea20dc0388041008a01d4a2e85ab0a9214342f54035912a2564038806f00e601d44b993e1121a46342ff92d9006a24ca2ffc68d067a223c2fc935285d301c4020804500ea151441c85ab28ba294a01ac959112a0cf43bb93e11226216c340875d006a51744cb89e903b20e241a482e5061100d6039807106ae4f8448988c10eba006409a8035130e30244c840358d221a3c01a8349127500d60ec93e1122623043ae8041007e00d40218b9f1daa3ec43cb900b05ca0ba4051813d0b2213960249332886b01c403a8895086a13942d5868128ba2972272c33d008201142728c29146e142c2a487390bfe1a0452e45ff80e2006445b44e5867a010402284590eee298c3b7854909f61d542858a370bfe16d446589250f8e0e8c4ef801509ca280221ac43507460ee445d4435921622ec19e88950bea1a3441f875d0eee19543cd803511ce2d6460f88c71196234447f88b311ee249494988bf138e1644941948b0f2e189c559833b086a1a444e982e7231d239e28189c711cd22fe45f8b4691cf225434088bf111d22ee45d833d112a17d4346883f08b21ddc3e3891f249a4cbc4738681117e271e19e945d13fa00544ed48e79412290c47395aa92172254346896b1216092441f833d0bea116444a80710082011403a891f249a2d642dc84fb02ce0dfc3a085490b561a04a2e88be921720fc19e85f500e201040228075252622fc27287410eaa1524a2e85aa89cb09242d784e4917f1f8c53b48bb907e225434688bb25b224a245dc999051e29fa41fc33d0bea16bc44a86db0eba1ddc98f92331216344c9e292930746059c45d883f25b2222a41fc33d130e005441f89889177225419e85f5278a059c36d87770eba344c91985af117e22ec1c3854c917f0e8c41f48bb867a51644e9483f8f5220dc124837f0e8217ac41f48b7885a4d8244bc5f52ffd225641b833d0f8201c40378041008601cc03a8a1914b2225453584f909a2279400a8a0527f227241ab834921d23f4c18387e90722451a44aca59106e286444a87e314dd22569f0890d231a0cf42fe833d28b2279241bc33d0f8200fc0228837199a1fa2448c68714cd223e3468681111756ac521488394aa21a63468a4c862f17c4996831690cb010401f804510ab177c2a288458c96129241fc0710082011403a85452a1a152a342c2e506922e7a337c50d008201143b78684867b0cf4337897a907301c4020804500ea15148d785aa906f00fc02285e30dd2117c25148318caa4b0a412c25921c120762c8877b0f2d1a162ed854a8cdf0ef4342861d0cde01c4020804500ea594c2d5881d0a1a152439c97cc903b010402280710c3a01d42d585450f5217ac01f804512be1a34666896a8d370e3c15646858fbe2562337c7db12e5193694b86ad1115190e0d1819b201116ce7a7819f1e3116968468307214516663aa854a8b2f1ce43a3854a8aab1d542a444e58032005c0be837e89bf4184a368ffe880f087c21f94e0878f17ecaa8428f873a0a3a19ec3c7080e0cf226cc78b291d101e3ee83c7129a101c24bca09065e27aa203c3c7129a101c48987ab0fb627b41978a0c880f25343468406886310c44f244078d0e1c2c1de88c5086227a420389da88630cbc50243c7878e25ea203d4df0f125f9a1eec6d90dc226521e8c67504150f1e1e8807300e24fe41ab87db0e160efc1248041008a01d41e3837b06fe0e0417187df07b216b415b86170bd20f745178367229d0f764a6876500820114039807106ae01d43ef85ad229e1e642f8803f288e243493984b5094a0f5c34d92250efa275a1ebc9dd069227121e8c70b077e0924038806f00e601d4a6f89e7111d0f1e00c80170c2e05f21b3c9ed0692273a19ec9f114660cbc5084333942617fc50a431793a2271c2fa89c485ab0ffc8ce42ad85965d3a152c3af05ce0e145f2428f847e1bacafe4285888e52da12fc28d0585092e3888443058d0806a3e80f52c81076e03e8081295e048a097cc75161d016e0568aed025e2bdc2fe805b15e6076c100812f15ee01763bb805d0f8d080648f87f303c34e7c577405b80b6077e3438af080b7016ca2e8ae880b702b4576859100be2bbc02d939f03b71f8c57a405b825e2bdc3c080f515721d6448988c100b61e5a0e0c783159d060630c9542825f1f7402f40f98d1a2bba073c617265903761a49346815b1f9c02fcaef0d1a2bca02ec3b5159d016e1a48ace80b3003402c8d8f00b6366c06d83e31b25016e02d800d00b2363c02e80c700160fdc3a287510ea61cf402f96b7092257842f585ef0f8a342c056854880bf01646d1405b801a01646c7805d00160fdc36186b30ca2366c0678d532c96192424d405980b2016c3288059018e342c02f805b00160fdc3a8873d0a8656dc20c8e811cd635fc5d58cae80bf01640638d0b2bc2017402d84910bde1cf43a8805900160fdc272854880b7016402e80c700b603e406e80e700160fdc3a886c50ea61acc02f964b02164fdc1e483d304be046e1bb817e81f3002c1fb86c30d66126cb258e77019e35b206ec05b00b2031c00583f70ea21cf406e854902c20a1206ec05900ba031c361875101ba5294af085ef17b617b206ec0dd07c6016206ec05b00b2017401f80c70e8a1aec36187510ea6) (q (ReplayFast.packedGroup 6 0xcf63ad85150df60cf418b86df0eee13da28ac33d062e00d44ce87670dce1b7c01f804311f20b6495f89a104fe0b9c11987b2867b0ebc01a803f00860cf447c89a0867b0ecc41c89d2862f00d401f8043062e0cf43f08515134626f44c58855075a20fa42aca190db200d44d1803f00865b7c41fc8f913e520e601f804311f11f8619e8317143e27344cc86ed14d61b6441c8bcd0fc120e601a89b3076627aa3f0c767006a26cc37d96df09ee28241c082432bf90cf618b833d0f5b00d422d87e107020e643d683dd13024bb441bc23914911f8601f804311f61f844c3433d862e1f844f54317806a0c5c19e89b314d61d8c973845b14111dc61d68770867b00d422d833d086326b44d0899f0ec610c219ec03f008a333419e4819870e1dc219eca19103227ca18bc6e1061600d419e8783062e26cc4e683b30df61d9cc094317806a1d6c18b91a905ca0d241c48913121a216c8c6830924be07644d6433d861627ac18b91a9121a463401a8515149e268a18bc6e10f8200d4038806f00e601d44ce89bf137a1bec19e8317186a550219ec5df25bd0c2e49d896b006a1e0c3cd833d002a268401a876500e200fc021804500e623e44c0845b06ae26748d483890692244c18593f488b7010402180f5071a470219ec33d08b6497c48f87f326b600fc0228837199a26f241bc765171a1f8222dd25f0f06247c3f9935b124223043b2804506921e5c5d5845b12910cf601a803f00860cf441b88391352271492f8015123e27fc3f988f92352264a41cc783283631ca41bc33d0f061d9401a89b314aa27341d982e517c50cf63b287e10dc20cf43c18765006a20dc1c0838d13420eccbe3483781ea1e0c3b280350082010cbe891c105c626844ff83b317c51f8607a8041007e010c00a87ad2382262447d8a088f5b0e641c689888d3723a4342d22b243d148e1ff832c892f473c8c685fd19cd10c63c18bd8867b0ea41c38cf4865b46a4968919c851f01247004035867a00d4147875b092e10c419689d9002a27e49fc8685137d0cb6218828f065a148c4eb85150d231a344f5452397961a044ed945d13d10cb624b828f00e201bc0398075065a30d49fc833d0a3f00544a1432d867a1e6c14787770862195400a875b25ca244c28f832d11ee13f429193f91a3627f2291c28f0eb60cf43bb84310caa1e6c97289130a3e0cb447b84fd0d1a125c2918015003601cc4dd89cd1386092438083b905a20acca2e820a865b0d1c218828f067a4b9448988a90f361ddc24b86550a461d6c01f80450e6a0b8c196831f1822273466695271379147e218828f067a4b9448988c10f361ddc24b86550a461d6c34087972e3a147c47b82e30d220c7c4e5945d13851a46038807306ae148607a83d52fa1147e02080450a42147c7e883d51fb1148e8d4838906920b94bcf4431892e0cf4147875b0eee00d43cd8071008a01cc3488913118210c41ab8a2b13ca27241a483890f2e0c2e42d834905ca54ac18585231c4d10c601a93f9086228aa348c28f092e1b84a0e45e180e201bc03980751869125e24b869b1251125e24b898925b228242d6c68d1409125e19e8015130e4b6421ac9eb05d31a344f2428f8bc20ba421a8035051e26344c589950b5a125c4c145ad851e26342d6899309fe0cf44c387e506921a42174c2e90bc310d4510803f008a33342f045ad8dd200fc02284630bba128a174c43505d200d450c8a2b0b5a272419e807100de01cc03a89e508620d2412483b915f222f43f284ff0d2330c451445ada7f210c224bc68d092d0ba601a85ad05d21a3434884978fc64fe424b45ad806a25343d687e503b20bec01a807100e60d5c0388041008601d42d68bab1f7243cc18190ea8f5b0cf41c88943002a24ea348c7e3139910d64b9895f051e10d41ff80710082010c02280730d22261c197898927f20e441ab898306923f44873830722891a4649d8435065e1a449fc87e30d1a2822348c43507fe01c403983570d221f8c2ff4691808601141a481d921cd1a3e01f8043008a439c7768257224d10d601a8a2b05d31a343f18a2c854b0ffc0ec9100815b148c8bd4035886a00d434880ad0d1e03d4038806f00e601d4499833d0d220a9434780f505d21b8c3ac87ad121a473cbfc47ada3521eb41c389ba8d2309243478741006a0ee41bf91d30032005c0be468f806a19bc15684350d1e1f9c441468f867a30a451d868d0fce290a21ac035086a1f9c2f0466f80820114285859b0a9117fe4e4868d13991786537868d14fd0a9615287e700690ab602080450a1a17542a542a5886a00d42f082a523a6264a152c33d007e010c11f869b05960ab413f83990d6e1ddc00c801702f617fc5268a5714aa27fc4e2875d0de60a922ffc50d0baa17422f0c33d0bfe1a344ca869b055a178450245ff867a266434d82ad141217861c0854c886b1f9401a43338de627ba174c03505d2219450c42e9806a010401f804510aa1d7432a833d0eee0ba42c5859b066624343468a1f25b21f844c58a210dba4872199ca13067a1e6c8c688a323a62854199850325061f1c401833b13ad0ba602080450a8a17542f08a15144230a450988c30d02286a01ac837006a225419e89d7002a27cc9fc89bd086a288417283490eba2e7c4c592d905d110d601a8837112a1f8c174c68d143d00d621a80350cde) (ReplayFast.packedGroup 6 0xd246068340863f02548e642e98a2247b211dc4d1265e17cc93988d1124d0616165943d056204d690a903880eb005c3a792af24f501ce17283490a2901c6015818480df03d41c98322808b1bb412280af04fd010e00b87490eaa2fbcc188032808303d41798328807f092415940358796512200ecf41212a0a3484b401b802e01448f84019807a11dc21d9358802f005c00c82e30a420c7a00cc01d008a006403789f08033010409a8019070e006a00cc03f003224a200dc041003a04d4972890d239e01cc01a801b040e08ec2d6404186ce00d40228a1100e6006c103801d0d020ba201fc01d06ce011401f8a110d1a1f74504403f802e010c020832107320e0409a801d086200fc03980350036081c0228071136e1f744d997550d0e26c2038c01d25de0e94037c7dd0d2100fe39d835e803b0d9c5028017008a00d4038806f008200fc00d804300e601d41ee83d714e20e6400e820713ca0c8447d82bd074a0d1c53597550dea1dcc53343d792520f5c09a838707ba279411d92a712321ec21eec03513590f5e1ee813486cf116c00b43179e1e3ef41498fc6803b007400b430b9d4a063c7474135886a25ca00ec3992e9d006601f804307aa0f7c13d4017862e0d9c00e8455002e0af421a8035136a0afc185899a802f11542ff801d057a00d40388019002e0eec1859653130204d44d383892352244c42d85ff0ec200d4038803f00e60d5c4cf82e5069204b418482571d59005e1b38017006a01bc0628455003a0af415f83bb061617fc01a8071003601cc1038357130e0d241d883d6861700fc021830a8a3f1b4cbee4455886a25cc1b385ff003a00d4038806f00e601d41ab95a10da6147c1a48073006a006c103801700de031415e803f00860afc22a8989076209ec1e283d68a3f00d44cf97dd13a511561d296de86cf0d9c347843514fe00d44d9801d0bfe01c40378017003601cc062820713d60d5c17283490efa0f5c1dd8a09070a513439b886f10c2222a1ebcf67051a44321b3c68f006a26cc1d889ea803b17fc347803506ce00741d183d713660eec4f58a0917ee0e14a26829510de222c962812d0f0e0d241a143d786ce00742ff803500e201bc03980752b421b4c1d196df006a006c03983bb040e1a1c174d75515e1007600e87890d1e0f5c1748a6a87af1a3c28f401d8e12005c01a806f018a4f9c2f897cd2ca60d9c347801d14861a3451d401d80e2006409a8073006a006c10385ff0ece0f5c281801d0bfe1a3c01a89b313d60d243d6401d803a01d4369921f122a243446792730b6a11543528713099a59f426243d7806a26a41eb87ad13b91dc60ca81a71ff10d9e21a8367086a1a3c53f8435006a26d403880190ee2186452281350fae27b43d6c3b1025a406c1ef90288ee310d400b803500de03144da86f500e200643b883a3077627b40998a0d0ee629dc3c491b307963c7a3b9c78510c51dc621a94df0d0e29da2ffc5ff0d1f1f7418b45ad808a00d44db86812eaa26c214ac2390529147e17488908a2b1daca1a44358fb60c5a218c035047208dc4c04317808a25ea174c68d0d0229d2022c435008a1454218803500e201bc01f804300e60ba41ab85ad05c2147c1c8831714d626544e482bf0692448c86d825b1dc50c5e28a83170d1a01cc0388357007e010c4e6899903b20d2487182591da90c5e0378515006a01cc170807106ae1a344e6899906920c5a2d6c2e9002a0114375839d2bfa090c2d6868e85d30ba428a89ea8d1f14544b544358a2a116c28f84348cdf1bb424f45e181ea470228ac7e3008b01144b944f785ce526a18bc0430d1e199486d42ad870a1452022c0450eb60ab401a8317134221ac4cf43178cde011618b8771006a116c4948045133a0e2427b4045862e1dc422d8929008a0c5c3b8845b0bc224a2022c045055a1dcca31890d231a497c4dc884d13c91dce4df884d145513de022803509ee26944c689bf0ece1dca27bc2ad006a01c4037807300ea1d9434c890d231a13dcad08773855a1a64486918d122a212c92f8235057e26e498089e489ef00d427b89808ee300fc0218243071e541218bc317076e0ab43b8877313ae5eac9ad47738eb660441564771808a1d6c15686f326f6276218bc035062e0ab2337c045055a19bc4fc89d30eca2d8a337c3ad008a253415686f30eca4dec49d4515875a20da185c38f04f5011602282ad0e1e1ea49324045808200fc02285150a8a211418582ad0d1a286228ac30b0bbe2522185c30b27c10cf63ad921e86170c2c8e9886905590c2e185890d231a0ab401a925f062f1a344d6430b855a1bcc4f789db1186279434089e8855b0cf415689cd0ece0c5c991890d231a00d44d9925f13d50ab601a833d13661bec1858a2d062e03d428a866f055a290c4f78a548a2b0cf43ad8777006a26cc37d831714c24c8c486918d0f8629ac2fc888e867b0cf4218c03512590cf619e8431125113de92f8986886310c427b89c9235224348c6925f13c913de038806f00e601d461a82350df60c5c3cd807100de01cc03a92e50ee6245446e84f708ea467449944f7a5ca24348c6925f122a212c18b82350dbe09840ec89b888630cf401a845b09ee10c44c044f7867a0c5c22d86df0df613dc4ca8a05046a0e1c3b844f788b61eb43b192e712850cf612987ad007e010c19e838111f5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d417783952d39287637f857c943743bc8a183051fad23561d785fd02e2235250cc75b1559285617881ec9427144c4ac4a1184424b2a438c46d10e1283e3c593b2941b1d5c2a183f70015282e755818f1d291be637c97b894131d7c6154a058486470a500cb3d169e134458449ff86921df43cb49fda47e1bac12183912a7e5c8c1e691c693f713fc22c83ff19c254944fc88df0c3e227423c49f987fe4c9c67049f78fc62e6a4f9c68d169d27c63f187db0fd927b61e5832293d75ca449149e980fe4f02342c68528c120c6173883084632dd42a340578dee1bcca0f4007846208bc13d40058012001c002800300ae52a2133c0e904ce58e4b3a49e78eee17d43e149e586fa53c43a982f7139110461c2841093c303643cb877327491a8635286a12ead2036b2b84771019277e4ec85f52f7927762fa89d90f8e1f24465940e8497088c12549db82ba14f4b2c450988d246bc30996b70a1127662fa89252889275e77c825b21f9273eabc868e93831e748f9498f807600dc4e78ed7131e27ec1c189c088c311841fa49d5806e00f477687951df9274e1dc837e84271b5c10949d1811e05ea4e7c03700763b6c76f85571d5120f617b8992842700dc01d8b528033084c183883d1036006200bc017178921c600b8870939b005c5d149cb802e5c2a11ec0170479272600b93d8938f005c92349c5802e2f0a4e1c0172ded26fe00b9426937b005cbc049bb802e5d82215c017085526e600b924a936f005cb7e49b5802e5be227ac01709e926ce00b8a509363005cb5349ad802e5ad24d5c0172d59243e00b890e9353005ca8449a7802e4e624d2c017272d16fe00b85be9347005ca3949a1802e4c2a4cfc0172529267600b930e9337005c9844999802e479a4cbc0172571265600b91869327005c92d4991802e49224c6c0172489262e00b92609313005c8ab4987802e476a019c0170065020e00b808293071e9c3d2817e9303005c373950891e71bec479497b84b24ab24b9c25904aa3a4a4b5c25904aa3b724afc281048a090c0bd472b8ea21cac00549598f465d8a4a6c2b9297925263a887470e9a1cfcc0b4943802e11449544827874e209a49dc61d186124ce0708b5480af00e402b492d8ed22f4a26ac6d509a910d60b0843484bf033412f420182ba0802494c2ef18a5242e3aa8bce920731d461748f38f0223ca47ec5f5238923e63739226908b1bfc42248378d9220da2d6c09b0b5923de3d3928c91cf0e0c63748c38dc2359245fc153037d22f63af941491771da45c848b78db62da244ac60127b51cee1c1873a912317e49c74019827a006239bc1990e6d223e079960a80df0bbc03744d98c2a13621fec3bd07f904461de8110911703d49df488381ea4e9a191c0f506450ca607a8328864b03d4192486d85b20e3cb77486b8dca1c8214bc18b052d21a61d5944290cb03d4b814863ad6647e2430c76517c521363c0936e908b117cbc2483f8dca2f4241bc6b926ad1ece07a96fe8e771dacadf47238ece23f2219c03d08651a7e07a950e8c5717d49be4111847e2e1200cc0f10221003e23b96bd100e029c001800f003111561c48acc88231fcc8d182e72a0e1a7c1af440d802e5e849484025809e0154261840d0c3611a426286ff12de2574391897f081a015402784c30c3611a441a85f1004a01b422a9293123e1fcc90f862b093610444bb462b809e01544bf84c308aa17c494989250fea1eca22ac97f0e46103402a804f0986186c23484c50e0a2904a30891f0fe6115490f8a7888ab25fc02a804f0986103430d8469098a1c145209461124a1fd441a85f1004a01b43158a1d0936104622a876f08211c8e4bf840d00aa013c261861b08d2131438285f10eb21c8c39d8a5f11d224943fa883714f211543158a1c906f1d8c534473b8e5225fc2068055009e130c30d84692d861cec51c89ab12060edc49092c5285a278239dc72300aa013c26185f112fe23a449287f50e761ece4a5862b89a218aa39dc75908aa25dc3b1896288ab015402784c3081a186c234883509425edc1ce873a881b46bc4aa8025106e01b422a840d235e01a4033804f00a206fc97895d712961ecc979883f210611dc75e445592ba20dc4bf804f00aa20d422a88451196245c426885592ee4f844a5484592fe20dc4ae8455009e015441a84c30be2211491e85b908b2288c426c39123152116027806900ce01440b3883f037e4bca41fc04f00a2061c3d6c1891e5911560278055098617c422a8459107e1ddc3d6935f0f8e18ac91984d11416283a41fc17127f64a5a22ac9f702e25f049fd940b08a920de22f8055009e13143828c1b106e20e6343868d14d120de5a3868114d920d635886b709891fc61ff91768fc306540d390028c57013c02890531f0e063c31547b3809e01448648f81031e412a3d8c3af10691eb61da83af13a91dce0a6814b0f2d1cee033801f23c11cde02780510d2306540c88f2e8d1f138499884c32c0253422ffc7ab245651822d6c017049a5aaa2bdc1012a964d3a290c4bf09761b32193c0f5064d14562b693d688b7055409981370af653f222ac3af0e5a1cd4a2987c680c309640304435a4de16aa218c43b007a03640a587f8883700dc06487f087cf00dc3fe87f1100e21b4b3d841b08e20f9c20643dd8f4e0bbcab443d788a234021b3d2c50efa) (ReplayFast.packedGroup 6 0x52f423884b509623b4c2ac8ecc989310fc21c9138801f13342218c49051e3aac147800f2039327eb5980329867133406a8c32992719843ab4c8f86562f12646c7111f45101e8158fd3229a43a42038eee990b052c6424c898076199421f9594990b403c7db8edd21fe012407880d1087e0894264441b8836203ca504c838096011c78d4c81843e43b263ec1930322063c74c87d71d3931be0248c6e98ef31dc8058307204d16962d28303060a423a61ec4cd0196401c61e90ac98ef0c0c182900c98e7011c796447b8a0611ea40fc81f2c05314e629906f034e3faa629c1a10336406a610cc53184131be0238f1898d300e4aee44d789ae606a406c43b101904f60a38145027a3fea218c18f032a10c48144a0b94163b125f2cfcb227644a45f2901e98c73bec5f28eb094bf013c52f4c499f963a7c7e18c491f912f961128be498a7314c0c481871e0d314e7c8819b1e1531260a58225172130fe25c9364973f2e6c5cf819503223c5a5dbc3a7176d30f62218225051d309e61380d101b23b9a613cec501aa426a067cc271e7e032476240cb8196033c61e4c3198623d22067c0d5019e3a4261ececf01923d22065c0d101b2032c74d4c358c863082619d09b1ff2110c1474c318fc242ea617c18f03263d925f3c14b027e3e4a2acc5592c5129d63218a7497b72f9c5ed8f0698573cfc7fc81a92141309e06880cb1d2930867848f9d031e3e3a60acf9703223f7a608c0471e4d28ee12b8a3a981b03340698e90981310e41474bf7832e063c7cd4bef831e3ada5f3c18f032a3e52135c04d04d52f9621f828e97c73e3c0c58f9497b706447884003a582000c0524bd985160a447864bd1a9aa56342288548911315e409c481f87ca0ef43f446b58d6a207c6f485f70d6a207c6f485fd0f4a1e8c599481f8f4a1e8c3d0861d17b6051440f86210c462f4473a85e90bd6147429a84711cb6260c6e080f3299a399c44481931b3a15c458d85f5164d22262fc85f31665207e5ed87a50f4e1e8430e8e7d0c4a3a1c74585e90bd6147429a84711cc610ec4448e6f07d2100443d881f2c762f92444cbd917c500260a2963b19de206c004888908012f8e3d287a717c62f960bf8dc897c7061c6d44bdb8f4a1e8430e8bdb1cfa362c3128e870aa63a2a5edc7a50f421874310862317a239d42a98d8497b3112c2b88bd382ae16aa5e8c6231cf11ad630e87a30d7a1ad43d096910fd11b1e36386bd098d2f3e3d187a50c352f3635986c3093d2f1611182250432441a4a2c303060e4392218c0471d5e40fc8218087044a595c9608430925724ac4a2838712e915d62ba89489787347c57a4bc182ae27325ddc2252ee92ebe1148206974f164458548958b22225249dc4ff1275242e17b890a869b0edc5d34343869a0d0c0a18796907b0ee49c488f72a2e20f25d2c7e3174730545974b9f9fe241840c78f3697372e6c0d0818b033a3c625cdc4df0312061c79146438b66190c0c3818d1e5d16ce5cd86430b652e6e7988fe9035241a25c8c43b001d2e263f18b8511b600544f84b8595be2dd63468ada948f13fc2fa86a12f69236e17788db15ea291c3f18af2948f0bbc07c48db85de2dd45768acf148e2bdc3c1894703022e14486918d2462236c92b8af30be22bc44d884eb272218145744b8585de07825bcc40900652dd61778aef05de2b3c5238af71c625a7a523c2ef0fbe2bb456787dd15e61b4c3be875b243a244c459868715e251749b28ae9082e04b42fd8a4696d348ac5c64b63889a13e2493c4292d8506060c08927075e2d661d38ae2924f060449e8b5916c6249c1d387db15c12d8e1d385e496b30e9c3ef8ad8927b0eac1d38a9e924f06041d182fb0e921c2c3ec85f107460e9c49c893d2ca62b543bd85910eb6487c489891711821fd449387970c521a4c11284d70296587a0c0c3a305de1d543a48acf07620ed45508af70fbe4ecc3ee87db15da17c45798af50eb6594c57481810316487c48692730b6e185c57541818eb6487c48b86870fea2bc4314858b0b2206045744313862647da5aac98d246d16de28186010b6d01d63a98074903308dc40c431581ea0c525a9c0fb28e104560a080f106060452559c1c903d5150e3a087550a8529fe35e86c70989026e04a809b056d1ffe222814d0c421ffa53cd68f01f605648fe939b13a1190e0c4864294ef01f4c1a4a759e6a41740c78fea94e31e1c5714a6f8b1a51842fc955e94ab00a452a4a6d839e082a535cad116120ea45724a6982524bcc0c3818f1e75299e04084f894c701fc090823094c329842fa85f916f129865c485f317051dfe3c1877f0f0230ca52fc0e1010529765768171165129365178a4d19c6180467d4a599d463bc41828ee094af117c38284c494ab009c17c4a5391a218a2528d1a5140d293e071934f077205fa526c6032f7d291677a8825904a095412d8eea904b209477049d79fc6457c87e89d7148929261d98aa0948b0c1c5414a4387062b341d48ab694832a4c1c18ac4947f096c51dc665152528e603d808105c128de4b98f5104ae3a5a519cadf076a27c2517c5fd0bf617dc66d4a2d807a00ec01b8ed8874b28b463b8c3d074a2f9a516ca2d17760ecc6104a2d875a0ea45d74a2b87560edc6134a2997820ed45d24a23aa5e07cc16782b294433fdc0c78f3c943f0aac25586cc872b)) (q (ReplayFast.packedGroup 6 0x309c41d41138e1209e413981130bc6031c24380090c82165c38785370a7214b45e887a309323214132830b0e921f44194966704e10c2e38787d9079e0f2c40f806a84f309cc0638113090e02bc3208597057214d429685370f461f3c3e987570932090413c8163297616ac4e6806d131509e606382650fae09c600482699a6a0f92089c00904e6190429b852d018e1e8c08987452bc217ac30b830a8227031c1398641057202d4049852d0226174c4a64113818e09cc32082b9016a024c12287a30fa61b34375846a801309cc32082b90e1e14dc29c852d018e2f4429a851d04e209d413482791f6a0f6c1e283d5071e002404794a508e2121c2ec818302021a5409e84650d761d14af48c7b0fb2569408944658f4652d43e686cc801309cc320870f07aa0f141ed85350a6e031c13c826904e214e42968bd10a3a119423884870a761aec3a2800b2bd231ec34a87d9001a56942338145001210cc6de453b8f461c24366446584e619043de80c7057214b42f580b508de185c2e943ef8f461c240e5430babae17ac2e987c50d6e1b2c04989b92a2a02d403c8c2683974804ba0411380b256e400592850866119c4338e471bea38ac6cc83052c39031e13985370c821e8c38795c50cba1e2433783ef29be031ca5a83cd02261bb44af41138f1214ea063d5c507de537c33782730c824d9c2d581570276532c15c852d0a6e47ac3818c190f12197429a85390a3a094c3d1870f14c611c437693b3079a478c13d8465039619d4214803301de16cc3218a75186a031c089881b101202ac1854a638cde09ccae2864107de537c29687db0bd60f3469785d287df09ccae28a630c821e243ed87d707dd298e29a86ed187e127c2569364929b1f6c2f5466f84e61904ae287bd078a537c29a9365095a12e4337878907dd165e04094da88d7185c2f54467801636046bd814b08650c5635886c10d760c5413f43efaf9a17aa139c7df0e1209cc1f7846702ba31042d5844b17e62534261446787de09cc387846b0e721d1c3c485970462563491484672a6e253622f964a88d71c3c3d1870907de33b413993b329f611ac22f86ed17e61b342d5824100fa081cbaa95c488d70ae44a68b7101690fbe13987090f460fbc0ae82b9188216ac2258bf309861adc361846b1a5e0b2c8f1446b8e1209cc1f7815d0b562fcc36186b71882112c261936701020ae43d18399024200b410583fd23c50fbe13987090f4633b415c83ef08be1bb4a7c8bf309461b342d58409048a090403e806900665554baa922923c630721f7c2b904e61c3c4a683ef0a761ce43a387d10f12165c118922908ce54dc35b846b2e2e0312341cac316760e14576453b929a0ae438493e727660f3413d8d2f29462fcc28a84c7018a00acb3e43ef8e1e2534139853b0e721d1c3c48597046248a41f795368a7709cc1e293e68a2b1c24a41953684e71c24387851504e61cf435986c30016569439583f718821a0a139c7d71a6a1c243d194fb04e6117c37686cd04d209941f2816319de32f426242738572253405a846b2c72131413c8273285633ba28ac6170f9e1f5c69a87090f46145422f86ed1a46128c62084b50a7633b4b10925502fe137a28ac51502ba298a69ed007217e06748334a6399de34f228ac5150fae185c5318d351a7f34fc26f4a63a48205fc121944927160bdc3a087550b32298c2074d3f897a34f69b295c49a7734d426f4985ab4a261269ac64f08690ba604782e885071acc36282829a671acc36282809a630c940f74d2f8d6e4f7264dc6b12fdd2f9e3468687193504f65f3813c9a5314bc2524d27a9be1c2cbf24d238dda128268ec1c903e1346e4c984c49a0f437489183051f89321613b9678931700cc4c583f48b4b16947d08fa506023e9a264cd07190a3f6c18290f0828f051c2644d07990a0c0c1808fb69927324c653c2bf16e5324e3468ba08d331d9c34c4c85a1d23f4c183914698d300e401e80371d41309e0f794b1192530266138c0898c706440c78f7898230134608413d827a3e440a08fa4880f101c0c581872035101e83781911fd500161118711080e30546428c63060a095c002869318d12f16108820d1789323685390a3211a28fc7634c3d987a3eaa619cca71dc9309e06b8c269813309c06d80d31d9d0a3e619920d191a1c44767900301a61a4c14744d7a41a30cc60480d309ae3b3a682c62322e6064482d4d0186e61d5a5f2c7111735003e5f38be5001e08948954cfb8986112c2334ca9991632a45494cf5801609ec69e8e11147e37b2619d20d191a426c6198ec499df112c98b4c81844a3202676c73d0e55339e0c8818b1fe52e7e83f8187208d137e5cf84de8b331d042cc4cbd88a232f2672c16306ae020465e4cd1a0f6061c8214a39947229dc2d54b9b9736061c0c69054822f06ec41788172966334408b4c77a96631da641c0491905338e0cb8f1699b7073c01947e19e521f8482144678e12131c2618467085d336606c844325952e6e84281931fe5137e26f8b9b1e62069c7f44c8d991a3ea2668c303206a58ca664cfeb031a4092662c1870322064c8404cc1a06206347f64c7798ee045a5f3c14517cd302638890cd200630247d44cbdaca616aa653c7111df532860238559810e00dc3fe841b100e0afc05240c7818e035c06d80cd01a63a447658ea71d9e) (q (ReplayFast.packedGroup 6 0x261445246118c225d421ebc64b07ad0f9e06483e68c9b00b44de424b8bee193206dc0db049526ee07a89ba9737411c83f819f22e52dc67af8f1d033a3cd253aca75031a06646dc4a759caa062c6e44a69af1e40623b8d7c90ee23c740c88f3e86c30ebc1b04a55876e0ebc5144a518326065c7964a1f831a065c79d494d929a44da1b0ca5106c12536ba3909892832a1c00a8a8492731e0c55b49039206312a452c6c3114923b6647804090d33b242d091e89077186c234964e903f25e449c80151281205665d897e90234dccb6892092a25203e03c81ec8f5b45b438891368e57592c5e3962c8e07052c09f902e8b332e24192455984aa0964760453ba946083c17883228a5f08b40f9452d9fba3f541808fba8a2b10e42ac44d780aa58f42148cda89771bcc3bf84b991da1c4a232c6d10dae2a4a0f9c48703e5044e2328113031a064c7fa4465a0ce401c0cf90d8889f3ae4753819f1da510c6071934e87df17ac2f7836d8a1a174a18fca1f23c50c563699744822f0c5461540cf822e033a18acc2f2e5e4092063c0c720010b86441817e8547103468041cb8396341a14fc9ad06510a3e36086b104fe0c54b21423185ea00ca0e8d34f098907360e6820683970fbc7e183011f5d060e6818ca2822f035c60641158dda0a0206cc6b1198d030e2818868818312ec5d4400f88a213e2004c18314d21eb497940058e1e002438484650fbe0ae42cb8d35000a114427c85ab08be058c060932d001e05fc9ba92410776207ca6f83d906de53d4105831f2e320314265400f800a1c2406187d1001e12c404c400f81860ef41e680090fbe34d4060800508a216ac0b1800f02ae20ec2cb84870b66308478f8a750a760c0c64940c38e1e00243ef84651a6a030400284510b56058c00782b909f2055c034883b0b2e1c243ec83e50e921d1c170832502164b8c26f84b1053e0a8c06181d10931003e06087df000a11442d58163057220ec2cb87db0e1200241ec83c50fb21d24007828f07420c9c0f680290392349c062400f8fbe001422883c5001d030600287090f9e12b404cc6752b89003e2d581571a7500163ef800502ba2042002c7090e1e0014007809902fe490406083bb08be537ca8540998fbe165c15c87090afa11a49a784c117e64ecc1de878929ea47bc04c974881831f7c2cb82b90fb611940bf93750bd60eec67694df0a2a082c04cd21b04924ef2007c00908ca00144a68d350fbe165c15c87090f461c3c04c80d90182117c03584c1139a058c40f8115077a1f44062800f090e295208ac00529be571206cc50d1405030600484651a6a00144a6851d01824f5c06c4113a116061c82d40d9879a0f2c08940c18fbe1f6c23285eb001234d4002870f0132147438487d927ae1ce43a382310b5604ec0b180c11736331406c8d0519822f8c1128116818317ac0e540998fbe165c15c87db08ca1c241ea83d9078a537c3ec8cfb0e921d1c04c8a0307420c9c060845f098207b401894f481831c243ec87450e8e1ce4a6f85eb0a2a152c69392290d961302002c4651a6a1f7c2cb82b90a3a1f6c38480090f46185c3eb87cf16e258bcb46817f26ea4904002836d08e2117c0078741020e0bbc395817d03d6032c2628085089633bcb3e813b02c6081c14380c10a6a04545ed843118ee206c40487028183032c2278bdb18ee205440d880f10120302227cc3d18610db6978817f0572165c387846b19da0db40b183e505c21bbc41e436d8b2e0ae42d589cd089e16641bb9389106d001630b846516e205fc3ef82b900125a343e787a306da0014007c00f0a6e14b429a8bcd0ead003e6768d28800b002430b846516e24dd43ef859702fe0e340f582b92d1a34d41ec8c092c5e1f3c1ea813d06de0db43eb851d0fb61c243d1870f08d633b429786ef0d9a30fc25c84d7000a003a5cfc4bd054619f25b8cd3516e21f5c0ab8d3e96f32fd45cf4b718fbe20462d593672b8903060608703814e31f47464099a4f21c2414780c50fa200ac0148099040e2fccb3e84c08a2b1c243d18cfb23c6031435b802b17e653d428a428f8fb21d143d192792f8a1ae48f1411382260a3a08acc69019604f46378c8d24061c0c11288110ff2030440b8f0b1e86045478c4a63a00e069c7a6472ba8de12ecb1694b50d66002c39583f7093e11aa51cd0bb200606748314a15a132067482e494dac5a1c24263806b2545128622f86e90941219eb7a92409077192c620481f8776486c51c83e48e07480c6378ddb191919be1488f4c8b531acc361849a8a77190c8578fee89471acc36184a2890f121c1924499931a2de44c54487942a0c82235c5c10bd5119e4d6832488cb1f7c2d143ef9a0e0c1c18190da86170f143ec40098fbe002213cc15d295509ce0248c1084e30bc4193426980f601dc2d4421f807a00dc61941cba17e43640d59006830729a47fa411397ca031a004c0090b45031e6648193030e41c2020c2250446087c86d40098e1e09cc32085390a6e14b406382b90b2e002408994a50bb201043a98271006a05fa020c2730c820ae40638113294a176424386ed001214dc0e583cb00821f341f74041811e14e432087a3240232140c1804119c9072e38482730c820ae40638113294a176424386ed001214dc3d18499039609943e8826882271c3cae3811284e31d143a987a3064a) (ReplayFast.packedGroup 6 0x2654156861f0b7e148c936883b0fc613cc20a4523a7120ee416893f90e82562c1f244f382ce0bfc2698a9b164e11542c880f5192643549bb8259227a1c6c1428bdc89a7187c2f884f3076e340a20acb250b222c949338bff15c10ab62718039132a05dc3d282ad121e11a461542ad8072265425a867d095a13a42df85c90be2134c266817702f21f8c17f82ad0a4613cca8b8033082a0fd2279c6ff07462fb44da42ad96a22c5c2c983b7055a45ba269c4e300724f0c25a867d095a13b427486ff0be2133426984f30a4519f612483b92569148e5848b270b224c549f044f38e320bfc37d89950b9217c428681770f4a271436691b5068e13cc0e6854729a619f43ac877f0f86248448f88c10fe64c8ca0b8afa89a71f8c27684e90a1a26540bb8b51164a164415691b509e62b842a38bf501ea2b2a156c6ff0e3226d2123d2db2a3d056e16c88d080731f8c123883b0c3e00e4269899919660b442f887a518be314c39f82ad07ca116c5bc4039848e056c269861f0b921e94b7482d1050e1f8c01c87e3107632cc38082d10c3e17c462982ad1a060f94a61809b03025cd40bd8329005a07b2156c3a31282036e3708bbc807320ec659892b0c3e17c4ae48c2f0a460ab4a9c8593227a3f9401c814501b5134e12384d30fc620ec65983c11a0615d61d783b71541134e12382d90dfe5afa123c4e3048e11a4bbc85d1096a15d400442ad8eca0ab4269452398b62a2a224c52316310ab63bb85932a510a7e226844907e9091e0ad87a508d21bfc27694a5053e140415696f50b961c64615851b2d66091c01942ad8fc612d49338c530a562504b8f8c5b070e2b3c6338ae8853f13b4a5286ff08d2056c3d282ad053e5bd42e5871f0e3230ac3aa87470a362604b59847d06350a7e15684ed294a13a437f846902b61e94ba488fb053e5cd407d8ce70e3a5fda14fd7490e3230acb59847d053d23ee37382d912be23ecb5980fb03d2119c1aa9644855b0ab438c8ca2855b056c67d85f1099a1f8c6178cdb055a2df4a2c8cd3153d30be6178b5099f71b9c16c84ed294a257c01688fb03de001c1e091b4953b1b8454e48718646544c3aa88710ba1266637f84690dce2662515c3b114552df649287f5123e1fcca8091bf16f9336e65a84d322c9073611581cc82b71434680815b0dca46ec67d978922a620ec8f080790fc62744016810701f607b42a3832918a6336c02d4cfb89c6056a66dc4d318ef0e1c4a0415b82b6173232dc38707122ae20adcc770c3e172468087a50dfe056c168871b0cb5056e6808c7702b61bfc30f85f10a1a1f8c682883b19b6026c681817b01f6151c07a805b075e134a66dc6ff0f4a0e8c1e58cdb26ee151407a80fb09a62fb4bfb4cdbae921bfc2078cfb0102336c016810701f607b41938d069a0b1f8c629465bad661b3432d97f682b75d2437f861f0b9217c428687e30f4a07449bb854529ae03d407d815b2fee0f941d18d051076341e5f684d29a0b20ec2698c2f95ea2a646178aca83a3103c142807b03a131de38f85cd1a024f0c63b87011a09314e6298af49a0b1e942749749279203ec38c97f698ef143468280f526ee151c226811f0b921e9437f84ed18ee339a682c5c90f4a1bfc274974919ce47dc9e44ce787ca1c646158ce72d66196a15ac2b50781340e8b7916b0c4a42fa5f6c6cf177b1d6c8ca4bb197da2ec400a8bbc84cf1e942e5861f0d7e099ca624d0185b21b9c3d286ff0b9a5d24bfb80fb0a8a234467dd59d0e41339e37f886290631e7c4184ce58b1a4b5a671c0fb19b70a14b03817b2b3a025441a4cd1982212d48b54cb59756164465a4c5f88d217422d6cc5f2d5e10242d64cc9a2c2155c81d4cc7a2ca42cc310916690774594859862522c5187e30f883b0c42188c8be461fa1aa436430f90d089e74d049058883045633dc3c744ef89e613bc0414cc18c4a3c02120c241006520ee8bf862523011736286883b0b99099e1338d2e997b03ecbfb4cbb8f4a4a02651c7a508d25de437f85cb02125fda64fc1e70635324e7819705210d19be608866f217d323e5648a97169e30bc5794c8d9e9e069c8044c2b8e2a30aa644c6e724b9321600a832f199d31f6311917298f7002c64484331be90116022849898ef0d4c0414bf195e62fc456f4c6f815e1262629cd1f16a130fe59e8c3d95b200545764c35986a0a2c1488f32986b3cdc146906c97b32f647df828d1e2114ae58c852b15ed30be2fe83af185d30ce8ce928f061d30bea8d91a5288930ae38c86cc984306840d38ff480e34eec0388101193d3076228872096f32de469e4c11982206440c78f7c9823411c0ca8f2c981b41540c8916c97fb10fc005472387561c8a5fac7770ec25a7c1a4957097e71d843af8bfc90c30b944304be5809e01542614aa59f1a062484548d18dca5eca36ccc1f11a10ab655e8ae716222a9436c82ac8a472a6c5668b090a462d12478c029303d0aa622f82a911e11fde36987f694a35b84528905b031e3e325b8c61302fd28860d18f448c87314c5b845b38c8616cc510819319c52f8e98285e88a6b14d4bd14bdb88be54da53aca751bd236b40d28dd897a30404a384bc799ce33425d4cba9167a180c5944ba98bee17f45994b91a8ba57124dec0d517212616790973a8a774f3c29d464382ce190a284c5092355097e10a825e8c97)))) (q (q (ReplayFast.packedGroup 6 0x427a00cc0190a2a07748dc8099132a00e43d28057107608ac1ef83cb290a340c10e849303021ac435b8bf10ba21d1c151831a843b55ac139821d09a22dcc12a9102845720ec0ee89950f4a08ac07a84930b3221c435886b7171217443a39641053a01fc1f9829e845709cc3468a4115dd08763468b0083bb0774b274057a372015a0e6caf515960e0c54c410595e62d341c38a9680af11a42e785d113d212d402b409980321454553873f18bd015e0828008803302640bb81790a2a27c4133805700720f7c1e596892a2e47dcab5899100661464b7a92630be2006441d81cd0542096c1328b6d2b6a2a220e6c7a529f65c143748af909361b045af401982ee05e41e5951700665bd4b4491f70a32498c4c8956b07be29f44f884b3096a12b4916822b07ea0bfcbca8af9039a0edc00c40998a2a015c04c861f0796340c10e852b03630ed41d78ace8133099c28a805700721e9423480993056460c2e5873f0eaa1d1c3df86b103620c6c5f882a3853a571204cd71b099a29f425a809909262fc41ef83cb2afa06bc668877122ba2dcc12c8ec8813312d453e85c723ee498c1ef83cb099a12cc64784ad054655f43df873901310a8e115841d1822221a133c51500ae2a9c375873f0e820f7c1e58267006a17241518d0316f6155a151c0570a2a0f7c3758aa70e7e099c3a080350e7200e425984ad053f02645f841d186ae45ca0d7c93d0b59015e01c851500ae187c2e481af03a20f94b5d82a1053e27c40bc81772a2e00cc681861f05464cfc38687490c5a10545cf892685470d642d68d0285431ba4bc4429f8072145402b81af03a20f9415e8d030c3e20ec14f85f12e921b4415097b708260a8c5a28b1914021fc458442a38de65ffc4918a6b119e1542150c0f500b6290c4a0852a853f087430f42738d562bca0e8c61f079a07441dc821d10762fc4295894104e65edcb8283e684e703d402d868d1481074630f83cd290a0e8c2e385c90be20f044f8837303a20bfc37d87c9124222cc653845683a31e94a9f918b0ede498c9bb8a0d09a61ac4142878f269e074403b803123fa15a433c426587ce2a5a10ec5c72a7e462c3b7926319c64dda0d7c0570c3e172428a8039154e234c3a081af07ca512416585571a0506be1cf95c9154e1ce4375861f0be20f34a428b7b078227c490086f10e0a13cc49088b30c3e17c422b87112b8a58f419584c9170d015e0d7851507ca00e423484cd00ae5c6c13289f102f205dca8b968900665b3c28c96f5053e12d425694d907ea54fc37483eb107a29dc17f9425076e04f410e4265857a1334ba4886907d614bc1908c8f08ca14ac2fe86f313d65ffa02bc1af0a2a0f9415e803908d213343d28253154e1bac46982cb0e721cfc3a083eb206e172ca2485f1096612b436682630cea499c1198265027a09cc5f8852b00b612ec49e86d500ad06be01c84690a2a06bc15083b913e20e8c23484cd0546460c2e5873f0f7e1b3c2fe82ff0df61f244918921119e22cc28242a386e60ee44f883a308d213343d285f10b8e12cc4cf86cf0dd21edc15187750f8e248c49088cf11660fe4282c2ff0df6115c653871288af2b7c58a946516450fe64f4926326ee21a48fe8b630062203c19142a1954e1bac39f9201079a12cc13341af807211a428a88352e3611a4ba483c110d22fc42958941035e17f466385cb2b8a0f3441287470e0e0a720d7cbf12e9221a41e0971b24ce0e8c26685f1096a12cc25681af2b8a0a8433c43eba956572460589e8835f033c139828702ce2fc429584651282281c3798923124a571446787f5105219a4408867926e61c4cae492090e72088c51b881f120a1a4c346813d035e5edc53d8b111602141422b83f907d521a6a9f876f2b3a4dda41acaa70dd61cfc1e68267096632941e045ad95420edc2d6477f8f021c763c18ad48da32b7c57983a9169d19be1c38a8c8c5b33e456f421d99a208722d0cb5108aa2a6a2acd34f14a1155e02d83ab075e2ad2291c0e92949145601c87e889e71dfc3e14415857a187c2f88be709a21052269d18b0ede4ddc142883487cf52141f3825919823b421f3cf0304b20f9a12dc25b09a644f462244d392d618942ac43e7a27a427210ec2730b423ffc76490b9212242f48528f450aae08741f3405780ae32d420eccd12179015e2f880571246213c20e84bb0da248e45d88cd12d4202fc434441d968e2b7c642868118f1105623284ba84b71054774825b21bd105612c82551dbd0f460c881951e55006689990f9003209548ad422b845619bc3b84357a2de188485f42c5976e28a200cd045222e456c7f0801921f10ab60a090048457164c2c88bc880af015c3e441b193d209bc5338356835f263cb8f80cf045611140678273055a48340d781b1028629ec20d8ecc855b09cc0a68c811ec61ff4032885311020b0c20e82591dfd08ae31681b707a20ab4096818f1ec208ac4b98b5a855b40847598f2b055a096404382c487a32b7c3798713055a063c115897316ad0ab611182731d66413c28a8f2a84573d4c1808f6a807300e493684f3107e00e44ca82ad0c3e49b427986ff10761f8c20a85232a2e340c26982ff27120924168867d05661d241f284bd04560f42269c4d30b5b0ec4571452382ce0ee41e682ff09a632d454d8c9304b244fa279c03924da26543d285ad0072) (q (ReplayFast.packedGroup 6 0x22fe0bf8a5d1a41161607588bf095a342c2c24271a94609c4103495b979e256a4c7c2251892587a4c0c6c10d921ae465e425188fa09c4128497b8a72168a4b9c53f091217ba443c56d110d25ae0f7827a92b749fc30d4407880e28547fc4887983a2f4a240c48f0902221a254c4a918550ab63eb83e482cb1b94bc440998b3e0592030c09900c20ab48554951895a33da4a2c0fb13a123e637388f9047e606249ec5eb18de17a2495cb910009249e2f485eb1077333429f9742902320ec40849198eee500c3cb448d891a596a487c50b0ade4f942c041ff842a0a3412f81ff1086214a481d0fb226a095c77b483595261a045c54127906a142c09348fb8a16161241dc28b107523ce888912d051a3dc2447c8d10bd516b61e285ac910f1e9cbce48718e1e430c9568dd11b9e30aa2b1c6c30ac521a625385808e7f57248c9472b8a2e0bdc08544a5894a5c84395972c8adf1ce439f8582815b3f9c05691808acf15bc2b3443d8886111421f9174887710ec867843d218910ee220843b218d02660a68098860325147d983011f9d20ee1488f56904b57844124835aaf656042c141318b3649d2093c127024a51f4098482584861bac64d8d2f0d99207e2868546902344247ae44858a8e12142a4480f82b24cf23f8c1d90dba09823e5cc1f14a51efe2c889fe8f6f1d844ff47b18eee1d6c34d46bf8d7e31aa374c8752b511b56117801a85af0b5c58146d1840e19da35fc01518710e8613f83a08d6f1ddcbd6436785ca0d9a357d38b134e220a356c11d02151aae3b785db26ed13ce3a284f28d3f17c49964693a89227f49cd94b08d070574677462d872e51ea2e8c397154d173695389192a2117268a585c92091024e99694a5016a024c1b6441b808e106a2e4c3392235171e1488293221507de2ed81f68b5b0dfc1d045638f4a1adc35f84632e4908d682f819f1ff908ae11582352181155e14d906103563fa22a8c0871b2114be39e8751192a002a28ac00b07ee2f32282d0ad1f560c1484944f38e7a1d4c3a88a0c89a708bc0f544c98e3e2d8a25dcbc71471066e25d8f7d208e066c83f44bb98423cec0ce8f2c893755d44b2447f88fe10340ce8f2e892708fcac4444d844225ea0e3c1c7092642f21f8c44d07e1124e0e3906503423d2a241d0d7031645c223fc1a1081911d602480471e55105635b86bf0e4108ae11a822a881b3dfc840819b20910fce845905b033a2e6a1f5c4c12d9a130a1d9d1311eea0a3488a42a38546062c4a842a3a102065479e4235846a0a8a199c2d1206d0a8e6628ff703323fc214fc6b90d821c8214dc19f034a3ffa11ac18b030e41220e3c1c720fa06247bd41c78316065479c414397ee3c5200cc0190286293430d8e88828700643a9873d0ea21d2c3a28a0d081a240c00c87530e7a1d443a58745141a050c74040198032071c11a829f025e27c43f1953f05350a7e63a81f7161d0a6e58e8b3915fe0ccc59441c780320a8c14f82350032071c4ca927d167a2c744ad895715b22ca417f87810a061bec1d987cb1246248448f884f1166493484590d9230216d40a686ad025a062414b85630536035c10a8df2838f0a7c11a801902ce459c1f9841508ea0fac20a80fb02f25bd4996953100661a7cb9a905b038e4554890833915b111d614e95c904864cb4b758b53292910568b38fe708ea11fa1f9c415090611d21f5c3f304862d4c98e83ea890754c482d8b1d025a2b6223ac88b08ea2b6220ad167053a090c24191fd00ee529420a931d05fe2ce459d8b3d163a2bfc5618ad907661b543c094408907459c7f3847f95862b64181915508eb2c7453e956e853b0a7459d447384864c7222bced317de3a72224cf7f2092063c860441587720b2c9c483e5062209ea14fc235053e1054bbc8a4c882b08d48b38019053e08d4341908b02262974a98954d13720c9214fc17f053e1fa2151cb3d0c0a2c7214fc167046a006414f82a3082a312c63a8cc318ae28f45b74415989631d43028cac85471b9c651429fa78608d600c9521003208d414f82a306ae186c5768b1d167a2cec2e68b0f14622b62151c9950c3508d69338019053e105425e82a308922cec59e8b1d15b20a741da812d27f208d48234449963a33248b243f396762cf458e8b2915b20a749fc83f3155510766148b28882b499c00c829f05465c7c1f383b9046b186c2f88b3b167a2c7456c8a9115561e643f48781025a1b8411a86fb28a21bfc4db8da112464634b828aff0d5e3ad459a847508e61d8c23f42a382ce0a8a14fc61b00320a7c61f43f9859603121f9c3b311e50fae59d8b3d15b22ce459a876315590f9e6088a632f310e7e53b83e486af2cecb4d8a9086371c6c1f242a396762cf45488aed0f622cd2150c48b28190a7e1218cbb0fd10a7656183891521050e2c98ba68133050c04c4265844a531a12dc0e904ca53b20eec591151902660a78ffa80c3052c09f902c803300640ee809900c20f340e88a2f2116062c86c406183ba026400c825b2a9a28bca988cc70072422c86c8e8b1fce4554447881b101206240308f8d29f63c12139c1810649099e2248b5084cb4e54241425b81320774089422ba0d2067480441dda4ce077210ec4e909da482a0eec0190132293482d90d903ba06440e841dd8c3e293c52840998032186a02bc70f0fd100e68a0913f0c42) (ReplayFast.packedGroup 6 0x174c9e69307008e07b405983e10645011e1cc8d32808b01143ee95c6808b000c04695d514c61acc01186c5008a0a041f2920900261fa402c89270d8a1aec3618751008d0166001801314c61b143a9805906f9023601186c50d66011414080030026298c3a286bb0ea6050467a8a531452290c549813f0fb20eec1e5835706465604046413f80461b14359828119ea28a45218a930026294c0018a630d7619743f48721051220d4046c00b0c4232da022c0030026298c3a286bb0d661984059872105120f544e2808d063a049c0f8841917fa0112046c00314c61acc35d801301661c8414483d5078a008c00583f70d8a09fc65489270d861d442e98689011a065c0cc8d62811b38d43ca8e8480b326dc49340478ba61a2415a402394c6000caf78a6300061d4c39e875100261d14ac187c50aa6011c35d86b32ba21c843f487d907760f2c45f400380060f8caf080590d8a1acc0468281004633d45148a43027d051e1e78376811b000c0098a630e8a1aec35980470e4234943f4405987b6000e02c80030ea619740a38217064a02320a3c3df0005042e3a286bb01274ee43f4405987b2000e005803d0d8a1acc085809305022854011814119ea28a45218a93087e0d4402c86650e1e34e46ba82c9028a21440018cb0827f2a4c32e814681271d4c0858183064a04fc01195e10656004c53186bb0d66011c39087e907fa024a0c1c01314c61d1435d86b32bc2011c39087e907961f6209fc10b0d761b14359827d03fa57fa085c6bb14c6004c3de80b30d8a042c3ee83c51472089c1598cdd035e394c2fe95c082171ef435986bb14c6004c0598721008e1b143a9827f07aa0c9c1d085ad136e223a059c7450d760c2c3f4404781d2011a049d6031149011e0098a63092227ac04985ea8027004c1f180130216578405980470026298c00583f70cc204fc1048539030657dc136822d0a2a17bca44811f1336297c25e845283071b143a9837d0646571c16c8183050628dc5184183aaf6060a104c3df0025042e38f95c68167004c02380b307be085a059c7530cba0ca41ef808d9afa56f2023c3d9002757840098a63008e056498c8a6a80b3197454986810d1a2e4a023c01314c61aec359804712f657d42a98615183a1fa2023c0590026298c35d86b30cc209d415689c50e1e1c842568d97008e07f450a808d03e207b490482fb042246d43ee80b30412042c23542098d8a1d4c1be83c0816735cc005803d07ee0a1c16394131c1e33cc4c7408d801600f44dc896119ea293c51440478d661aec390870f001600f41fb86c30d8a19741298d3304fa579cac18491011a011c47c80b3053a373c6ab80cd10e102ce32e8211041202ca14ec00b007a32c46d981891ab909d602c80130d8a1acc32e95d504fa29ac0fe8cf51452290c54981478d022a5209fca632b0604fa0a0c6c50d6609f400583f7140104fe28a846a80b3004c53186bb0d66571c02c8c1d2be9016653180132b8e1aec3598721095a365c1ea83c5138a01140fe805913fe042e41d966480b3002c1fb86c50ea616b418e8ca91a42062c72687951c4501161e283d50d661aec390870f001600f41fb86c30d8a094c1cc957b11da0164adc8871255a384c0c88d9280275784297801314c61d1435d87510d66571c60e94cb0b0a1c82011c7530cc229dc0f840138a5e56945fe80130b16298c35d87530d6619840228325055a23b439088872b72008c0f881ef1a66165c24886130bd50116531852f002656945fe858b0d761acc0b188212b8e30744438cb92ba6008c50695c3045e0b6a011c0590d661aec39084cd0e1e17c4005803d0d8a1d4c194827d03fa28ec1418cf5027e28a4163829d19a6008a009c52f2b4a2ff4531800b007a19741ea804513fe5994b1b84710a3a01640a095b90216477cae993590866004c71581471b01042eadc814100b226e463d404594c614bc1ea87450d761d443a9874b0d661cf402295c70e42221c13a84b513390116531852f2b4a162c2f886bb0ea21b143a986b3064e16b413f95c70e42221c26689eb0922042c2f580450c2e28f466e404594c61aec36286b30cc209fc49e80450a110ab615687e88a5f57842978a630bde2344ae343a18d8a1d4c35983a094ef28341924a6b8d761accaff4a6780fe4b22531c7e72b8d294e721800b1a9e28fc6ff49438d8a1acc13f8c9d152514e629c815d0ea61984ac0832304da08b44a195e10a2a17ba527d2ad1487095412c8d38827f051409f8d7092c3002c1fb804d18ca25821d0c3270741290618e81f0947b28ec32e9293167e2cdc5908b490c4e1e043b193869477247c49287f30fea189cbd4427584ea07f251cc7450ea21d2c330873d190e309a51bd57b2c26061c6cd86251b3d28066e58c8b17f22a4a141c2831402002a518c00b07ee1b0c359849f15fe0d5c6554a298016350451d8df0942b00346e780d31a6d28363309492937326e464c821b1bdd27164e28d2b1bc5011e02680471acd281e7448e770c463792325d64b0c9528066e58dd5147e34da4ffc7bd08d5060eb16818293fb0f6c19249ebabc2311a4e2c14f029a374a4dccc991c1d26de36186610cbe05e44d5416998ea05a2091c02100d2048a4dac3cb07cd269e0bf9207241d266625a83e6910f1aec3598886828326646e981411b1d266609f814b1b29))) (q (ReplayFast.packedGroup 6 0x17b2156c2ad0efe013402283f70c620bfc5928b170b1e22f430290d7114e463445187c70322506217fc045009a0ab4318965b0bda1f9c14d81fd0b8a5074486918d0efe13043868a4b05fd0ab6022804d2cb617b41fb8b1916120ab459386072a8e1e343f38c4c855b1d7c5a897d711790a6e36986df160905ae00a8ad081970ea4524404d808a14c42ea8631009a032c3f38b4d2a865cc2065c7e7019605ac30182ac82d70a6c0b582ac85372c1450c8ad082d7012c0b540cb85361652026c315009a032c379911e809b0c5409287e700990c561368314809b1dfc1a1804d123e23a21a1cb2f169a30a4591431d8c062cb2026c7f327c20132156c2ad165d0c565938b5116124c8459942c983fa1714164402b805600c42368988858b28ac162430b9a12180467842db88d25d6a164d2c900ee0faa163c38d11150ad61da956c809b013457e429d8dc21b7c544422d8cb62a1c1c28a82808b1f9c02240238dce090c01141c3876a2eb20b7c6bf1a1101365848c2915f501160228b4d008a01342ea8b2f160a1f7c0b5cb4f0c0630a49d09233164613ec949860d2a862d1a022c04d0baa147411687df16622d4430197ff12461bcc18a8b0708b2247c92685b50e6227042dc85070e6a1c9c0b7816b02ce248446092c5119e226c9ae877712e225d430e8ae1076a0114318829d09aa061c0dd8345105a070c3f5422d8baa08b415687df16650ab63ad82a7955a2b5a116c7df0baa18c43ad921f121a46341168b090547180cbff422d8eb6487c486918d24e626bc147822d15c6180c025422d8a161d6c556822c853b10ec2da90d72196434c28388b9101a3eb476994132c9616ca14dd5430d0e2d2a147c26d2ffe2c9a093c7410e92049c97b42898c061fda141c0fb28dd09d600187a711064cf20a1c1432e7109b60928b270c022cca092c6030c0a2c6a065cb31160e27bc592404d8bda01340658b05024a1f7c5a74125962a2d343e0877726b624348c686091496049455893f917e1032e06587df24250846569801515cd032e02695eb0de617b431880cb0a261cfc2c187750f1a0814917891f0fe60cf4b9842058f8206c49fc81ae819717b4136833d019624340fe918d0362084209dc13b2e7a065c0c98f2a82774edc86b40cbabd610f407d94ab2b925cd403b813b05f652940fc8f1f01960894102879508e908163ad89d5155a587a0fcc09529ed01363ef804d03f2089c5f841f9809a1f7c0fc82270a5507e6026822703f101362f687df009a2d3c5828b4d0eb64c8c486918d17e22b7c1ac8a6528b101362f687df0c3a18c40268acd040a144c116d543189908165a8833d122623043cc8b1912f225f459386950ef613f42c7834f05fa39c466c8de0809b1f7c318804d03f32f0c0d881f8809b09d43bb804d0bda07f42e1817702f208145658ae106920b941da957f0d0e24841168b48840b0cf4486918d2afe06bc1028aad0d0e2b7213ac04d04da0cf4486918d25422ab456a426d962e2c946338ae0846b1f0452a42058f1a08142158a5a845b1e34a8e4227871a0bbc2f08325045e0f2c01a951703d9085e234977284231bcc91888930e39082611a818d03263fba092c1252b92146c50141fd938e0f144e540ed845603b42ab8cc51fe107e63ad97ab243d060e3f9833c82d306642ab416182c205a40d28199035a3cc20b4c161054641a40d08f4e82c305840b48a2120c105a60c681971e6d058615190c0829b2d6457b4141854e0f0209fc4e10949042e0b3847e81e3337c3d940ed831a0a6a059c0ed0991024e1758aae811b17ec9f14059871e11ca026c75b17e5012e91992fb11d1011e35e828e802f0bbc00b40458efa0d0a009c0132f6900f668e8a2280471e9c4f240138d461a82008c76913f5003e3a484d6801b1b8440c400b8ed227e2001c00b0006058453186bb0d660f8cae393190e41000e001800b07c23432005c0130046298c001800b07ee3794022851d19da003423885a909463104ac18dc5197e153c001800b002258a4735400d8006008c6f2804707ae01640018d4d008e002c011804519da10fc6f2800d14c600f43308e1d06a20134aea8e330296023403c8227001e3834387804b255a11341298a411c8102360018ced0d66198432f81ef03da047418e89a880b3000c291964b03f10136001800b07ee31b44a140478046011428e80031cee3794531800b2b82281cad28e6b008e11dc31a8d4c808f002c1f480031cee10fc006865d17ce100443f889f09b501160018de5001a008c531800b07ee168c55193e90a9e011404184510b52000c73b800b108211dc3258d4c808b002c001843f007a1974330813b02ba058c0ab8d891c66368c078822509ca0ce441140238006298c7408bab0016000c531865d0e9613cc0b495af1bca3a043108e89095a39ac1f4804d029a003421f803d2b2e1c7c70e822300ca220443d84050046153c340841e8047000c531865d0e9613cc0b48e810b2232ba001c003002719744b1868112cd000e01183e32bc2008c0098a630e8a1aec001871f0125000e02280030046004c53195d102161f7467583cd05a20b641ab83a51c6d01161ec8023abc2008a001c0030026298c3a2875112f657d4225960d0b11008e0018a63008a056498c8003008a008c0098a630d761b0c3a887530d66198428a87210bd6) (q (ReplayFast.packedGroup 6 0x19e3c7840480ab064c7a240538de612e2028c6d90c4d013e8e587c280971ddc68740258f024e8a010c6db0c65007e010896f003e1f8c4bb40218d1a258a00fc2190f0a25fc3cc896f0de6019c029805100da007c1d187c9123e1fcc010804b25e224fc012895d0f56253c1e5932d129613e4268865e8097013c02883cf0b65009600f8785004a24bc1dc8814804b008400f82190f0a014c0278051050e0f040128953025a3cbc80b83cf079a0a3408b40258f0a25fc3c180210f3225bc3798219003e0e8c3e48921118218d42c5859b0eb61edc3cb8123126e0d1c163402180421e144bf879912de086402a804f0c122554025894b09c2295c41c40218f0a1e649ce401f84321e144bf806900ce008400f804f00a200944a3817b075e137c696840c84331e144bf85f10c0617f4302895512ba254c31a8be50c7e46ba012c04f00a2009410c84490e6e323210cc04f00a20094085878512fe1e644b786f300d2019c0da81bf127e20ac4a9864f0c69009603480671a5a1e144bf879912de1bcc369806700aa014c00f804f00a2137c0b392f10b821ea44ae86b3004a1334259893f0c2611d415a83b512a647844919695025a233c0dc81b71e46404c8208eaf0e26086421c8ca08f53013c02884df0c124bc23ccc78512fe1f9c4ae87990f5201a40338021003e013c02881bf0bfa16cc0bd92f10cfa1ddc2bb83b728a2112448f83c507960dcc3f9893f1e3e21541a4932d126e048c192479980aa014c3cc8cf712cd1e662f8878512fe4a4c48f87f30f52306c42a47858f0a1f744b74785983220e237cc7850df108c6083823102f503a67a3819703263c9205bc0e9016d1d5e3bc875284a3222c12845cd88be17323a9c0f5135a0a3a2e6c6ed054d0d7e11b83870b9a0d7a3a5c75b243e2434939874b0ea31a1c590474bab522cbc3438b2c8e8b45cc890828b22811cfe914848917b519c62fb86708c6713fc22c936a861718cc185473d884e4f220a5d0cb1f06063c82640d78296035c5084727834a067c81947219862318c3f044c99026528204bc09709911c7606f95ec831342647af818920dd1b363f18bf08d8b40f40c390b48d870ed456c458f8b66504c2c746bfa93e160a326d3b528ea1e2c1d245738c9a15cc9eb46a98d5255ca35ec1530d77504c09982f306491ace033806d09f20092220c441029e1fea357cafd02e22b92351cac30bfa2b32249c27b1936124a135c22504d51a8608093b485c30b84983469d92822a6a141c5c105051a263c18d128cc312141ab465fa0aa454419c911c8cbb04b42b3447b8f0e11ea061c6010185196e2fb82eb047246dc39385f702e219c491a890d10e64874465869d252d19361d292228c971144a56463580a24bf2317ced31d7e062c77c4607874a04e21cac865072917b602286528bab17f41d78385092e1044486891f234d16de27f85f50f9516c600a8ab68b5b2b741978b128b53278c58a459591961fd445a95a90c52061c9414577aab22ad45508015153d153617885768a671d542998324848b2cbc5a7854d15e509063bf8a71164d08b61228240839b08b40e6458f8b1e3eb478581a31f39163e2c78f1503123e7a2c7c197031a3c222c2c079269d15f6bbb8af6861718bc02242db8dfe131a162c57d09861c14a7a4235a9ea0b6a115c30b0c06181466b4169846a0b12076c22b02d203b218ac6e70629070e1db81c28aef079c19145678efa30122b2c687184905ae0b58ae482ab05549648378808b1f9402244af95aa2c2c1978ae8808f011c64d402bae9200aa240c32f16c9098e2578262808b1914022400380061202254c0030951155e001895a8aa7000c4c045398006159a298c003101d14be00186ae8543000c150435d80060d72123c003048d148e0018c9e84b7000c12d4521800630aa28ac003197514260018c888a0f000cbfb4071800601c2154c00305510c7e001831e85c3000c17040c180060302279c00329fd1396001883c89af000c5aa44d58006284a22dc00308b513260018520897b000c47b44ad8006308a131c00304c5129600189588403000c10044a380062f721a5c0030695124600185b088ff000c4e4447580064952239c0031d05114e00196da889b000c326444b80065aca21dc0031cfd10ce00194f88857000cb74441f80065bca20cc0032d5d101600188828803000cb1c43fd800658aa1f5c00329690fa6001857687af000c62843a5800653f21d0c00329f50d5e00194ce86a3000c8f140ff800603fa1a7c003233d0d0e0018564862b000c90042ff8006218a153c0030d990a3e0018756808b01142eb828f16621f7c2eb85df161a1d943f38b2f054e2cca147c7df051d0b261088b18851f01142ef86310fce0a3c5a88b17169a13fc30197ff1242247c459924d26760b2459293d32e610b262c7884d21ad0a3e3f38631008a175c2ef82c9189e1d945a7921f122624344599273231a0a3c9e98c4c851f0a3c136858f283216dc0c390d685932c6458a8c2916164f4cac942ad953646a4566404d91fe2782022c7df008a01342f6965b055a14ac16486072a8e1dd45e182ff0fce2fc217fc33d121a46340d892308593011402685ed055a14acb2d86310fce2f0c14d941d121a46343bf846909821bc43868575245d0ab6022804d2cb617b415686070b0217b4303965b0592) (ReplayFast.packedGroup 6 0x13fc401802109fe1dac5b08b510f6a244c454978280432b34173876b0caa1e7427f880300222c2422c8663004223943358b4b14e251745934021959a004458492732e4e05d40b982e70ed619543ce84ff100608cc11c857714e2002c4be86eb24e65c9c27f84590cca2b340ea86630076074c129876b0f22008429284431156226ca2780a101aa09fcafc82cd100e2d3c43e87ef0cfe02e2008c01111b22c246708b1880232c2493997931631002e566876b0caa1e740e18b1909fe002c5138a2516d6315436e81d905ce0e0c11b806501464c0412e8261044601fc00880a7021e201c187873b1086217442c817311ba473c40186672a360fec3f781c5067e0a2c04440a387060b9c0ec84ff0ed62124423885b1062473c184951b066e30b203fc23707060b9c0ec86dd09fe1dac3fe880700fe0984424885b10621e4c18440898cda080a03fc011014d019627f8445087e1da2008c3830112117403f400b83862c6456680110c3a07c4032897d00150196111822511ce2bda005c2d511be22b43b580910db611641ff889d08f213fc0ec800b088a22dc051803700ca221434684dc83e3070c5b38481163100460088b8f03e209442d78b8314c23392128d45d172e19fc4fb40118db607640088c4a83e32ddc5ce892d171d070e2d7801304cd052630085bc81731084400409189fe0ffc45d81490a4901fe27f823705ce0d9443988cb0b75014622f84bc802702443468013162201443f28c7480a302444f883910c3a02e45d58051012227c4346807f17ea301a028c61d17561d7c3bb86f30f3613fc30189e7148e01442db868d1246248448f873305c61c44427924d05fa4e24a198297174102e69fc89f10122070c49087770171070e3bb9231112e070a05cc61d17561d7c45488c10d1a28243438347058e043429388eb09fe3354a2e8cfc812302443f28471002627c409787e3009b2c54597896d12d21ddc2c9875f0bea13fc02685b681231f9400987e313e202e43f183910026179c04896eb072a07c48de924108260a9205ccbe107462c5459789df160902461c896eb00261bac12187e50bce174451a87412e465e44b0b83cd00f22fa2009c091002602e43438b3e81731a34048c0130fc62d1c34087e31681004ea2e83910ede1f943ed801323161ac4048969d29e246f493e8749079e00642cb86d08123059c3ed87e5149a27c43bf83912a7e1f8ca908ba5012223a49a94091923e4934091401387225bac048840f0722024431a80132dd61eec3b787a104a20a3c1b882f70c65024600987bb07221dbc3d0924105a602441e6825106e60a3c1f582e912be02e2169d3890e0e112c00f409193e21dfc92081670fb61f9430d83912a7e0b4c04896eb03e229343dd876f0fc61e8419d83770e921d5400f844b0de21f0c48f924d05c2275c0e192b106990b8613a91f705c20e7a207c39106f20dec3a482f7049e1c14019433b87225bac16981f12a7e1f8c3f289f10fb6059c30d920701f6275c0e1834d14664ac48e497fe84a31d241c896eb0f7654fc1e683cb0172090c4c38a05081e0df205cc7db0fca186c52683912dd654fc3f181f1017229145c040138ede0e443d08251002614ca128c2ef0ede1f941c887db2d1217441e783cb00320c8c2cb96eb03d9004e3f29521072254fc3f189f1174a4fe417796eb0ad21dd42fa80130246059cb99941106fa0f2c360824f04a2047433c84290065004e2fa88c7119622cc49289d90f8623a437d8beb176a2f543ae85910a06004c19d92828a670bbc147852f079614ca207c37317d22d4c03c8d3085a71bac1c8953f0d2618b403c82d317d101fe3468c36805f54c49eb8139026e1514017807f081d013660f804d00a1197e0bc86d8815f02bc32f47058e0a1de23b4c769264a1492029c4cd0be2014a18fc0e3063d1906be08735075e501a2cdc3b51731060e3ef87e703062d3c0efc68728ba2d2a0c1c7e7030619048d741838ff61f943bb87f70ebe077c3d3859b0b162cbc0c18797068e1a1c596878d04020b1c56087b715ad060e5988b2f030624023fdc7e50ff62d34a2e97308ff7313c3fb45ad971a2a5a0efd45d0fce1fdc0ef89e315e5077e0ef859b0d0e16b23fbc59b17f64ffa3f5c6c10d72038c1a842a596822b2454b8b15054a2c12322c3b927f20b2c0c283a1092518c631886450c9219042f647e1939e04fa1abc4330aed08c621c8356803f007c1184757803e1d5a3a9c01f0ea50c2e00f830a8bdb007c2f6422d803e08b2015c01f0055011600f80448047007c01141fd803e07f23e5c01f1a3514be00f852e843b007c10e4019803e0062277c01f09dd01c600f807088cf007c23347c5803e262a24cc01f0931139600f84e489af007c26b4075803e01d200bc01f002d1ef600f89ca847b007c11e447f803e11fa3d9c01f138d1eae00f89c28f53007c4df4799803e26ea27ac01f09e91e1600f89b08e6f007c4d646d9803e26aa359c01f1251197e00f89a88c6b007c4d245bf803e16fa319c01f134516e600f89a089f3007c4cf44d5803e265a25cc01f132912ce00f899288eb007c4c84439803e2632202c01f131100ce00f80328107007c04140f781ee45c4312916c81ef188407b42b5a2d631f485f421981ea1e8c3c584d507ae17a2091d5a90b72116457d406d878a0c92034c1a71fed))))) (q (q (q (ReplayFast.packedGroup 6 0x8dc0278a9b08aa178c0b9891310b601ce5a2807315c50cee11b804f0116177c03283bb067646a41b6868d06ca594c58f436da352244c42d83890bca01cc6094365922e17cc3bd83518b22165219dc3bb0ece0d3490f89172ca62a340ee877b0bee165211bc5e3004a2d443ee85e31ca22d32045c5df00ca022c01d85f30a06178c19d8af5153208dc8db8ae08117178c19d808a869b1f7454b433b804a177c19d834d0eb62e3448a891311c222cc0128af700b6177c0328acf112a00ec30c850b118a5174248857715e2105c37c434d8bbe009419d8065046e0e1c2fb817123ba092c1b288cb0e52245c461433b80ca2a6c543875b150a11ec1d38a8d0cb60cea065c1710bee519c8ee8051921a49cc1254025804a0d342ef80650bb2014454280cb0aee2b5c2fa87b1159e1e9c124841915bd032e0328ad70df61d6c5b489e680a3177c03280250bb20d444a08a8f0bea1d6c3d88a970dca01440658a9d0d110d4601286e10bbe17641da87c117522ef2012c3510bc6176459885df00ca009459285e301172d0c340808a804b276445a87f50bea140c0128591109a18a21a8c5e3076a2b821a6c5e3069a0d44570436993ba247c8d189d9119619021a8c5e3069a0ea42ef80650bb22cc42fa92ab123e468c4ec88cb28110d361ac87c10bc60d3412e8b5c869b177c03285d911aa2b5a09fd29315b9013e027834d157204fc0098aca827f1d6c09f8ac9009e2b0419f8acd243e24348c683510c0623a21a8c33f12722b321a6c33f0b622b3219bc8d500c904fe09f82518fce019209fc04f15820cfc56685f5027e0cfc1b48acc827f0d3448f87f3273e2b12027c7a5066e094456486ff009e04fc48f87f327c22aec372974311a2100463f413f867e2b3409f8065009e46bc55f85f906d1013e19f8acd027e019419b804f157e17e449a89310eee09442c8875b270e189c314835106d3516455b43518eb624841b4891e809f094409f8065066e1d6c19f8acd0eee24c449a8e4b158e1bdc1a886a32526013c9c38921123e18a41b4c8c10fe64f844f043519c962b1c09f8065066e0cfc5668593157a176455d93e1121a46341a8425184a2392cac74251827e019419b875b067e2b343428abe827f04fc8e98abd066e0cfc56685d715764d6c486918d0fce2b24128957e827f04fc3f38ac8827f04fc19bcacb170e0cda09fc33f159a46bc55f92a1123e1fcc23487a523a6182455e935b1576138409f868f088e5a0c1d0849c86a31a8c949434d8fc62b2a19fc7dd17290cee4628576866f1f8c564430f8fbe0192186c6ff06a10c2688d9137051a3dfa180c51907e90a8622f82a0848f1c6c12342fd9306141a060c4bf0181005e1c9801685d311d432f42e18f46193216ac7a710490b4e1859664859b0c2c23542ad95f2004a152c6c90fd5008631f8020847b08b411e42978f3a291a060c0e10181010e2598042851f009c226427f959e2adc1c28ae084cf1a84133426b8e821552133c37905ee4ed2130c301143509766298c771965067612e903d20ee06748af425d8e4e41d40d58fee84a30ed455b4203826604dc28b8103094907c639b875307ae148c2dc41d7896e0c7a0eac7430e9a160a0e9c0df02b221dc090802705ee516c06241c581be07e20e1c04500c905d60b185aa801b2b745718a850dee00320b9c2ad16a104ae38789e8824714f4b72410f821e048c0c981971d5e0e84791412388920e8477c410fa1823ffc76481a907423d1207fd3cd24de054cb3893b481ab103405fc0bf0346067c79140bf9e6e06a47f840b98a161504a0980ff0d7d029e471857680cb0194c1440a38f1202461dd852e80cb60343618c7501462bb43e0809115860194a22925706d22ea2032c0650eb6248448f885b258a23043f991a9152221b456c81d305ca0d242b387b7061a04ac09696dc812304bc0518aed00ca4fe42bb8ad924be247c3f98d1107ba2c7420e812f00ca1d6c3e080910bb2325a051c3591879024656c878312ae30f43ad838d27f20f7425c857701962c740b386fb24be1814b4a812d124224940da88b3118220a400c87730366162c05f89190ac206ec1358832811751745a44065aa422cea005cb4500162cca01dc905164e00ec3ee8b22807700ec58e89050fbe2c9a01dc03b164a24145938ae900ca55641de875b0f46022c58d861729be1d42045c1710bee487c4869273239e048c12584330cdd019601d8b250eb62ba40328b1b0ce24882032c03b164a2ba428f8abf120a2c9c38482870eb61b4c3d1861708d20194590878929be0f341e28ad5095e246c286836d151a1d5c345808f04f500ee3ed803a811349c400b407f875e0032032c67f163d00ee4828b268043191c0224011881208b2005c52b0f4e27cc005801104861062008c9f113e61f9c4f9800b0b5e17a441f400b8042004462e800b0d1a1a046678ccb0dfa0c5443682d906565afc2538cf68043004457b8b0907fe116427f800b159a1dac12180211192231c46588dd1152245c6708529060e183c01d8b5080432c24010922480770e5c3758910804316bc136945d18b100465848021114e22640088665159a075c331803b05ce002c129876b08b22c6427f944f11760244292847901aa0c1c222897d0ff24b04afc80a501165b5a010cb19159a0d6417380110cca2c243b586550f3a) (ReplayFast.packedGroup 6 0x58c194822f046d0796228815d03ca08de276808283cb0bbc0ae80f50f4e0794365824f049a08dc325811d0a7a1f1211bc4510a7252e20f2c2ef06fa03ec3d38353064614840f2809d08ea05f2115c15d003105360d8814c843713fc2fa8c1f114e1d7c5d5832f12760a5c293822505ce0bb4a7741ff8a1612920fcd413278d07a648989212709079e45388a9231a244c9c240bf817e06ac0d681a51e2d078ea8b896a838b30d4837418598c243b4183914882bf3f347e0828d1e25051e20485df0a950396121818501c203941219649038a01f40f18c9101c2598404780e50486057c920801f028d057e2b1815f25d1071607080e5048659241e7939b29624ea20c2c3cf06f505ae82d9121067245520a1c07912d503f609d87951e3d038613d814301fa222c070824302d61d241bb837d193634bc0f380fb27f20614bf482d5079e07120c2c0950862061401992cd098107163f48631282629420c2c09508623dcc0194143848605ac3a4837727120df43a380e12fd20b54697827b02120f3c2e581432dd61e340f7926700f215620b9ca65045505ae64d827b028619dc19593f92945057e8c286d90b865bd20a1c2432fd2048a09ac34916e9048eae295b2821318c43f440fd848609ec18883cb06ed038664d83bb01c103deb9c8bf71e0e064c0a140e1af864ea2066d1f7268202c607e837881530dec43b8ab28137545c478406f8b3e167426a4063839211f4019846701f621da024c0f7217a2efc860403782d62c2200bd3f10715000625c8001002e102c0c240178972000400b90370596038200bd517208e369400083a11d6a12e481d9023026a096400b8f99013600dc0c0804f09a60c1c8084037a67e15dc95983b71535005e25c817902ee545c01996f5208e00dc1f283132e6a47dc99f852f0f9e06ba000c001009200041f183e680030f34000902302e60422000c0170002408c7cc84b906e63cb481d804f060e057c808401780023cb425c83cf23fa01dc1dc806f01525292000c00120463cb42f083b90245000625c817902ee005c3a38f2d077201bc00086ed0162157c11e88af03d240bc3ca905700c605744e68460800312e4a5280012d8101be81d90231d6a09ec2a894a3202900061e7900700020f2c38140019e5a408c1dd83cb097205e40bb801701ea03341ba83730f3201bc13b8001265506168118da507423ad425c83b907762a049a78431200e01dc82991af079640bc381809b044252ac28e91d3137a00644ed904a826b4e6ca8b84930b0a25aa024d03b204612e40bc83591e5a0f9c02481730269038625c817720760f8c80383cd208e0f9ca8b819901c24d3c82d81f9059e4acc3098609009e07ac00c901121ee0c1c7cc409ba05e026c81d4173897240ec12a825920223ad4b47962d07ce3cb41b9815fa712048e2bb94a30245042681d8f2d20460d6425c8179026a26d40844135819a00dcb2e8f991d6a021c2a880a5202a202c43c838b05f60c1ca979010821312e481d902f021200dc04dcf991116026a084c4b920463cb480383e7032e06541dc83bb06e62a142bb8a9b28b20a343c18921202a4b14a51834506460b94027400184a603ec6d2972305fe22bc8179215202a097c42980011b4a1e3c1a1879520ad0006334867303fe4144000826481531bb409a824305025bb400490071e5a408c608810901523e62084cb530212107a09ad00714a23044004817f026a408c7968da5202a0a341ab4135826a10ec3eb83c082470a3480a41098dda485480a828d09ca15da054c6ed207602a41e5902e815304341a38303009e222c192817f2e921d54179823c809340ec01b8f9900920f84817809b8606013a024c03701363cb4811904705224e6cba48049004e0424233815f273605fcb308c910c1606140b4409b9e5a408c8238291193650f42bb404993a205ec64d809b0aed00de98380fb038a0f6c81d83e320463cb401b8173205d00de1e790471e5a0a4453c8eb507b640ec12c80d304420b0c01b90530c7606b482d403790a24b0442b80371e5a012405484412096048c82b417387c6408c06688af079240448238a79043609541488eb509920b0a024c04918e5059681f8f77031e42da051c0a315362dcc1a640a39702250401297430f4e091c468408b8116474c0518b81014605943ee8a9a82cb022c3729189265a00943e084e32e8646bc0b940a3811605940514173ad760a7c2ab4165a312009427181652d761e9414f84188147022c8e9808b01ce05cc0514219879e545a0b9c08b265a184c0458173004a039c11b8219078a302c1ed876f23124cb4150881f2c5e0ae4b46899909410a868c4932d0f4a43dc2a989450d560a84250421981ce086211bc3910433484c37983810dae4cb42f8868d2a822d0a0b9c08b01ce4cb40128b4f235e2c8c3c0817307020864579839116822d343708b4f0be21d8cb718ade84332d3c8c48167265a17c41b141738116039c051d53f0fd1022e5d187dd166600945958845011610b43408b2c81171f9c3e080250c365c1a012c5d9004a022c59987dd0bb22e8c045c0a3004a022c0b982371536177c032875b171a244c4598ae3112a2c9c1ee8c588147022c1ac817311b608dc2ef80650bb2178c3ee821901460eec43b81670676232c48b875b0e9616b219dd5a90e962c8a0b9c0250676)) (q (ReplayFast.packedGroup 6 0x1e2c59087dd06710cee88c876d22350ce63c5868716450cd62fa869a86571d6c3c1859a83530bcc356405583520152104c17f134e03ec1634009a82600220a5c22b2ac60562074c0e90295022617780888213082436290768027004c084432980262f8a12ec01304b909fe009827e863f004c1f743198026314a0e6c01303990c5600985a08627004c60b431180262f0a082c01302090b4e00982d2859b004c166430980262d82183c0132e990c160098b3085ff004c54c42ed80262b82172c01316490b560098af4859f004c58b42c380262d22148c013160d0a0e0098b4c8457004c2f441bb80262d420c6c0130bdd061e00986ee82cb004c5a14159802617aa077c44f01de06340b240ef9d6e061c75f40d381a64b3a071c2f700650346858862522b100e60ac80ed01de00e4b2980f08073004c53a81610742038c317815901de504407a82fb01da504c0a690c121023f8c0688d17028a206c40b8809105e57ec12980f1037615cc8d5861d00720742071c15901de03d453a816101da504c11580f10ae646ac5d485ed01c612c4273856b06521b54192415982b20a0c0cc81a520bd0a0e858818d20e908ae076822b2ca64fba115d6530fbe00ec2fd806481df004c53a8161074203b4141822b1266259407781cc845729d40b083a104560a0e009927d039a0b2c249422b82c203b409480130aee06bc027893312ca305c13f8567258e1ada0acd15f20ee062c85a40efaca603c409c954d05ae009c1fc83e48193004c98882cd05a60094121830b1306117c14885090fd102ae03280c9002606440cc81b9036a260c3908c0d07423ac48298283059a0b4c2e08c1508e21474012946f04a603bc055945f2dcd032600981910332189482c83d120ae4c4416682d30b820094a378107289102960ac822a810f021c06488050149015e009805685734164156d2671292280a0c2c1850a590a8638b871b089503f62fd875b0ef6164407e921e852f023c1b580e0852707dc54442918e1217320f8c031005207c20e2c06509be170402441518aba05441bf416382c60712007c00f0ce907660ec888d10b630ca145c02d004e0fac202428191c621d4ab9427787c60392132c2e50ec21e743be812d0a06159c42f924d0d5223d212fc6310f5509563d983c30f79093631891ae80a7014c31286231f1508f607a969682930bac1d38148846f104442f85668293140c8ea81490a0623320f2c1711619042e40888f281ab07941844069821603540348f3c844f1c2c9164223854a1c24be2421d832a062c79a421b929a086c0d681991e7d086e7b281952141084620f937509ad019e00987e880a73e243108f84809b004c01cc5eb004a17a2009c9f100ce088c3f18039009e0e6c60787e52a7e004c032804d0d1a01943bb8aef1656086c58840398fc6088c4f8821d0aee1bec3bb80390722004c3f2953f305617c43e189211182014c1a48b8480a71ddc5048c02807300e411189f1043a15dc3bb87e500a613dc1c0953f13e21ddc0328211043658fa029c7e300bd00e63f18223043a15dc4f887770b5e17743f28065044e016c57997b7073a0f6c1ec8a8701160afc36b8237290a014c01c42379722168a113c9f10df61ddc1d6823909ee48bc1c0891f2372468c0b39328843b0874111c06716021f8c3468b04843b087412483b9055907de0518a8a80cf27c43e082230fca089c1cd821d00260bbc2ed850d11a607dca9d91af2d12019c35883cb079e1664191801924121a0c33c421d93e208dc346821c844f1f940328223009e089c11e89f107221f8c00981f70c262c8c2c88bf515bd08f6113823793e21f0436642278d1a27c43f280650446087402789f10722004c0fb8613080616445fa8ada844727c43f187e5025e088c3bb8b41162a1a045a3945d164617e499a88a7115a4634451890715be5114a0c83351411088e5fd86f30eee29bc921868d0d0e2c7c5958e4b167d084610889f0843b2bbc0edc01515b505960c98ea482c730d483582931e6904ee7b78f15060a3d5208cc3032af63f8a07ec595122d02de371919081071e9c25580e308e60c32031c7dd01060bbc9fc8715016e0f3c1f0939b241e50444458323049e5b94031852f29461e3c2148678816f1c6438a87dd0106058c3d38119111646d418f9531027602dc07e413b823246d43ee81630fce020c00c87190e2a04ec0fe85c509f104ee9fc82ef02320c8ca5187dd010616fc4a8806682330bbc01a83cb06a6545c0f6821d065102de275861a81071f74177808306fa04640b187a7259208f2041c71f016e0f3c3f3824305de046412680b70276076c03c808302c9076e12182ef049a08dc09dc08103da27b2041c6c10f4e090c12d82490fc60dd415286cb0232020c1a9888b282604740ed91ab0bd2586409d416584920a9405b87e306ea046409991ab09c604ee2f58008816f046412a84f509de50449648249054a0bbc12685690486093c2a781630f4e4c6412f87e3044e02dcb9a83190a3a033c641877104460f9c4b982cd145a261409d81af02ca11240878a3f0ffe424212fd3192369095608c80791b1a530a0f2c5c71eb20a2c7b2411986aa04620e4c7a708fe054612780328233058c17787a711160c8c0a8811903ca072411ec521095221a20f2c71500fa12cc18a81ec82c7114417781e5064a) (q (ReplayFast.packedGroup 6 0x4d8c01280bb006e05a412e8ef284a30b1c1e0418f9ed240ac0c790a8847f261407bcf1f060603da11dc4b906161eca116c05b0626005413f422985de0c8a0e7c2610642013a0dfc22902021d240e78baf14da22249b940fd8476054c0df80df079e08b407e91731f1a0684845423b879e08b411d812f25360fcc2fb96530bf62c6a11dc22d04760fcc9088ba8847700ec03287bd145e0fca116c3290456095401d4115845a045211cc40b01c105d60ac817502fd088e00193e683cf037c9da81e1804e03120edd21911dd057e29a83008277310c0af83031eda443c146912a810f04ec0438a58819f302425a80ce839b222c1e4941083831b2c63841918eee1e6c27e94192e3a0cc447a417586ea10620b6c27b193654620adc09524d1024e0498a8c82932a3c6148a8c823b319c542411189d24ff202fc77319b100ee02f803a81fb03f479d81a51ef903f60d681a320fd01fe03f90671e9a068c86c407f943e2a9202fc11d0fce019407e805f0b2201fc16c86e703761d6c2a7824100b61e7c571852b029a04b40a482371666013c3d283992726056c1e583c1085611bc236811082b703c482284350dfe0f9460e8174823b03f402f87ec815f1bb49c980af00650446019811d08cd03f602d80fd0aee0eb43c086fb245e247c02f83190fe64e7c0ed40fd80be0c640d8807f0f02017c02d811100ca17e43e3831f1242247c02792c50fe60e6446a806700ca01fc11f82cb00be153c02d86e70e025fa42ab815b28ae07d450b8ad727c203f20add64b0742138c35a41118fce016c02f8bf1002a2dd207ec35d006d024e28e8a9705261bcc4f791d3151d01fe07e809300be016c5f8869d06321bcc03f40fd8fce03f2049c05b00be2a6c0dd875b012503f6032805f00b60c6434e825d0eb64ce4486849701271964571408b8e4a4fca02fc05f16ea016c02f82eb074e04b404580930aee03f4369875b046e2dfc02783810fbe073403240fd8da6153c00287df00ca1d6c2c88b7f01fa4112049c08b025a1e1c02d83a70a9e017c002879f077a1f7c03280930eb608dc2c881490cb2013c8228a8f073203c2049c3bd0fbe01942fd812d00b60e9c2a7861714e6088a045c12d00b60e9c2a7805f000a022c1de87df00ca17ec2c8904522e2499c83e8617060d022e096805b0a9e017c002857701161f7c03285fb0c2e164415c408b84720e9c175808a80bf017c3ee828281170c1418386010502242441384590dd202f4148861100c9017e02d879f00be17943c387dd165e1d6c0a4405f8fba2b7c02f8577077a1f7c03285fb0a9e016c1d3812d0fba1d6c11b8659009e2a5c1cc80f10c2e412202fc30f00b608e430e87dd0116185c234805f056e2c1456f816727c24a74049408b8fba022c02d40fd87020e14078804e81170eac597865b15bd017e99685a880b7017c128808b00ba2bdc3d1805b022203f4575861702b600ec3c591ab06960a2c47888db05f1056e02e8af701fa2bac30b87a300b6153c2c885fb000a2b3c170812d0c0e416207ec2d50aca03f401d411188d2117c5758ae50476159401d408b95e601743ee8af680bb0b540458ae527c224348c685fd00b9022e0ad811102da16bc045416d85aa2bac2fa816d0f622bca0b6caeb0bea0b5430e8aef0ec64e7c674890d007646349498af1085a0444026884482b70b5457387650382506c575815b007617e434284fd0b1a4e1c0f391bf03d22bcc29284cd11660fdc8e8841703222b9437284630222127cb16816c83232b9c0ad803b0bf2070416a876503d222cc92988910dbe0644a00415b82b62b9c16a81c128362bac3d287650c3a1f047258613235e2bc40c686e50222138c54386e111a24964154816882b7070457382d50eca2bcc2fe869a82230b540f08ae702b6044457941e18566247c3f981e105a90ace3bb82d50eb60acc57983352ffe1a7c57542b38f820acc575814d13b90ace229932d0be215d4a2241cd8a9e04b42c885fb000a03c432b40f98d1a0592061c0c3070a03e2088c5ff0aca2412061c68705860b5406183a306220c241de82ed0aee0cbc1b38239059e21bc049816705660c1a061c2d505ce1a1c16182fb039a1d841c083190f46030c165849307420442061c2d530720c142bb965305ca1dec06143398d0e0b0a18fc411123e0e14397929d234d0bc630b820c856f0c7c2e742b38a1a1a5a009c70f002508d607a85728447185c5d98696843b18c4bb2420d8006161a0c4c0032861020617982f10e6e0fb424c406ba6964bfc9a440318312087482e8189043a068479f40038fbe0194001878915ba1a1c2f2400386721e2c00187cf0062499c2fd956e80630eec3e780030e920ce43c4972b06f2157410783d90aee17ec3a240038f9e1d241dd835300065cac3de83db02b200c4111816080631d241bf972b00d61b2c35c87890f16580c39f849e80070d4c1dd87dd0e920d0c19c87890f161e8c1b783db07aa020438583d9056e0acc001820d0b2e082c01882351bf10836933834480070dbc001818707f902063c5926707760ce43c487cd010217ec1a685c881030834107808100f200c40148df9018a10bc2e284ca86a70eec3a483390f164e249f785fb025a41241a6c3b10aed0d1602480ab078d0b863c587390bf604b482c87d105c2499c241908886870eeca2443398f12) (ReplayFast.packedGroup 6 0x51bc8ec8097057606fc1f3400383121f7c9fc870b0776007c1ec83db12560f541c78065012e00fc027952f000612d401b804d02b651bc68180ab01f6141201bc6170311000e00183bb2f9a0eec1c787df07b601345bc89f5006d00c617a80e2800b00141ec82870776545c5d797550245001600f8031014e0f6c1f083bb000a0afc3ef80030f4e4f34106809110ee0de40548741150a14c41d881ce81230eec1ed951707c2024416381eb009e061416980250599029e1ed83bb0fbe0d0c8e380e505ee1f4c1089661279a02ca018c3bb00064f9c00f800500620afc3ef87a7014e0f9422d874102a9029e0018381071e0e3403282ff009e1a6405397cd151d029e1b28619151900c6018800327ce137c06483e68063007c00282bf0fbe000c9f384b50062471c25d806509a20a4c28e861704562de2018c0030f4e185c30c946f020e0fac1a1875900ca2a3c54682ff06ca487a002c7df003e00c410687d7014e1dc420386170c3251bc002810706860332053c7d70fbe0a1c1ed83e1014e037c4b240a7a79a0a1ca8b82070c86042c06080a70122222c0274091a60e0244b7240a785f60c0c98380a68183449480c81a71eb500c614380cb00620eec060821a80631f5c0658287018200c4b299266819b019400197cd009a12d4a4240cb87b60eec13340c1aca602ee09b813900ee0782007c749001d02a68e380a8816f0e3407040b3a736078a058c3af06d1029e5ec831680a71e9c029405583560152044c393011102962878146813314440d44097877e089a031c38d00c501be22c86fb0f92247c92685b50e621cb405b40478eaa011a015c1270a85007e0158b4f012e01bc141946707761f7c00f965300ca0d94591409780de007c2d78283048a1f7c579808d81960192037c0970fbe025c3d18283011a0e1400f817106b20e042d7806f162a019419f817f007604143c583d715be07c40c082f30cb615dc38583bd0462056483f408d811a025c579806f162a0e041dd95170f46007c1418091067e0e2454b805328f62b7c2bb8167076202641328b4728ba2c8a04ccadf076219a40fd820f0675025e0158b4e811b00ac5dc8b4e80572b7c00f86030506516448f87f3273e2d0200fc02b003e00ea015cb2f011a0d64532802b05061d6c56f87b9169d02361788b2e80570a0c14d802b00ce02340738b2e8123000c048402b8056025c3ef816e812f0a0c0158359003e2b7c3ef8d0902e6516448f8d1919fd00ae8e9808c803f2cbc56f801f049a019a00fd1af049a1854046932d0f164ecc23491ab0e12007c26c92c90af627a4263401faa92023412691ab02ce1c24234828300ca1854015875b0f164ecc3d2858b0a6e07fc145801f05fa025436784c7243a13344868917239e1fd431380a714c9023658a806f80de187403389e315e62b7c141806f0c3a2eac28e83bb2ca6168c111876d22de17c417883b1011a2f5466b93f901ba3002046c28300de18745d5851d0776594c2d182230eda45bc1d885f105e2023409688b120ae4cdc01b8bde80df01bc5eb8b4f18ce2b7a037c06f164501c62eb87e080df31d41268b2f17ae01bc3018b4e80df13fc14193a1169d014e1c78644806f337c933972a80370b9409682ec801b1f9c38f800d025e0b441e683e30036014c3ee803680a70b64029804d0f4a003403795eb003604bc1ec82d10aee0b6416e83cd07c606342e086e50182071c3ee83df00e202a4059407180b628ac12e80d080df003416c82d105be0f341f18053019201340c684df0f4a1b9404b80c480a7006c006812f05a20f341f18d030fba06ba00dc00d05a20f341f185a3003615b4309822b07ce40dc5bc401b879a003409783d905b20b4416e82df07c600e435a8279206e0a8404d83df090e013cb67823f030a04040ab8bc1009a0634019843902bd00361ec83df00360f3400687dd00de0b6416883e3236a1f9c03281af1a0646ac026401b801a0ccc37f82dd05be0f341f1801b00a61354038842707be0c6c04c80fb05fa026c0e4407187c60f3416f82dd05a200340378333003623ec3a4807106ee1c7c41b4071801a01bc1f183cd05be0b74199801b16e21602029c00d00de0f8c1e682df05ba0b44199801b09d2108c088883711f6184c3a4811a8037299c08086ff00e2006c3098579236a0c6c3e58a7f00a501c637f8101003646d418d84c7143a1b1c2598053aa2e01c2006c00d07c600ec3ee80a50162033405d80530fce0062029c2d9079a545cb67804f05a20b7c1f181c3059a25941ef871f039e16940ca8052819b0b6405896bb004a5d0a058c0a500760b641e68379017649d401280b0817700ec1e680a5001a0b64a8b96cf0fba0b4416e9667016706bc0e740b1879a00ec1bc837b05b21ae405282d107c649d41358045009a0a1405984a2814b00ec1e680a501f602c2052c3cd001a00ec06687e700ca0b44abd83e3063646d43ee87a705b204840ae80a5009a009405d81fd018206bc0e240bb859a00de0d78048801b0b6416e83cd07be003401d951705de07b4191400d801a0f7c16c82dd079a545c35981ed2a25003616885770fce019403787170fba1c7c1ef82d905ba0f3415e805b006e02ec192827104e60c6412e87490cee00345ae8295169502ee168857700de0f341f1811f09aa109429f8d03075a316201bc05b01ea)))) (q (q (ReplayFast.packedGroup 6 0x7c06f871d1a161cac487947f02a100763d3803500a649f400e83cd00aa16cc1d080e1009a044a02ac05324fa0f3c00ec039003e00744b24053878a0f6c0764043806a03f41158112806b07f423485d30a2600ea014c6c10d9600a2019c90b06fe00c636086cb049200a615284c08047032c02a8f23032e3ffa00fc0bf00d1007601d8077026e037c69a80eb0aba066c1ed837906f61d043a4875505ee1ae436086cb049e09d401984c507da09ac9bc818c801704a422440078f4e001c2f88139006e007400583cd01c20e840118029012200c45e8801f14a100c600580070be204e401b801d079a03840118243021600a63d383a100ae18c45289267049a2f42011c7a70016001c2f88139079a03841d0801d006e090c2c785b306fa53c40868cdf0e820bdc48585730046015c31885ed0262123404a8042804704e4011400b8016007609c80070be209da005c00b00a600dc09c83e5001a015c31881af238e512400385f110ce00c404e813900a6018416b934f00aa0f943d390472af6499ca6481cf1216098c2f6400b80a6471c09c80070be2018412187a704de0f7c03583e1269e038406580a080131a8497f93b4800f034409c805301ae0f340148007001202dc02c86092dd5002600380d7079a04e406880610012038413d86092dd607bcac38053079a04e4030830b00fa47f404f4009800e00a406b83cd00a615dc09c80d100c2013c121800900f201f448e92c923fa528c1178091079e08fc31c81350039002600380d701a2002400583cf02720184121803523a6156a00ec01d031e1c445344035849a499c09c8061009e182411f400b86e600d2004c0d7000e0dcc01a805302725bac103800716a62f4406b83cd0aee0184027800901ca03dc1d940098272018406b83cd01a2014c0038b530616027a003c02901ae0f34029803702720344030824304760df4a78874105ee00c402c80070016022405a826f0011022609c806104861bb4a58827c801701e403e80b50242029400580910eee1a340b940078272090c1be82f729e2014c03080e112d609ec185807d000e528c090808880b301843d383a102860312014c0d7079a014c09c80d100c2090c3d3802906fa1d2404a83a100b205b4ae240958272014c01483cd012a0f2c004c13904860df402980610f4e18c43a48741013e0d3c004409f809e0224a518184812b34bc04f4029804e00a41e68577027201840278297012a023c185896b04f601f400394a3024204ea06bc0d1238e512406b830b01f6025431e83e70c1a499a07dc2f70c1205f206bd44905ee1d5409c9517238e034406b825f02f9035e01b8053035e04e48af944905ee471c030804f012a09dc0b784490232452a068c03701a2014c2bb40d1850e018402782430f4e04e402b80a9021603240068101020e008c0ac8b5317d2592ca51826f0275033e1768ad515ae1d6c0ed87ae816f0dac3d383a104710226027813b0aed0186b99806102ee090c1c982ef0f4e00d42a6808901520342044c0612e6605dc0448747006e043a030c2430726483c1e6803727f20bbcb9982532dd649042b48035079e222ca0980fb16a605f40578059016e326c0428095059a015c31b8639019e1874b9f857705821f2c0308c83050a10f410f92cb01a6035c7634173968a2cac0b297a51621035e6418a0b0442035c9a18e91051a3b0a0b7d34902520f2c224413987320e3c025410f80ae004c8d640a18142043a094c6911919032e02a8199035a3c62061cf5f034a3cd2046c3c502c101461ed90688097016c02782e70186032c0948767070a012c028808c8097012c599405180a20242094c3190197014404b40c380a2025c02d804f00a202c406187230aed030e01d80c300a2013c02d80b1049a01942ea800d0ece1e9402d82e7029a2b8c20886590efa0d2442f8a9b0682032c0fa81c1096a04e2061c051009e016c058803b049a01942ea87670a26053457184110efa0d2411b89010f2e04a42c58e3f18b102c604b831880970ebc025405180a202c43ef805b009e0b9c116814d06321d9c369869926da2434bbb87772a5902c60af805180a202c401d8e4b067102c6027805b00a202c41c286d30ece00ec17391ab02ce05349b640b1809e016c28f8577292e00ea028c065009e016c01d805101620e142ea86990a3e24342bb9273239e092c5078b328163016c0bf8065009e0c1c18285f7018602c40dd40c380b600ec3c593b30aee030c1d5942880a3013c06185f100ca016c01d861902de5ddc0dd8b3323ba014434c416f85ce1754183836082bf093401d415d86920244504415b814e138402b40058e1e0012001c70f0005024e3878092803f05d400f406380c6007a041c083003d055e186801e801b003400f415585b6007a011c023003d051e2ab801e8273105400f412f853e007a093c67d003d048e123801e80b3016400f411bac32007a088c521003d042e28a801e820f4c7400f410591a2007a080c86d003d039e256801e81c7140400f40dd90d6007a068c47f003d0336ba1801e819710ac00f40c98832007a060c719003d02ce380801e81571bfc00f40a98dce007a053c4e3003d025e3ee801e81231f9c00f40678e1e061a01bc7dd000500160338003800600142bb40038312185c0c487df00a6000cbc682f7077655d4124870b009a) (q (ReplayFast.packedGroup 6 0x9340038389151e0c54a81890d231a0a8a00ec04f0712012c001800700ae2a34049811d1515004e0af817e80171f7c048821d23a6182400996f5235a1d5400f800b2dca0f841ed809b064a0ba4025400b803e18248e9809100265bd410e801d049a002c2f682c504d24d3a005c43124ce002a00fc60923a60244009821d235a1d1c00e87a5079e007c10095eb0bda10c4528401f81220f3c1e58013003a093410e91d30c1209440258179055a294421880c504d217b200ec609049a0ab48e98071012208742348013235a146c00e9481000e019c25e401d8c12085c3288a50802f05fc00b4019ae6e115c0c981971d19002e011800a801300440488017079e002400b8019004206940cf8011003a1924823401d80960f6c0144009802e0f8c00880190042068c12a87df003a471c01280c3003e00241248577057e2a6c3018a8e804b00740088017037a0f6c24d4021802e0f3c00887df004a006400b863122e606840108f8c804b007401380250339009e00b801d003e037c00c80110702126c02d835b07c6024432887ac804300840a64019803a005c013801f0032074c00887df0c6205345cd40198056009c01a8011003a1f7c00b864f00320f84136947f0ade1604213828f02a227f4025402b803a009c00f80110fbe005c0de81b52102014424d814c804f005c00e802700960f6c1334027802e0064a09805301ea00ac008801d0fbe0f8c3279475276a009c08183a5051e1e3401483d302720c9cb2e91df0562058c0b4907d20de41b483990791e6e3aec0a78215086e106a015c01d002e0084025802500530f8435e402587b6005a010c1e70492002200ec3cf002d00663d187a7002e00441f0864f00320074010814d1b7100860d28e4f0f2a389200ec011002e00643d3805b0f4a1e8c72a8dc9075e15f200cc7a70076012c1f0864f07861af40ea40178022005c3d3874f14ea012c1e283cb064a00eca09818303a9005e0088019008a005c03f4019802e00442d9818327ad005e00b94130032004200bc017003a00440c1804b049a03d402293c70fbe0244909831905921ddcbd2963e803b007400b80210962242a010c4b1006600c402a401d802e00440c185ec802f004400b80198c62044a00bc01700224f5c2f64017802e012c2588031003200741dc80ba803b00440108112803351ac07640178022005c00c865300760bbc00e80ed03ae1ae433d401d80764fe405d4019802e03d42b98112802f18c4008c017009603d4021801d004a0e9400c802d282600d4032805b007600449e3861f00fe00a4258857f07e200ac5d4908b015a0792015c097025604ca014c4ab074200ec02580f5074a504c01480d9023612c42b580570fb24d2403640298916075c9f3815a802300ec032804b01ea0564115804d0a1615241eb86ed029612142448181002201243ea8141008d009600c8017009603d4016801d282600d43a48747004a00a403f814b007601342528013078204e40714029803a009400c8017005a010ca0980350e8e1d2402580f500ca00ec25283c105560abc014861f0956015c088402982b208ac330804c804b1d1c3a48019002e012c07a802d006a00e4032803b094a053409c804d03a1006600b804b01ea00740218572802f00b400b808d0032007405d8cdf0492274a00cc0250032142c016801d282600d412483b906fe058401987410ae2152493a870d02b2125403a4025802e04e401a804d002e00dc0168065035e023400b8037005a0f1402b82b50182020a00cc017006e00b401a822b17524364845818b078a45ca00bc03706b200b400e8043282600d401c83a3079a0064012822b00fe2ea41d0914121b23f9c845916701c23c140a280f304b22a1417f8a8b151e2a6c00b878310c10066016801d006a337c9eb837d0032090c0264025805a00e41e5802d00720f3493e8037003a010ca098035058e00941be8029000e015c35c807902ae013403f40258c6a00740219413006a1d0417b857303f200ac0ac814b081204540124029a4fa00b400e804328260b1c01c83cd006e0df400380570d721b0455980590052020c12d8041148a013c04381ca8053010c02c837d0d961ae40aa802900f6055a014c37d0d96010c003851d003a504c01a8155074200a45228571009a07dc39e402d803a00b41ed83cf04cd014e1c681cc805b00740a980fd0086012c07a802d0e8e142c279402d806a007402180fd02a603fc9e6926f1366012c02983e3026e04cc01681032ad2082c02e82b101aa15da02ec3c907861af2029c05301ea504c526823509864f1c2a4813307d20564013808080a703d41014043806a1e9c3a6804b00a6017402180fc80bb29d41d180530f461e9c01a80611b9229742be805d00760c1c0b8945d165a056c3ad92990d5d01863d18059806a2ea2029c6b500c9010e07a93191a2a047c2a485470912056200ec05900a60f8c9e68043003a012c04c8035079e0f8400f80df0e3a342c192832124ea09ac0ac8409015e07ca02cc3db00a7010c00e804b013200d40768053079a01841e285b30742031c07680590dda34bc64d81d7002101862d9801d0e861d3403286b50962162401d40598b660e84077810904b2028a008c49f00220a9a029c1590225007600e800700a501561e2837c80a7044c01a804c803b00741e7804301da) (ReplayFast.packedGroup 5 0xc048800100ca002401d875b000e1ebc486918d2d3e2a12009c00900760004003814880130004004801300b6001419b4013800e000c0058009002a013c00987770001004e3b385af0c3a013400086030f4e000cbd2919b0c5607a40b384fb0e6a004c2bb8249077249f4064837f07020a743a096e315b62a140ec8ad28027000430183b72a7a004a00ac0090002180c3e093f90eee06bcbd288fd01b60a4a004c0030012002e0488064801300042fe800915ae002c0d887770f8e247c3f9939f15b5002e00580071509002e00086e10016013c8d4890d231a392c00e400b800217f41028bbc8013002402d80070016005414e832b00010056027800300c61e9c00680c9000604ba005c0010bfa516448f87f3124223043c180030ece46a4991815d0525002600a80018006025c000875b00122d2c002800b000e2a6c5c68913122e216c00b8019009e0c54039401986b203d446d838d07ba5bac43287a8802f01945998b27048229341a8400b80122d2ca2e803a801319a462c40018002002c0328003001a25f44bc875b002e176458493e11226245c46087f5155200ec5938591103a17ec11286270c521334267812f00120d1c2fd82fb05de0e3407882c709e20df44bd812d0b82416200bc0010016000c00681050319002600f804e800346bc3d28003001a25f44bc803b164e001c1208a9b0eb6001403285fb0b222e34489891711821fd43cb86290c4e06dc0dc84cd08862eec09788a10192136c5a28bcb16322b8c017812d0f7e00041c6804e800b0244001c0190012000c01d878b0fbe1e8c00280f50e1218648d98011002e0fac17e94812d2e123c61d40198012000c01d878b00b61f7c3d180f9000a03d401081ff05c60bcc0c08709118a18649f389f5236651743c2801107960f3429d801702f64caca40974905fa274404280b9098e0d7c09594e30d7603a46348bc5022e0064641813d087e034a010c0090fbe0634004800300761f7c002823d02fe18640084009a4260014004803b27f215dc3bf8a4b123e1fcc19e80f8802723f41494009800a015c009805b000e4fe41c681af03be15dc0c1824d01f21ddc52589231242212c42788cf11821834004816700420a245474021801215dc37a861d01f21b4c0028213057e1c4c14c86950eb6133402f85ed11ae0f3c104401380ae0d64009860d0011001602580070009007e3db8ae2800b0014025800324250016379800501f2119402580032a82015c00f800300ae002c343831c803f002c001945d04d900762fe969f027d00160258003000a007c18a801d01f1007e003804a800b007c002804a803f012c001804f01f2))) (q (ReplayFast.packedGroup 4 0x16000800b03760014003c3b505d9001600180ab0002002c0dd83050c0600243d3800705fe001402694451246003c064829100de15dc008800d27f20ee401e89028023002400180072c5a049a007c003015600243d38001001606ec00382ff046609242bb86fb02ca195436e89c105220334053800e8017000c04b40078006025c00080070631002600180b10003002c00280010f82002430d801124ce001400580090076001c001800d000204943e0861b009a450403280130efe004400a8f0504b2095c8b385a7220a0e341ea86a52a5e05ac0674015ac5a023cb2e8a50801f048c06e400b8006002c00a8381001200ec00087c100061874006800f002e02a4121814701c9005e30e800f279a00240da8015070200ec1f08017045208640f64017801200043bf85fd009e1d6c1c481dd2719003e001800d002a0e04004803b002e15dc05983b9007e4e24a8b83e527aa6094007955c802f005c00085fd076e334c490891f1166230406d87f3000217f40048a8d150a022c3ad93e103220a4a00bc009000e00ea00ac0090002005400280650bfa1b8401d8017009e4fe4bf68576802f11a400480010efe001403285fd002a1b8401d80030ece54f48d4955b2dc615dc48a89170d4e2b54073884b0fea16445688adb065a1fc423b8626802b) (q (ReplayFast.packedGroup 2 0x1a04161400380060034000809100ca164400581bb0bfa511449287f50012003c31384cd0022013c177838d025e0df2008c5910002002c0dd8bf505d9003e0b38001000a000c04880650b22153c00581bb0bfa51144928829124222cc962846901561ddc00482ed003619742b081b3009e105c05e80630989) (ReplayFast.packedGroup 0 0x1001606ec0038001000a000c1728e4b02ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36352 : (runProg 6 (evenMask 217) (s36352,get4 s36352 0) p36352).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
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
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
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
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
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
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h14 h15 h46 h52 h60 h64 h78 h79 h91 h96 h103 h114 h124 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u116 := (R u52 Z2666 52)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36352 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3357,Z7194,(R u1 Z6 1)⟩,⟨Z941,Z4394,Z941,Z941⟩,⟨Z1734,Z5386,Z1734,Z1734⟩,⟨(R u15 Z2414 15),Z6402,(R u15 Z2414 15),(R u15 Z2414 15)⟩⟩,⟨⟨(R u68 Z173 68),Z3629,Z7367,(R u68 Z173 68)⟩,⟨Z1126,(R (R Z4751 u14 14) u78 78),Z1126,Z1126⟩,⟨Z1952,Z5582,Z1952,Z1952⟩,⟨(R u60 (R u52 Z2668 52) 60),(R Z6674 u46 46),(R u60 (R u52 Z2668 52) 60),(R u60 (R u52 Z2668 52) 60)⟩⟩,⟨⟨(R u65 Z424 65),Z3859,(R Z7542 u46 46),(R u65 Z424 65)⟩,⟨Z1299,(R (R (R Z4843 u14 14) u78 78) u114 114),Z1299,Z1299⟩,⟨(R u57 Z2093 57),Z5828,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u117 Z2836 117),(R Z6870 u46 46),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4122,(R Z7843 u46 46),(R (R Z649 u78 78) u79 79)⟩,⟨Z1500,Z5163,Z1500,Z1500⟩,⟨Z2237,Z6142,Z2237,Z2237⟩,⟨(R u57 Z3011 57),(R Z7012 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3422,Z7233,(R u65 Z25 65)⟩,⟨(R u4 Z987 4),Z4506,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1790 u39 39),(R Z5424 u91 91),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2461,Z6494,Z2461,Z2461⟩⟩,⟨⟨Z228,Z3691,Z7431,Z228⟩,⟨Z1160,(R (R Z4770 u14 14) u78 78),Z1160,Z1160⟩,⟨Z1974,Z5698,Z1974,Z1974⟩,⟨(R u53 Z2726 53),Z6740,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z487 u78 78),Z3883,(R Z7627 u46 46),(R Z487 u78 78)⟩,⟨Z1335,(R (R Z4871 u14 14) u78 78),Z1335,Z1335⟩,⟨Z2140,(R Z5858 u114 114),Z2140,Z2140⟩,⟨(R Z2908 u116 116),Z6907,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R u15 Z719 15),Z4198,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R Z1551 u78 78),(R Z5202 u114 114),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2281,(R Z6217 u46 46),Z2281,Z2281⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7068,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3498,Z7258,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1056 117),Z4604,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1836 4),(R (R Z5495 u91 91) u114 114),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u128 Z2492 128),(R Z6554 u46 46),(R u128 Z2492 128),(R u128 Z2492 128)⟩⟩,⟨⟨(R Z304 u39 39),Z3732,Z7458,(R Z304 u39 39)⟩,⟨Z1189,(R (R Z4791 u14 14) u78 78),Z1189,Z1189⟩,⟨(R u103 Z2024 103),Z5770,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 Z2745 117),Z6779,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z3993 u14 14) u78 78),(R Z7682 u46 46),(R u4 Z554 4)⟩,⟨Z1363,(R (R (R Z4890 u14 14) u78 78) u114 114),Z1363,Z1363⟩,⟨Z2181,Z5990,Z2181,Z2181⟩,⟨(R u121 Z2934 121),Z6935,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4277,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1605 u79 79) u91 91),Z5234,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2325,Z6272,Z2325,Z2325⟩,⟨Z3211,(R Z7103 u46 46),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3575,Z7298,(R u4 Z156 4)⟩,⟨Z1101,Z4658,Z1101,Z1101⟩,⟨(R u117 Z1903 117),Z5552,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6618,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u68 Z366 68),Z3789,Z7509,(R u68 Z366 68)⟩,⟨Z1231,(R (R (R Z4811 u14 14) u78 78) u91 91),Z1231,Z1231⟩,⟨(R u103 Z2058 103),Z5800,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u53 Z2762 53),Z6803,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4027 u14 14) u78 78) u114 114),(R Z7750 u46 46),(R u68 Z590 68)⟩,⟨Z1470,Z5087,Z1470,Z1470⟩,⟨Z2214,Z6062,Z2214,Z2214⟩,⟨(R u60 (R u57 Z2950 57) 60),Z6977,(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨Z890,(R Z4344 u91 91),Z890,Z890⟩,⟨(R u128 (R u96 Z1651 96) 128),Z5291,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2386,Z6329,Z2386,Z2386⟩,⟨(R u128 Z3304 128),Z7140,(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3376,Z7199,(R u1 Z11 1)⟩,⟨Z966,Z4406,Z966,Z966⟩,⟨Z1743,Z5393,Z1743,Z1743⟩,⟨(R u103 Z2429 103),Z6426,(R u103 Z2429 103),(R u103 Z2429 103)⟩⟩,⟨⟨(R u1 Z180 1),Z3637,Z7389,(R u1 Z180 1)⟩,⟨Z1130,(R (R Z4756 u14 14) u78 78),Z1130,Z1130⟩,⟨Z1961,Z5664,Z1961,Z1961⟩,⟨(R u60 (R u52 Z2674 52) 60),(R Z6690 u46 46),(R u60 (R u52 Z2674 52) 60),(R u60 (R u52 Z2674 52) 60)⟩⟩,⟨⟨(R u65 Z431 65),Z3866,Z7568,(R u65 Z431 65)⟩,⟨Z1310,(R (R Z4848 u14 14) u78 78),Z1310,Z1310⟩,⟨(R u57 Z2102 57),Z5834,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z6885,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u15 Z707 15),Z4134,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1518,Z5171,Z1518,Z1518⟩,⟨Z2241,(R Z6154 u46 46),Z2241,Z2241⟩,⟨(R u121 Z3036 121),Z7024,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3465,Z7239,(R u65 Z29 65)⟩,⟨(R u68 Z1002 68),Z4562,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u103 Z1803 103),(R Z5445 u91 91),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6502,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨Z251,Z3710,Z7438,Z251⟩,⟨Z1165,(R (R Z4776 u14 14) u78 78),Z1165,Z1165⟩,⟨(R u103 Z2005 103),Z5707,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u53 Z2731 53),Z6750,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z493,(R (R Z3978 u14 14) u78 78),Z7637,Z493⟩,⟨Z1339,(R (R Z4876 u14 14) u78 78),Z1339,Z1339⟩,⟨(R Z2161 u46 46),Z5868,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2918 57),Z6911,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u15 Z723 15),Z4222,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1566,(R Z5212 u91 91),Z1566,Z1566⟩,⟨(R Z2292 u124 124),Z6224,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3158,Z7076,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3530,Z7262,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1064 117),Z4619,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1851 68),(R Z5505 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u128 Z2496 128),Z6578,(R u128 Z2496 128),(R u128 Z2496 128)⟩⟩,⟨⟨(R u4 Z335 4),Z3738,(R Z7464 u46 46),(R u4 Z335 4)⟩,⟨(R Z1208 u32 32),(R (R Z4795 u14 14) u78 78),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u103 Z2028 103),Z5781,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 Z2750 117),Z6784,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4002 u14 14) u78 78),(R Z7693 u46 46),(R u4 Z561 4)⟩,⟨(R u60 Z1398 60),(R (R Z4896 u14 14) u78 78),(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨Z2186,Z6006,Z2186,Z2186⟩,⟨(R u121 Z2938 121),Z6940,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4290 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 Z1638 96),Z5268,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2336,Z6284,Z2336,Z2336⟩,⟨(R Z3235 u64 64),Z7110,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3586,Z7304,(R u68 Z161 68)⟩,⟨Z1110,(R Z4676 u114 114),Z1110,Z1110⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z5560 u114 114),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2613,Z6634,Z2613,Z2613⟩⟩,⟨⟨(R u68 Z373 68),Z3806,Z7516,(R u68 Z373 68)⟩,⟨(R u57 Z1245 57),(R (R Z4817 u14 14) u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u103 Z2062 103),(R Z5805 u114 114),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u117 Z2787 117),Z6824,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u15 Z611 15),(R (R Z4033 u14 14) u78 78),Z7782,(R u15 Z611 15)⟩,⟨Z1475,(R Z5132 u114 114),Z1475,Z1475⟩,⟨Z2220,Z6078,Z2220,Z2220⟩,⟨(R u57 Z2954 57),Z6986,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z901,(R Z4350 u91 91),Z901,Z901⟩,⟨(R u1 Z1663 1),(R Z5298 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2397 u78 78),Z6340,(R Z2397 u78 78),(R Z2397 u78 78)⟩,⟨(R u128 (R Z3311 u124 124) 128),Z7173,(R u128 (R Z3311 u124 124) 128),(R u128 (R Z3311 u124 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3385,(R Z7211 u46 46),(R u1 Z15 1)⟩,⟨Z970,Z4418,Z970,Z970⟩,⟨(R Z1762 u114 114),Z5401,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u103 Z2435 103),Z6454,(R u103 Z2435 103),(R u103 Z2435 103)⟩⟩,⟨⟨(R u65 Z207 65),Z3644,Z7402,(R u65 Z207 65)⟩,⟨Z1137,(R (R Z4761 u14 14) u78 78),Z1137,Z1137⟩,⟨Z1965,Z5672,Z1965,Z1965⟩,⟨(R u60 (R u52 Z2681 52) 60),Z6716,(R u60 (R u52 Z2681 52) 60),(R u60 (R u52 Z2681 52) 60)⟩⟩,⟨⟨(R Z461 u14 14),Z3875,Z7588,(R Z461 u14 14)⟩,⟨Z1316,(R (R (R Z4862 u14 14) u78 78) u114 114),Z1316,Z1316⟩,⟨(R u121 Z2119 121),Z5843,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u52 Z2878 52),Z6892,(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨(R u15 Z711 15),Z4154,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u96 Z1530 96),(R Z5179 u114 114),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u60 Z2248 60),Z6182,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 (R u52 Z3060 52) 60),Z7038,(R u60 (R u52 Z3060 52) 60),(R u60 (R u52 Z3060 52) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3471,Z7245,(R u65 Z33 65)⟩,⟨(R u68 Z1013 68),Z4585,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1818,(R Z5471 u91 91),Z1818,Z1818⟩,⟨(R u128 Z2483 128),(R Z6517 u46 46),(R u128 Z2483 128),(R u128 Z2483 128)⟩⟩,⟨⟨Z270,Z3718,Z7444,Z270⟩,⟨Z1176,(R (R Z4780 u14 14) u78 78),Z1176,Z1176⟩,⟨(R u103 Z2010 103),Z5756,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2737 117),Z6758,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z523,(R (R Z3985 u14 14) u78 78),Z7649,Z523⟩,⟨Z1344,(R (R Z4881 u14 14) u78 78),Z1344,Z1344⟩,⟨Z2167,Z5958,Z2167,Z2167⟩,⟨(R u57 Z2926 57),Z6917,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u15 Z729 15),Z4234,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u15 Z1570 15),(R (R Z5216 u91 91) u114 114),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2308,Z6242,Z2308,Z2308⟩,⟨(R (R Z3182 u46 46) u64 64),Z7084,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3546,(R Z7274 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1070,(R Z4628 u114 114),Z1070,Z1070⟩,⟨(R u68 Z1862 68),Z5528,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u128 Z2500 128),(R Z6585 u46 46),(R u128 Z2500 128),(R u128 Z2500 128)⟩⟩,⟨⟨(R u4 Z345 4),Z3758,(R Z7475 u46 46),(R u4 Z345 4)⟩,⟨(R u96 Z1217 96),(R (R (R Z4801 u14 14) u78 78) u91 91),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2044,Z5788,Z2044,Z2044⟩,⟨(R u53 Z2754 53),(R Z6789 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4015 u14 14) u78 78),Z7720,(R u68 Z574 68)⟩,⟨(R Z1415 u32 32),(R (R Z4903 u14 14) u78 78),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2193,Z6030,Z2193,Z2193⟩,⟨(R u121 Z2942 121),Z6949,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z859,Z4310,Z859,Z859⟩,⟨(R u96 Z1643 96),Z5278,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2346,Z6304,Z2346,Z2346⟩,⟨(R u128 Z3244 128),Z7120,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3594,Z7340,(R u68 Z165 68)⟩,⟨Z1116,(R Z4690 u114 114),Z1116,Z1116⟩,⟨Z1924,(R Z5566 u114 114),Z1924,Z1924⟩,⟨Z2639,Z6653,Z2639,Z2639⟩⟩,⟨⟨(R u1 Z389 1),Z3830,Z7525,(R u1 Z389 1)⟩,⟨(R u121 Z1270 121),(R (R Z4821 u14 14) u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2070,Z5813,Z2070,Z2070⟩,⟨Z2806,Z6836,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z4041 u14 14) u78 78),Z7788,(R u15 Z615 15)⟩,⟨Z1484,(R Z5151 u114 114),Z1484,Z1484⟩,⟨Z2224,Z6102,Z2224,Z2224⟩,⟨(R u121 Z2979 121),Z6992,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z915 u114 114),(R Z4366 u91 91),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u65 Z1694 65),Z5305,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2401,Z6362,Z2401,Z2401⟩,⟨Z3327,Z7179,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3415,Z7227,(R u65 Z21 65)⟩,⟨(R u52 (R u4 Z980 4) 52),(R Z4490 u114 114),(R u52 (R u4 Z980 4) 52),(R u52 (R u4 Z980 4) 52)⟩,⟨Z1773,(R Z5419 u91 91),Z1773,Z1773⟩,⟨(R u103 Z2444 103),Z6470,(R u103 Z2444 103),(R u103 Z2444 103)⟩⟩,⟨⟨(R u65 Z214 65),Z3671,Z7425,(R u65 Z214 65)⟩,⟨Z1154,(R (R Z4766 u14 14) u78 78),Z1154,Z1154⟩,⟨Z1970,Z5691,Z1970,Z1970⟩,⟨(R u53 Z2721 53),Z6722,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z469,Z3879,(R Z7601 u46 46),Z469⟩,⟨Z1328,(R (R Z4867 u14 14) u78 78),Z1328,Z1328⟩,⟨(R u121 Z2126 121),Z5852,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u128 Z2899 128),Z6902,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u15 Z715 15),Z4174,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u96 Z1537 96),Z5188,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2264,Z6206,Z2264,Z2264⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7049 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3489,Z7251,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1038 53),Z4596,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u52 (R u4 Z1828 4) 52),(R Z5484 u91 91),(R u52 (R u4 Z1828 4) 52),(R u52 (R u4 Z1828 4) 52)⟩,⟨(R u128 Z2488 128),Z6538,(R u128 Z2488 128),(R u128 Z2488 128)⟩⟩,⟨⟨(R Z279 u78 78),Z3726,Z7454,(R Z279 u78 78)⟩,⟨Z1180,(R (R Z4785 u14 14) u78 78),Z1180,Z1180⟩,⟨(R u103 Z2014 103),Z5766,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u117 Z2741 117),Z6764,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R (R Z3989 u14 14) u78 78) u91 91),Z7660,(R (R Z545 u79 79) u91 91)⟩,⟨Z1349,(R (R Z4885 u14 14) u78 78),Z1349,Z1349⟩,⟨Z2175,Z5974,Z2175,Z2175⟩,⟨(R u121 Z2930 121),Z6927,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4254 u91 91),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u96 Z1581 96),Z5227,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R Z2319 u46 46),Z6260,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u128 Z3196 128),Z7090,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3563,Z7284,(R u4 Z152 4)⟩,⟨Z1090,(R Z4650 u114 114),Z1090,Z1090⟩,⟨(R u53 Z1879 53),Z5547,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6606,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u4 Z352 4),Z3775,(R Z7483 u46 46),(R u4 Z352 4)⟩,⟨(R u96 Z1223 96),(R (R (R Z4806 u14 14) u78 78) u91 91),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R Z2052 u39 39),Z5794,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u53 Z2758 53),Z6798,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4022 u14 14) u78 78),Z7735,(R u68 Z583 68)⟩,⟨Z1447,Z5078,Z1447,Z1447⟩,⟨Z2207,Z6046,Z2207,Z2207⟩,⟨Z2946,Z6968,Z2946,Z2946⟩⟩,⟨⟨Z882,(R Z4330 u91 91),Z882,Z882⟩,⟨(R u128 (R u96 Z1647 96) 128),Z5285,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2379,Z6316,Z2379,Z2379⟩,⟨Z3263,Z7129,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3603,Z7363,(R u68 Z169 68)⟩,⟨Z1122,Z4704,Z1122,Z1122⟩,⟨(R Z1945 u46 46),(R Z5573 u114 114),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2662 u116 116),(R Z6660 u46 46),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u65 Z415 65),Z3840,Z7534,(R u65 Z415 65)⟩,⟨(R Z1282 u91 91),(R (R Z4839 u14 14) u78 78),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2082,Z5821,Z2082,Z2082⟩,⟨(R u53 Z2819 53),Z6853,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z645,(R (R Z4045 u14 14) u78 78),(R Z7808 u46 46),Z645⟩,⟨Z1496,Z5157,Z1496,Z1496⟩,⟨Z2233,Z6122,Z2233,Z2233⟩,⟨(R u60 (R u57 Z3001 57) 60),Z7003,(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨Z928,Z4382,Z928,Z928⟩,⟨Z1717,Z5339,Z1717,Z1717⟩,⟨Z2407,Z6381,Z2407,Z2407⟩,⟨Z3351,Z7190,Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3359,Z7196,(R u1 Z8 1)⟩,⟨Z942,(R Z4397 u114 114),Z942,Z942⟩,⟨Z1735,Z5388,Z1735,Z1735⟩,⟨(R u15 Z2417 15),Z6406,(R u15 Z2417 15),(R u15 Z2417 15)⟩⟩,⟨⟨(R u68 Z174 68),Z3632,(R Z7384 u46 46),(R u68 Z174 68)⟩,⟨Z1127,(R (R Z4752 u14 14) u78 78),Z1127,Z1127⟩,⟨Z1954,Z5583,Z1954,Z1954⟩,⟨(R u52 Z2669 52),Z6677,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u65 Z427 65),Z3860,(R Z7553 u46 46),(R u65 Z427 65)⟩,⟨Z1300,(R (R Z4844 u14 14) u78 78),Z1300,Z1300⟩,⟨(R u57 Z2095 57),Z5830,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2843 117),(R Z6874 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z650 u78 78),Z4126,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1505,Z5164,Z1505,Z1505⟩,⟨Z2238,Z6146,Z2238,Z2238⟩,⟨(R u57 Z3012 57),Z7013,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3424,(R Z7234 u46 46),(R u65 Z26 65)⟩,⟨(R u52 (R u4 Z989 4) 52),Z4508,(R u52 (R u4 Z989 4) 52),(R u52 (R u4 Z989 4) 52)⟩,⟨(R u103 Z1796 103),(R (R Z5425 u91 91) u114 114),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2463,Z6498,Z2463,Z2463⟩⟩,⟨⟨Z244,Z3692,Z7434,Z244⟩,⟨Z1161,(R (R Z4772 u14 14) u78 78),Z1161,Z1161⟩,⟨Z1975,Z5701,Z1975,Z1975⟩,⟨(R u53 Z2727 53),Z6745,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R Z488 u78 78),Z3884,Z7633,(R Z488 u78 78)⟩,⟨Z1336,(R (R Z4872 u14 14) u78 78),Z1336,Z1336⟩,⟨Z2151,(R Z5859 u114 114),Z2151,Z2151⟩,⟨(R u57 Z2914 57),Z6908,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u15 Z720 15),Z4206,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1553,Z5206,Z1553,Z1553⟩,⟨(R Z2289 u124 124),(R Z6218 u46 46),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7070,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3501,Z7259,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1058 117),Z4606,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u52 (R u4 Z1837 4) 52),(R (R Z5498 u91 91) u114 114),(R u52 (R u4 Z1837 4) 52),(R u52 (R u4 Z1837 4) 52)⟩,⟨Z2493,Z6558,Z2493,Z2493⟩⟩,⟨⟨(R u103 Z323 103),Z3733,Z7461,(R u103 Z323 103)⟩,⟨(R Z1203 u32 32),(R (R Z4792 u14 14) u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u103 Z2025 103),Z5772,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 Z2747 117),Z6780,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z3994 u14 14) u78 78),Z7688,(R u4 Z555 4)⟩,⟨Z1364,(R (R (R Z4892 u14 14) u78 78) u114 114),Z1364,Z1364⟩,⟨Z2183,Z5994,Z2183,Z2183⟩,⟨(R u121 Z2935 121),Z6936,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u1 Z823 1),Z4278,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u96 Z1635 96),Z5251,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2328,Z6274,Z2328,Z2328⟩,⟨(R Z3232 u64 64),Z7107,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3577,Z7301,(R u4 Z157 4)⟩,⟨Z1103,Z4666,Z1103,Z1103⟩,⟨(R u117 Z1905 117),Z5555,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u52 Z2573 52),Z6620,(R u52 Z2573 52),(R u52 Z2573 52)⟩⟩,⟨⟨(R u68 Z367 68),Z3800,Z7512,(R u68 Z367 68)⟩,⟨Z1235,(R (R (R Z4812 u14 14) u78 78) u91 91),Z1235,Z1235⟩,⟨(R u103 Z2059 103),Z5801,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u53 Z2763 53),Z6818,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4028 u14 14) u78 78) u114 114),(R Z7755 u46 46),(R u68 Z592 68)⟩,⟨Z1471,(R (R Z5096 u91 91) u114 114),Z1471,Z1471⟩,⟨Z2215,Z6066,Z2215,Z2215⟩,⟨(R u57 Z2951 57),(R Z6978 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z891,(R (R Z4345 u91 91) u114 114),Z891,Z891⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5293,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2391,Z6330,Z2391,Z2391⟩,⟨(R u128 (R u96 Z3305 96) 128),Z7142,(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3378,Z7204,(R u1 Z12 1)⟩,⟨(R Z967 u91 91),Z4408,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1749,Z5395,Z1749,Z1749⟩,⟨Z2430,Z6430,Z2430,Z2430⟩⟩,⟨⟨(R u1 Z181 1),Z3639,(R Z7392 u46 46),(R u1 Z181 1)⟩,⟨Z1134,(R (R Z4758 u14 14) u78 78),Z1134,Z1134⟩,⟨Z1962,Z5665,Z1962,Z1962⟩,⟨(R u60 (R u52 Z2675 52) 60),(R Z6692 u46 46),(R u60 (R u52 Z2675 52) 60),(R u60 (R u52 Z2675 52) 60)⟩⟩,⟨⟨Z436,Z3868,Z7575,Z436⟩,⟨Z1311,(R (R Z4859 u14 14) u78 78),Z1311,Z1311⟩,⟨(R u121 Z2112 121),(R Z5838 u114 114),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u117 Z2847 117),Z6886,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u15 Z708 15),Z4142,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5173,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2242,Z6160,Z2242,Z2242⟩,⟨(R u121 Z3037 121),Z7028,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3467,Z7242,(R u65 Z30 65)⟩,⟨(R u68 Z1004 68),(R Z4566 u114 114),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1805,(R Z5452 u91 91),Z1805,Z1805⟩,⟨(R (R Z2478 u46 46) u64 64),Z6506,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R Z254 u14 14),Z3712,Z7439,(R Z254 u14 14)⟩,⟨Z1169,(R (R Z4777 u14 14) u78 78),Z1169,Z1169⟩,⟨(R u103 Z2007 103),Z5753,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u53 Z2732 53),Z6752,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u15 Z505 15),(R (R Z3979 u14 14) u78 78),(R Z7639 u46 46),(R u15 Z505 15)⟩,⟨Z1340,(R (R (R Z4877 u14 14) u78 78) u114 114),Z1340,Z1340⟩,⟨(R Z2162 u46 46),Z5871,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2920 57),Z6912,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u15 Z724 15),Z4228,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u15 Z1567 15),(R Z5213 u91 91),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R Z2293 u124 124),Z6234,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7078 u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3531,(R Z7268 u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1065 117),(R Z4625 u114 114),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1853 68),Z5522,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u128 Z2497 128),Z6581,(R u128 Z2497 128),(R u128 Z2497 128)⟩⟩,⟨⟨(R u4 Z339 4),Z3739,Z7465,(R u4 Z339 4)⟩,⟨(R u96 Z1210 96),(R (R Z4797 u14 14) u78 78),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u103 Z2029 103),Z5782,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 Z2751 117),Z6785,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4004 u14 14) u78 78),Z7702,(R u4 Z563 4)⟩,⟨(R u60 Z1403 60),(R (R Z4897 u14 14) u78 78),(R u60 Z1403 60),(R u60 Z1403 60)⟩,⟨Z2187,Z6010,Z2187,Z2187⟩,⟨(R u121 Z2939 121),Z6941,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4294,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z5272,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2342,Z6294,Z2342,Z2342⟩,⟨Z3237,Z7112,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3589,Z7320,(R u68 Z162 68)⟩,⟨Z1113,(R Z4678 u114 114),Z1113,Z1113⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5562,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u52 Z2618 52),(R Z6638 u46 46),(R u52 Z2618 52),(R u52 Z2618 52)⟩⟩,⟨⟨(R u68 Z378 68),Z3823,Z7517,(R u68 Z378 68)⟩,⟨(R u57 Z1248 57),(R (R Z4818 u14 14) u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u103 Z2064 103),Z5807,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u117 Z2788 117),Z6826,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u15 Z612 15),(R (R Z4034 u14 14) u78 78),(R Z7783 u46 46),(R u15 Z612 15)⟩,⟨Z1476,Z5137,Z1476,Z1476⟩,⟨Z2221,Z6082,Z2221,Z2221⟩,⟨(R u57 Z2955 57),Z6987,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z911,(R Z4354 u91 91),Z911,Z911⟩,⟨Z1680,(R Z5299 u114 114),Z1680,Z1680⟩,⟨(R Z2398 u78 78),Z6350,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3317,Z7176,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3388,Z7218,(R u1 Z16 1)⟩,⟨(R u4 Z973 4),Z4478,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1763 u114 114),(R Z5406 u114 114),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u103 Z2438 103),Z6458,(R u103 Z2438 103),(R u103 Z2438 103)⟩⟩,⟨⟨(R u65 Z208 65),Z3645,(R Z7407 u46 46),(R u65 Z208 65)⟩,⟨Z1146,(R (R (R Z4762 u14 14) u78 78) u114 114),Z1146,Z1146⟩,⟨Z1966,Z5675,Z1966,Z1966⟩,⟨(R u60 (R u52 Z2683 52) 60),Z6717,(R u60 (R u52 Z2683 52) 60),(R u60 (R u52 Z2683 52) 60)⟩⟩,⟨⟨(R Z462 u14 14),Z3876,(R Z7593 u46 46),(R Z462 u14 14)⟩,⟨Z1317,(R (R Z4863 u14 14) u78 78),Z1317,Z1317⟩,⟨(R u121 Z2121 121),Z5845,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2883 u64 64),(R Z6897 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u15 Z712 15),Z4158,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1531,Z5183,Z1531,Z1531⟩,⟨(R u60 Z2254 60),Z6186,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 (R u52 Z3061 52) 60),Z7042,(R u60 (R u52 Z3061 52) 60),(R u60 (R u52 Z3061 52) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3472,Z7248,(R u65 Z34 65)⟩,⟨Z1023,Z4586,Z1023,Z1023⟩,⟨(R u4 Z1822 4),(R Z5476 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2484,(R Z6518 u46 46),Z2484,Z2484⟩⟩,⟨⟨(R Z275 u78 78),Z3719,(R Z7449 u46 46),(R Z275 u78 78)⟩,⟨Z1177,(R (R Z4782 u14 14) u78 78),Z1177,Z1177⟩,⟨(R u103 Z2011 103),Z5759,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 Z2738 117),Z6759,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z3986 u14 14) u78 78),Z7655,(R (R Z540 u79 79) u91 91)⟩,⟨Z1346,(R (R Z4882 u14 14) u78 78),Z1346,Z1346⟩,⟨Z2169,Z5962,Z2169,Z2169⟩,⟨(R u57 Z2927 57),Z6919,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u15 Z731 15),Z4238,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1571,(R Z5217 u91 91),Z1571,Z1571⟩,⟨Z2313,Z6246,Z2313,Z2313⟩,⟨(R Z3183 u46 46),Z7086,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3547,(R Z7279 u46 46),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1076,Z4630,Z1076,Z1076⟩,⟨(R Z1865 u116 116),Z5530,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2502,Z6590,Z2502,Z2502⟩⟩,⟨⟨(R u4 Z346 4),Z3759,Z7476,(R u4 Z346 4)⟩,⟨(R u96 Z1219 96),(R (R (R Z4803 u14 14) u78 78) u91 91),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2045,Z5789,Z2045,Z2045⟩,⟨(R u53 Z2755 53),Z6790,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4016 u14 14) u78 78),(R Z7723 u46 46),(R u68 Z577 68)⟩,⟨(R u96 Z1431 96),Z5066,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2194,Z6034,Z2194,Z2194⟩,⟨(R u121 Z2943 121),Z6954,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z864,(R Z4314 u91 91),Z864,Z864⟩,⟨(R u96 Z1644 96),(R Z5279 u114 114),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2347,Z6306,Z2347,Z2347⟩,⟨(R u128 Z3245 128),Z7122,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3595,Z7344,(R u68 Z166 68)⟩,⟨Z1118,(R Z4692 u114 114),Z1118,Z1118⟩,⟨Z1928,Z5568,Z1928,Z1928⟩,⟨Z2656,Z6654,Z2656,Z2656⟩⟩,⟨⟨(R u1 Z392 1),Z3833,Z7526,(R u1 Z392 1)⟩,⟨(R u121 Z1271 121),(R (R Z4822 u14 14) u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2072,Z5816,Z2072,Z2072⟩,⟨(R u53 Z2808 53),Z6839,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z618,(R (R Z4042 u14 14) u78 78),(R Z7791 u46 46),Z618⟩,⟨Z1485,Z5153,Z1485,Z1485⟩,⟨Z2225,Z6110,Z2225,Z2225⟩,⟨(R u121 Z2982 121),(R Z6997 u46 46),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z916 u114 114),Z4374,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u65 Z1700 65),Z5308,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2402,Z6370,Z2402,Z2402⟩,⟨Z3331,Z7182,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3417,Z7229,(R u65 Z22 65)⟩,⟨(R u4 Z982 4),Z4494,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1787 u39 39),(R Z5421 u91 91),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2450 u79 79),Z6474,(R Z2450 u79 79),(R Z2450 u79 79)⟩⟩,⟨⟨(R u65 Z218 65),Z3675,Z7428,(R u65 Z218 65)⟩,⟨Z1155,(R (R Z4767 u14 14) u78 78),Z1155,Z1155⟩,⟨Z1971,(R Z5693 u114 114),Z1971,Z1971⟩,⟨(R u53 Z2722 53),Z6725,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z470,Z3880,Z7602,Z470⟩,⟨Z1330,(R (R Z4868 u14 14) u78 78),Z1330,Z1330⟩,⟨(R u121 Z2128 121),(R Z5853 u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u128 Z2900 128),Z6904,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u15 Z716 15),Z4182,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u96 Z1539 96),Z5189,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2269,Z6210,Z2269,Z2269⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7050,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3491,(R Z7253 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1041 53),(R Z4598 u114 114),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1831 4),(R Z5486 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2489,Z6546,Z2489,Z2489⟩⟩,⟨⟨(R Z280 u78 78),Z3727,Z7455,(R Z280 u78 78)⟩,⟨Z1181,(R (R Z4787 u14 14) u78 78),Z1181,Z1181⟩,⟨(R u103 Z2018 103),Z5767,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u117 Z2742 117),Z6770,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z546,(R (R (R Z3990 u14 14) u78 78) u91 91),Z7661,Z546⟩,⟨Z1353,(R (R Z4887 u14 14) u78 78),Z1353,Z1353⟩,⟨Z2176,Z5978,Z2176,Z2176⟩,⟨(R u121 Z2931 121),(R Z6928 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4258,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u96 Z1583 96),Z5228,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R Z2320 u46 46),Z6262,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u128 Z3198 128),(R Z7091 u46 46),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3566,(R Z7287 u46 46),(R u4 Z153 4)⟩,⟨Z1093,(R Z4652 u114 114),Z1093,Z1093⟩,⟨(R u53 Z1888 53),Z5549,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6608,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u4 Z353 4),Z3778,Z7501,(R u4 Z353 4)⟩,⟨Z1224,(R (R (R (R Z4807 u14 14) u78 78) u91 91) u114 114),Z1224,Z1224⟩,⟨(R Z2053 u39 39),Z5795,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u53 Z2759 53),Z6799,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4023 u14 14) u78 78),Z7736,(R u68 Z586 68)⟩,⟨Z1450,Z5079,Z1450,Z1450⟩,⟨Z2210,Z6050,Z2210,Z2210⟩,⟨(R u60 (R u57 Z2947 57) 60),Z6971,(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨Z885,(R Z4334 u91 91),Z885,Z885⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z5286 u114 114),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2380,Z6318,Z2380,Z2380⟩,⟨(R u128 (R u96 Z3294 96) 128),Z7131,(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3613,Z7364,(R u68 Z170 68)⟩,⟨Z1123,Z4705,Z1123,Z1123⟩,⟨(R Z1948 u46 46),(R Z5576 u114 114),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2663 u116 116),Z6662,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u65 Z418 65),Z3841,(R Z7535 u46 46),(R u65 Z418 65)⟩,⟨Z1288,(R (R Z4840 u14 14) u78 78),Z1288,Z1288⟩,⟨Z2083,Z5822,Z2083,Z2083⟩,⟨(R u53 Z2821 53),Z6857,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4046 u14 14) u78 78),(R Z7812 u46 46),(R (R Z646 u78 78) u79 79)⟩,⟨Z1497,Z5158,Z1497,Z1497⟩,⟨Z2234,Z6126,Z2234,Z2234⟩,⟨(R u60 (R u57 Z3002 57) 60),Z7004,(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨Z935,Z4385,Z935,Z935⟩,⟨Z1720,Z5378,Z1720,Z1720⟩,⟨(R u15 Z2408 15),Z6382,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3352,Z7191,Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3373,Z7197,(R u1 Z9 1)⟩,⟨Z956,(R Z4398 u114 114),Z956,Z956⟩,⟨Z1736,Z5390,Z1736,Z1736⟩,⟨(R u15 Z2420 15),Z6418,(R u15 Z2420 15),(R u15 Z2420 15)⟩⟩,⟨⟨Z175,Z3633,Z7385,Z175⟩,⟨Z1128,(R (R (R Z4753 u14 14) u78 78) u91 91),Z1128,Z1128⟩,⟨Z1955,Z5586,Z1955,Z1955⟩,⟨(R u52 Z2670 52),Z6678,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨(R u65 Z428 65),Z3861,(R Z7561 u46 46),(R u65 Z428 65)⟩,⟨Z1302,(R (R Z4845 u14 14) u78 78),Z1302,Z1302⟩,⟨(R u57 Z2097 57),Z5831,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z6878 u46 46),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R Z651 u79 79),Z4127,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1507,Z5165,Z1507,Z1507⟩,⟨Z2239,Z6148,Z2239,Z2239⟩,⟨(R u57 Z3014 57),Z7022,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3430,Z7235,(R u65 Z27 65)⟩,⟨(R u52 (R u4 Z990 4) 52),Z4509,(R u52 (R u4 Z990 4) 52),(R u52 (R u4 Z990 4) 52)⟩,⟨Z1799,(R Z5429 u91 91),Z1799,Z1799⟩,⟨Z2472,Z6500,Z2472,Z2472⟩⟩,⟨⟨(R Z249 u14 14),Z3696,Z7435,(R Z249 u14 14)⟩,⟨Z1163,(R (R Z4774 u14 14) u78 78),Z1163,Z1163⟩,⟨Z1976,Z5703,Z1976,Z1976⟩,⟨(R u53 Z2728 53),Z6748,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z491 u78 78),Z3885,Z7634,(R Z491 u78 78)⟩,⟨Z1337,(R (R Z4874 u14 14) u78 78),Z1337,Z1337⟩,⟨(R Z2157 u46 46),Z5864,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2916 57),Z6909,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u15 Z721 15),Z4214,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1564,(R Z5208 u91 91),Z1564,Z1564⟩,⟨Z2290,(R Z6220 u46 46),Z2290,Z2290⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7071,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3505,Z7260,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1059 117),Z4614,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u52 (R u4 Z1838 4) 52),(R Z5502 u91 91),(R u52 (R u4 Z1838 4) 52),(R u52 (R u4 Z1838 4) 52)⟩,⟨(R u128 Z2494 128),Z6570,(R u128 Z2494 128),(R u128 Z2494 128)⟩⟩,⟨⟨(R Z328 u79 79),Z3735,Z7462,(R Z328 u79 79)⟩,⟨Z1205,(R (R (R Z4793 u14 14) u78 78) u114 114),Z1205,Z1205⟩,⟨(R u103 Z2026 103),Z5773,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 Z2748 117),Z6781,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z3995 u14 14) u78 78),Z7689,(R u4 Z557 4)⟩,⟨Z1367,(R (R (R Z4893 u14 14) u78 78) u114 114),Z1367,Z1367⟩,⟨Z2184,Z5998,Z2184,Z2184⟩,⟨(R u121 Z2936 121),Z6937,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z833,Z4282,Z833,Z833⟩,⟨(R u128 (R u96 Z1636 96) 128),(R Z5252 u114 114),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨Z2330,(R Z6278 u46 46),Z2330,Z2330⟩,⟨(R Z3233 u64 64),Z7108,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3581,Z7302,(R u4 Z158 4)⟩,⟨Z1105,Z4668,Z1105,Z1105⟩,⟨(R u117 Z1907 117),Z5557,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u52 Z2576 52),Z6630,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨(R u68 Z371 68),Z3801,Z7513,(R u68 Z371 68)⟩,⟨(R u57 Z1239 57),(R (R Z4814 u14 14) u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u103 Z2060 103),(R Z5802 u114 114),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u117 Z2782 117),Z6821,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z595,(R (R Z4031 u14 14) u78 78),(R Z7759 u46 46),Z595⟩,⟨Z1472,(R Z5101 u91 91),Z1472,Z1472⟩,⟨Z2216,Z6070,Z2216,Z2216⟩,⟨(R u57 Z2952 57),Z6979,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z892,(R (R Z4346 u91 91) u114 114),Z892,Z892⟩,⟨(R u96 Z1653 96),Z5296,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2395,(R Z6334 u46 46),Z2395,Z2395⟩,⟨(R u128 (R u96 Z3306 96) 128),(R Z7163 u46 46),(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3380,Z7205,(R u1 Z13 1)⟩,⟨(R Z968 u91 91),Z4414,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1760,Z5398,Z1760,Z1760⟩,⟨(R u103 Z2432 103),(R Z6434 u46 46),(R u103 Z2432 103),(R u103 Z2432 103)⟩⟩,⟨⟨(R u65 Z202 65),Z3641,Z7400,(R u65 Z202 65)⟩,⟨Z1135,(R (R Z4759 u14 14) u78 78),Z1135,Z1135⟩,⟨Z1963,Z5670,Z1963,Z1963⟩,⟨(R u60 (R u52 Z2677 52) 60),Z6714,(R u60 (R u52 Z2677 52) 60),(R u60 (R u52 Z2677 52) 60)⟩⟩,⟨⟨Z440,Z3873,Z7579,Z440⟩,⟨Z1312,(R (R Z4860 u14 14) u78 78),Z1312,Z1312⟩,⟨(R u121 Z2115 121),(R Z5839 u114 114),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z6888,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u15 Z709 15),Z4150,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u96 Z1527 96),Z5174,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2243,Z6170,Z2243,Z2243⟩,⟨(R u121 Z3039 121),(R Z7031 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3469,Z7243,(R u65 Z31 65)⟩,⟨(R u68 Z1008 68),Z4574,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u103 Z1808 103),(R Z5453 u91 91),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2479 u64 64),Z6510,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨Z257,Z3713,(R Z7440 u46 46),Z257⟩,⟨Z1172,(R (R (R Z4778 u14 14) u78 78) u114 114),Z1172,Z1172⟩,⟨(R u103 Z2008 103),Z5754,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u53 Z2735 53),Z6753,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u15 Z512 15),(R (R Z3982 u14 14) u78 78),Z7643,(R u15 Z512 15)⟩,⟨Z1342,(R (R Z4878 u14 14) u78 78),Z1342,Z1342⟩,⟨Z2163,Z5923,Z2163,Z2163⟩,⟨(R u57 Z2921 57),(R Z6913 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u15 Z725 15),(R Z4230 u114 114),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1568,(R Z5214 u91 91),Z1568,Z1568⟩,⟨(R Z2294 u124 124),Z6236,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R Z3180 u64 64),Z7079,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3534,Z7269,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1067 117),(R Z4626 u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1857 68),Z5523,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2498,Z6582,Z2498,Z2498⟩⟩,⟨⟨(R u4 Z340 4),Z3741,Z7468,(R u4 Z340 4)⟩,⟨Z1212,(R (R Z4798 u14 14) u78 78),Z1212,Z1212⟩,⟨Z2030,Z5784,Z2030,Z2030⟩,⟨(R u117 Z2752 117),Z6786,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4010 u14 14) u78 78),Z7706,(R u4 Z564 4)⟩,⟨(R u60 Z1404 60),(R (R Z4899 u14 14) u78 78),(R u60 Z1404 60),(R u60 Z1404 60)⟩,⟨Z2188,(R Z6014 u46 46),Z2188,Z2188⟩,⟨(R u121 Z2940 121),(R Z6942 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z849 65),Z4298,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z5273,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2344,Z6298,Z2344,Z2344⟩,⟨(R u128 Z3242 128),(R Z7114 u46 46),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3591,Z7323,(R u68 Z163 68)⟩,⟨Z1114,(R Z4680 u114 114),Z1114,Z1114⟩,⟨(R u117 Z1914 117),Z5564,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u52 Z2622 52),Z6642,(R u52 Z2622 52),(R u52 Z2622 52)⟩⟩,⟨⟨(R u68 Z379 68),Z3826,(R Z7518 u46 46),(R u68 Z379 68)⟩,⟨(R u57 Z1254 57),(R (R Z4819 u14 14) u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u103 Z2066 103),Z5810,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u117 Z2789 117),Z6831,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u15 Z613 15),(R (R Z4035 u14 14) u78 78),Z7784,(R u15 Z613 15)⟩,⟨Z1479,Z5148,Z1479,Z1479⟩,⟨Z2222,(R Z6086 u46 46),Z2222,Z2222⟩,⟨(R u57 Z2956 57),(R Z6988 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z913 u114 114),(R Z4362 u91 91),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u65 Z1689 65),(R Z5302 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2399 u78 78),Z6354,(R Z2399 u78 78),(R Z2399 u78 78)⟩,⟨Z3319,Z7177,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3412,(R Z7223 u46 46),(R u1 Z18 1)⟩,⟨(R u4 Z976 4),Z4482,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1764 u114 114),Z5410,(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2439,Z6462,Z2439,Z2439⟩⟩,⟨⟨(R u65 Z212 65),Z3649,Z7412,(R u65 Z212 65)⟩,⟨Z1151,(R (R Z4763 u14 14) u78 78),Z1151,Z1151⟩,⟨Z1967,Z5682,Z1967,Z1967⟩,⟨(R u60 (R u52 Z2684 52) 60),Z6719,(R u60 (R u52 Z2684 52) 60),(R u60 (R u52 Z2684 52) 60)⟩⟩,⟨⟨Z464,Z3877,Z7594,Z464⟩,⟨Z1319,(R (R Z4864 u14 14) u78 78),Z1319,Z1319⟩,⟨(R u121 Z2123 121),Z5848,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u128 Z2893 128),Z6898,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4166 u114 114),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1533,Z5185,Z1533,Z1533⟩,⟨(R u60 Z2258 60),Z6190,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u60 (R u52 Z3072 52) 60),Z7044,(R u60 (R u52 Z3072 52) 60),(R u60 (R u52 Z3072 52) 60)⟩⟩⟩,⟨⟨⟨Z35,Z3477,Z7249,Z35⟩,⟨(R u53 Z1027 53),Z4587,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1825 4),(R Z5477 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2485,Z6522,Z2485,Z2485⟩⟩,⟨⟨(R Z276 u78 78),Z3722,Z7450,(R Z276 u78 78)⟩,⟨Z1178,(R (R Z4783 u14 14) u78 78),Z1178,Z1178⟩,⟨(R u103 Z2012 103),Z5760,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2739 117),(R Z6760 u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z3987 u14 14) u78 78),(R Z7656 u46 46),(R Z543 u91 91)⟩,⟨Z1347,(R (R (R Z4883 u14 14) u78 78) u114 114),Z1347,Z1347⟩,⟨Z2173,Z5966,Z2173,Z2173⟩,⟨(R u57 Z2928 57),Z6920,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z758,Z4246,Z758,Z758⟩,⟨(R u15 Z1572 15),(R Z5218 u91 91),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R Z2316 u46 46),Z6250,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R (R Z3184 u46 46) u64 64),Z7087,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3548,Z7280,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1087,Z4634,Z1087,Z1087⟩,⟨Z1871,Z5531,Z1871,Z1871⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6592,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u4 Z347 4),Z3762,(R Z7479 u46 46),(R u4 Z347 4)⟩,⟨Z1221,(R (R (R Z4804 u14 14) u78 78) u91 91),Z1221,Z1221⟩,⟨Z2046,(R Z5790 u114 114),Z2046,Z2046⟩,⟨(R u53 Z2756 53),Z6795,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4020 u14 14) u78 78),(R Z7727 u46 46),(R u68 Z580 68)⟩,⟨(R u96 Z1432 96),Z5071,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2196,Z6038,Z2196,Z2196⟩,⟨(R u121 Z2944 121),Z6956,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z873,(R Z4316 u91 91),Z873,Z873⟩,⟨(R u128 (R u96 Z1645 96) 128),Z5281,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2375,Z6310,Z2375,Z2375⟩,⟨(R u128 Z3246 128),(R Z7124 u46 46),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3596,Z7353,(R u68 Z167 68)⟩,⟨Z1119,Z4694,Z1119,Z1119⟩,⟨Z1931,Z5570,Z1931,Z1931⟩,⟨(R Z2660 u116 116),Z6656,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u1 Z395 1),Z3835,(R Z7527 u46 46),(R u1 Z395 1)⟩,⟨(R u121 Z1279 121),(R (R Z4824 u14 14) u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2073,(R Z5817 u114 114),Z2073,Z2073⟩,⟨(R u53 Z2810 53),Z6845,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z619,(R (R Z4043 u14 14) u78 78),Z7803,Z619⟩,⟨Z1487,Z5155,Z1487,Z1487⟩,⟨Z2228,Z6114,Z2228,Z2228⟩,⟨Z2999,Z6998,Z2999,Z2999⟩⟩,⟨⟨Z917,Z4375,Z917,Z917⟩,⟨Z1706,Z5309,Z1706,Z1706⟩,⟨Z2404,Z6374,Z2404,Z2404⟩,⟨Z3337,(R Z7184 u46 46),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3418,Z7230,(R u65 Z23 65)⟩,⟨(R u4 Z984 4),Z4496,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1788 u39 39),(R Z5422 u91 91),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2454,(R Z6478 u46 46),Z2454,Z2454⟩⟩,⟨⟨(R u65 Z219 65),Z3677,Z7429,(R u65 Z219 65)⟩,⟨Z1156,(R (R Z4768 u14 14) u78 78),Z1156,Z1156⟩,⟨Z1972,(R Z5694 u114 114),Z1972,Z1972⟩,⟨(R u53 Z2724 53),Z6728,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z476,Z3881,Z7620,Z476⟩,⟨Z1331,(R (R Z4869 u14 14) u78 78),Z1331,Z1331⟩,⟨Z2136,(R Z5855 u114 114),Z2136,Z2136⟩,⟨Z2901,Z6905,Z2901,Z2901⟩⟩,⟨⟨(R u15 Z717 15),Z4190,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u96 Z1541 96),Z5192,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2270,Z6212,Z2270,Z2270⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7053,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3493,Z7254,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1043 53),(R Z4599 u114 114),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1833 4),(R Z5493 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u128 Z2490 128),Z6550,(R u128 Z2490 128),(R u128 Z2490 128)⟩⟩,⟨⟨Z281,Z3729,Z7456,Z281⟩,⟨Z1182,(R (R Z4789 u14 14) u78 78),Z1182,Z1182⟩,⟨(R u103 Z2021 103),(R Z5768 u114 114),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 Z2743 117),(R Z6775 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R Z3991 u14 14) u78 78) u91 91),(R Z7674 u46 46),(R u4 Z548 4)⟩,⟨Z1358,(R (R Z4888 u14 14) u78 78),Z1358,Z1358⟩,⟨Z2177,Z5982,Z2177,Z2177⟩,⟨(R u121 Z2932 121),Z6929,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u96 Z804 96),Z4266,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u96 Z1588 96),(R Z5229 u114 114),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2321,Z6266,Z2321,Z2321⟩,⟨(R u128 Z3200 128),Z7095,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3568,Z7295,(R u4 Z154 4)⟩,⟨Z1098,Z4654,Z1098,Z1098⟩,⟨(R u53 Z1891 53),Z5550,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6610,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u68 Z361 68),Z3780,Z7502,(R u68 Z361 68)⟩,⟨(R u96 Z1226 96),(R (R (R Z4808 u14 14) u78 78) u91 91),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z2055 u39 39),Z5797,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u53 Z2760 53),Z6800,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4024 u14 14) u78 78),(R Z7737 u46 46),(R u68 Z587 68)⟩,⟨Z1453,Z5080,Z1453,Z1453⟩,⟨Z2212,Z6054,Z2212,Z2212⟩,⟨(R u60 (R u57 Z2948 57) 60),Z6972,(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨Z887,(R Z4338 u91 91),Z887,Z887⟩,⟨(R u96 Z1649 96),Z5287,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2382,Z6322,Z2382,Z2382⟩,⟨(R u128 (R u96 Z3299 96) 128),(R Z7133 u46 46),(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3620,Z7365,(R u68 Z171 68)⟩,⟨Z1124,Z4707,Z1124,Z1124⟩,⟨(R Z1949 u46 46),Z5579,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2665,Z6664,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z421 65),Z3854,Z7536,(R u65 Z421 65)⟩,⟨Z1291,(R (R Z4841 u14 14) u78 78),Z1291,Z1291⟩,⟨(R u57 Z2086 57),(R Z5823 u114 114),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2833 117),Z6858,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z4047 u14 14) u78 78),(R Z7833 u46 46),(R (R Z647 u78 78) u79 79)⟩,⟨Z1498,(R Z5159 u114 114),Z1498,Z1498⟩,⟨Z2235,Z6130,Z2235,Z2235⟩,⟨(R u60 (R u57 Z3003 57) 60),(R Z7005 u46 46),(R u60 (R u57 Z3003 57) 60),(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨Z938,Z4386,Z938,Z938⟩,⟨Z1726,Z5380,Z1726,Z1726⟩,⟨(R u15 Z2411 15),(R Z6386 u46 46),(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3353,Z7192,Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3375,(R Z7198 u46 46),(R u1 Z10 1)⟩,⟨(R Z964 u91 91),(R Z4399 u114 114),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1738,(R Z5391 u114 114),Z1738,Z1738⟩,⟨Z2428,Z6422,Z2428,Z2428⟩⟩,⟨⟨(R u1 Z176 1),Z3635,(R Z7388 u46 46),(R u1 Z176 1)⟩,⟨Z1129,(R (R Z4754 u14 14) u78 78),Z1129,Z1129⟩,⟨Z1959,Z5663,Z1959,Z1959⟩,⟨(R u60 (R u52 Z2671 52) 60),Z6680,(R u60 (R u52 Z2671 52) 60),(R u60 (R u52 Z2671 52) 60)⟩⟩,⟨⟨(R u65 Z430 65),Z3863,Z7567,(R u65 Z430 65)⟩,⟨Z1305,(R (R Z4847 u14 14) u78 78),Z1305,Z1305⟩,⟨(R u57 Z2100 57),Z5833,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2845 117),Z6884,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4130 u91 91),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1509,Z5170,Z1509,Z1509⟩,⟨Z2240,Z6150,Z2240,Z2240⟩,⟨(R u57 Z3015 57),(R Z7023 u46 46),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3462,Z7238,(R u65 Z28 65)⟩,⟨(R u68 Z999 68),Z4511,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u103 Z1802 103),(R Z5430 u91 91),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6501,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R Z250 u14 14),Z3707,Z7436,(R Z250 u14 14)⟩,⟨Z1164,(R (R Z4775 u14 14) u78 78),Z1164,Z1164⟩,⟨(R u103 Z2004 103),Z5704,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u53 Z2729 53),Z6749,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z492 u78 78),Z3886,Z7635,(R Z492 u78 78)⟩,⟨Z1338,(R (R Z4875 u14 14) u78 78),Z1338,Z1338⟩,⟨(R Z2159 u46 46),Z5865,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2917 57),Z6910,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u15 Z722 15),Z4218,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u15 Z1565 15),(R Z5210 u91 91),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R Z2291 u124 124),Z6222,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7072,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3527,(R Z7261 u46 46),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1062 117),Z4615,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1848 68),(R Z5504 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2495,Z6574,Z2495,Z2495⟩⟩,⟨⟨Z334,Z3737,Z7463,Z334⟩,⟨(R Z1207 u32 32),(R (R Z4794 u14 14) u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u103 Z2027 103),(R Z5775 u114 114),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u117 Z2749 117),Z6782,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z3996 u14 14) u78 78),Z7691,(R u4 Z560 4)⟩,⟨Z1394,(R (R Z4894 u14 14) u78 78),Z1394,Z1394⟩,⟨Z2185,Z6002,Z2185,Z2185⟩,⟨(R u121 Z2937 121),Z6938,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4286,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 Z1637 96),Z5257,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2334,Z6282,Z2334,Z2334⟩,⟨(R Z3234 u64 64),Z7109,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3585,(R Z7303 u46 46),(R u68 Z160 68)⟩,⟨Z1108,(R Z4674 u114 114),Z1108,Z1108⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5558,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2585,Z6632,Z2585,Z2585⟩⟩,⟨⟨(R u68 Z372 68),Z3803,Z7514,(R u68 Z372 68)⟩,⟨(R u57 Z1242 57),(R (R Z4816 u14 14) u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u103 Z2061 103),(R Z5803 u114 114),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u117 Z2783 117),Z6823,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z599,(R (R Z4032 u14 14) u78 78),(R Z7763 u46 46),Z599⟩,⟨Z1473,Z5114,Z1473,Z1473⟩,⟨Z2217,Z6074,Z2217,Z2217⟩,⟨(R u57 Z2953 57),Z6983,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z895,(R (R Z4347 u91 91) u114 114),Z895,Z895⟩,⟨Z1659,Z5297,Z1659,Z1659⟩,⟨(R Z2396 u78 78),Z6338,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨(R u128 (R u96 Z3310 96) 128),(R Z7167 u46 46),(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3382,Z7209,(R u1 Z14 1)⟩,⟨(R Z969 u91 91),Z4416,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1761 u114 114),Z5399,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2433,Z6450,Z2433,Z2433⟩⟩,⟨⟨(R u65 Z206 65),Z3642,Z7401,(R u65 Z206 65)⟩,⟨Z1136,(R (R Z4760 u14 14) u78 78),Z1136,Z1136⟩,⟨Z1964,Z5671,Z1964,Z1964⟩,⟨(R u60 (R u52 Z2680 52) 60),Z6715,(R u60 (R u52 Z2680 52) 60),(R u60 (R u52 Z2680 52) 60)⟩⟩,⟨⟨Z456,Z3874,(R Z7584 u46 46),Z456⟩,⟨Z1313,(R (R Z4861 u14 14) u78 78),Z1313,Z1313⟩,⟨(R u121 Z2117 121),(R Z5841 u114 114),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2859,Z6889,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z710 15),Z4153,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u96 Z1528 96),Z5177,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u60 Z2245 60),Z6174,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R Z3050 u91 91) u124 124),Z7037,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3470,(R Z7244 u46 46),(R u65 Z32 65)⟩,⟨(R u68 Z1010 68),Z4582,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1815,(R Z5466 u91 91),Z1815,Z1815⟩,⟨Z2481,Z6514,Z2481,Z2481⟩⟩,⟨⟨Z264,Z3716,Z7441,Z264⟩,⟨Z1175,(R (R Z4779 u14 14) u78 78),Z1175,Z1175⟩,⟨(R u103 Z2009 103),(R Z5755 u114 114),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u53 Z2736 53),Z6755,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z517,(R (R Z3984 u14 14) u78 78),(R Z7648 u46 46),Z517⟩,⟨Z1343,(R (R Z4879 u14 14) u78 78),Z1343,Z1343⟩,⟨Z2164,Z5954,Z2164,Z2164⟩,⟨(R u57 Z2922 57),Z6914,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4232 u114 114),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u15 Z1569 15),(R Z5215 u91 91),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2295,Z6238,Z2295,Z2295⟩,⟨(R (R Z3181 u46 46) u64 64),Z7083,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3540,Z7273,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1069 117),(R Z4627 u114 114),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1859 68),Z5525,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u128 Z2499 128),Z6584,(R u128 Z2499 128),(R u128 Z2499 128)⟩⟩,⟨⟨(R u4 Z341 4),Z3756,Z7474,(R u4 Z341 4)⟩,⟨(R u96 Z1213 96),(R (R (R Z4799 u14 14) u78 78) u91 91),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2041,Z5785,Z2041,Z2041⟩,⟨Z2753,Z6787,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4012 u14 14) u78 78),(R Z7708 u46 46),(R u4 Z566 4)⟩,⟨(R u60 Z1410 60),(R (R Z4900 u14 14) u78 78),(R u60 Z1410 60),(R u60 Z1410 60)⟩,⟨Z2189,Z6018,Z2189,Z2189⟩,⟨(R u121 Z2941 121),Z6943,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z851 65),Z4306,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u128 (R u96 Z1642 96) 128),Z5277,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2345,Z6302,Z2345,Z2345⟩,⟨(R u128 Z3243 128),Z7119,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3593,Z7334,(R u68 Z164 68)⟩,⟨Z1115,(R Z4686 u114 114),Z1115,Z1115⟩,⟨(R u117 Z1917 117),Z5565,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u52 Z2623 52),Z6644,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨Z387,Z3829,Z7522,Z387⟩,⟨(R u121 Z1268 121),(R (R (R Z4820 u14 14) u78 78) u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2068,Z5812,Z2068,Z2068⟩,⟨(R Z2805 u114 114),Z6833,(R Z2805 u114 114),(R Z2805 u114 114)⟩⟩,⟨⟨(R u15 Z614 15),(R (R Z4036 u14 14) u78 78),(R Z7787 u46 46),(R u15 Z614 15)⟩,⟨Z1481,Z5150,Z1481,Z1481⟩,⟨Z2223,Z6090,Z2223,Z2223⟩,⟨(R u121 Z2978 121),Z6989,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z914 u114 114),(R Z4363 u91 91),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u65 Z1692 65),Z5303,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2400 u78 78),Z6358,(R Z2400 u78 78),(R Z2400 u78 78)⟩,⟨Z3321,Z7178,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3413,Z7224,(R u65 Z20 65)⟩,⟨(R u4 Z978 4),Z4483,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1765,Z5417,Z1765,Z1765⟩,⟨(R u103 Z2441 103),Z6466,(R u103 Z2441 103),(R u103 Z2441 103)⟩⟩,⟨⟨(R u65 Z213 65),Z3651,Z7423,(R u65 Z213 65)⟩,⟨Z1153,(R (R Z4764 u14 14) u78 78),Z1153,Z1153⟩,⟨Z1968,(R Z5687 u114 114),Z1968,Z1968⟩,⟨(R u52 Z2689 52),Z6721,(R u52 Z2689 52),(R u52 Z2689 52)⟩⟩,⟨⟨(R Z466 u14 14),Z3878,Z7600,(R Z466 u14 14)⟩,⟨Z1325,(R (R Z4866 u14 14) u78 78),Z1325,Z1325⟩,⟨(R u121 Z2125 121),Z5849,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u128 Z2894 128),Z6901,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u15 Z714 15),Z4170,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1535,Z5186,Z1535,Z1535⟩,⟨(R u60 Z2259 60),Z6202,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7047,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3488,Z7250,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1032 53),Z4594,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1827 4),(R (R Z5482 u91 91) u114 114),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u128 Z2486 128),Z6534,(R u128 Z2486 128),(R u128 Z2486 128)⟩⟩,⟨⟨Z277,Z3725,Z7453,Z277⟩,⟨Z1179,(R (R (R Z4784 u14 14) u78 78) u91 91),Z1179,Z1179⟩,⟨(R u103 Z2013 103),Z5763,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2740 117),Z6761,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R Z3988 u14 14) u78 78),Z7657,(R (R Z544 u79 79) u91 91)⟩,⟨Z1348,(R (R Z4884 u14 14) u78 78),Z1348,Z1348⟩,⟨Z2174,Z5970,Z2174,Z2174⟩,⟨(R u57 Z2929 57),Z6923,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u15 Z765 15),Z4250,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u15 Z1573 15),(R Z5221 u91 91),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R Z2318 u46 46),Z6258,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u128 Z3195 128),Z7089,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3550,(R Z7283 u46 46),(R u4 Z145 4)⟩,⟨Z1088,Z4642,Z1088,Z1088⟩,⟨(R u53 Z1877 53),Z5544,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6602,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u4 Z351 4),Z3763,Z7480,(R u4 Z351 4)⟩,⟨(R u96 Z1222 96),(R (R (R Z4805 u14 14) u78 78) u91 91),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2050,Z5792,Z2050,Z2050⟩,⟨(R u53 Z2757 53),Z6796,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4021 u14 14) u78 78),Z7733,(R u68 Z581 68)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5073 u91 91),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2198,Z6042,Z2198,Z2198⟩,⟨(R u121 Z2945 121),Z6961,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z879,(R Z4322 u91 91),Z879,Z879⟩,⟨(R u96 Z1646 96),Z5283,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2376,Z6314,Z2376,Z2376⟩,⟨(R u128 Z3247 128),Z7128,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3601,Z7359,(R u68 Z168 68)⟩,⟨Z1121,Z4702,Z1121,Z1121⟩,⟨Z1937,Z5571,Z1937,Z1937⟩,⟨(R Z2661 u116 116),(R Z6658 u46 46),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u1 Z404 1),Z3837,Z7528,(R u1 Z404 1)⟩,⟨(R u121 Z1280 121),(R (R Z4825 u14 14) u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2076,Z5819,Z2076,Z2076⟩,⟨(R u53 Z2817 53),(R Z6852 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z644,(R (R Z4044 u14 14) u78 78),(R Z7804 u46 46),Z644⟩,⟨Z1495,Z5156,Z1495,Z1495⟩,⟨Z2230,Z6118,Z2230,Z2230⟩,⟨(R u60 (R u57 Z3000 57) 60),Z7001,(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨Z922,Z4376,Z922,Z922⟩,⟨Z1712,Z5336,Z1712,Z1712⟩,⟨(R u15 Z2405 15),Z6378,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3341,Z7185,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3420,Z7232,(R u65 Z24 65)⟩,⟨(R u52 (R u4 Z986 4) 52),Z4498,(R u52 (R u4 Z986 4) 52),(R u52 (R u4 Z986 4) 52)⟩,⟨Z1789,(R Z5423 u91 91),Z1789,Z1789⟩,⟨Z2459,Z6482,Z2459,Z2459⟩⟩,⟨⟨Z225,Z3690,(R Z7430 u46 46),Z225⟩,⟨Z1158,(R (R (R Z4769 u14 14) u78 78) u91 91),Z1158,Z1158⟩,⟨Z1973,(R Z5696 u114 114),Z1973,Z1973⟩,⟨(R u53 Z2725 53),Z6736,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z482,Z3882,(R Z7623 u46 46),Z482⟩,⟨Z1332,(R (R (R Z4870 u14 14) u78 78) u114 114),Z1332,Z1332⟩,⟨Z2138,(R Z5856 u114 114),Z2138,Z2138⟩,⟨(R u128 Z2905 128),Z6906,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u15 Z718 15),(R Z4194 u91 91),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1544,Z5201,Z1544,Z1544⟩,⟨Z2272,Z6214,Z2272,Z2272⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7065,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3495,Z7257,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1053 117),Z4602,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u52 (R u4 Z1834 4) 52),(R (R Z5494 u91 91) u114 114),(R u52 (R u4 Z1834 4) 52),(R u52 (R u4 Z1834 4) 52)⟩,⟨Z2491,(R Z6553 u46 46),Z2491,Z2491⟩⟩,⟨⟨(R u15 Z289 15),Z3730,(R Z7457 u46 46),(R u15 Z289 15)⟩,⟨Z1186,(R (R Z4790 u14 14) u78 78),Z1186,Z1186⟩,⟨(R u103 Z2023 103),Z5769,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 Z2744 117),Z6776,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R Z3992 u14 14) u78 78) u91 91),(R Z7678 u46 46),(R u4 Z551 4)⟩,⟨Z1359,(R (R (R Z4889 u14 14) u78 78) u114 114),Z1359,Z1359⟩,⟨Z2180,Z5986,Z2180,Z2180⟩,⟨(R u121 Z2933 121),Z6934,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4274,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1594,Z5231,Z1594,Z1594⟩,⟨Z2322,Z6270,Z2322,Z2322⟩,⟨Z3209,Z7098,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3574,Z7297,(R u4 Z155 4)⟩,⟨Z1099,Z4656,Z1099,Z1099⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5551,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6614 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u68 Z365 68),Z3782,Z7507,(R u68 Z365 68)⟩,⟨(R u96 Z1228 96),(R (R (R Z4809 u14 14) u78 78) u91 91),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2056,Z5798,Z2056,Z2056⟩,⟨(R u53 Z2761 53),Z6801,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4026 u14 14) u78 78) u114 114),Z7738,(R u68 Z589 68)⟩,⟨Z1469,Z5081,Z1469,Z1469⟩,⟨Z2213,Z6058,Z2213,Z2213⟩,⟨(R u60 (R u57 Z2949 57) 60),Z6973,(R u60 (R u57 Z2949 57) 60),(R u60 (R u57 Z2949 57) 60)⟩⟩,⟨⟨Z888,(R Z4342 u91 91),Z888,Z888⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5288,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2385,Z6326,Z2385,Z2385⟩,⟨(R u128 (R u96 Z3300 96) 128),Z7139,(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3621,(R Z7366 u46 46),(R u68 Z172 68)⟩,⟨Z1125,Z4714,Z1125,Z1125⟩,⟨(R Z1950 u46 46),Z5580,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u52 Z2667 52),(R Z6673 u46 46),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u65 Z422 65),Z3858,Z7540,(R u65 Z422 65)⟩,⟨Z1294,(R (R Z4842 u14 14) u78 78),Z1294,Z1294⟩,⟨(R u57 Z2089 57),(R Z5824 u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z6865 u46 46),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R Z4048 u14 14) u78 78),(R Z7837 u46 46),(R (R Z648 u78 78) u79 79)⟩,⟨Z1499,Z5161,Z1499,Z1499⟩,⟨Z2236,Z6138,Z2236,Z2236⟩,⟨(R u57 Z3010 57),Z7006,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z940,Z4390,Z940,Z940⟩,⟨Z1729,Z5383,Z1729,Z1729⟩,⟨Z2413,Z6390,Z2413,Z2413⟩,⟨Z3355,Z7193,Z3355,Z3355⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36352 ok36352)
