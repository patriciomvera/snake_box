import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s40948 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 16577781943) (lf 140750106034196) (lf 90117)) (node (lf 999903581619568782) (lf 11543830572) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 139100906021045) (lf 1144013269855305780) (lf 139100906021045) (lf 139100906021045)) (node (lf 9224362949183415074970) (lf 1022401787740766228) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 1646745) (lf 3293449) (lf 8191183119025716002848) (lf 1646745)) (node (lf 7046766629) (lf 1144026464598868044) (lf 7046766629) (lf 7046766629)) (node (lf 98531217821732469624815622) (lf 927843785873408058) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003074085041039229124) (lf 1022413883442593828) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 7674638256168252850316) (lf 3359035) (lf 7674674293757002055728) (lf 7674638256168252850316)) (node (lf 16040468623) (lf 1144039658604183652) (lf 16040468623) (lf 16040468623)) (node (lf 112713566560397) (lf 139651802185806) (lf 112713566560397) (lf 112713566560397)) (node (lf 109412288176133264657432618) (lf 127555966140515) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1270064574753816586) (lf 3424613) (lf 140751985410136) (lf 1270064574753816586)) (node (lf 9002857885867424645268) (lf 9372026947921477763116) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 132505178579145) (lf 139646433427542) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057856721) (lf 140750105968652) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 1335431) (lf 68727329366109) (lf 7674593214670058078230) (lf 1335431)) (node (lf 11476983971) (lf 12080701492) (lf 11476983971) (lf 11476983971)) (node (lf 12819325111) (lf 9298077847537477845046) (lf 12819325111) (lf 12819325111)) (node (lf 8523604059) (lf 140754333892628) (lf 8523604059) (lf 8523604059))) (node (node (lf 13624270987) (lf 3227925) (lf 7674737335355692335136) (lf 13624270987)) (node (lf 3959775267) (lf 1106006) (lf 3959775267) (lf 3959775267)) (node (lf 7047028805) (lf 1144016568389910586) (lf 7047028805) (lf 7047028805)) (node (lf 131407143297191) (lf 1022421580158320678) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14161207443) (lf 3195205) (lf 8117504237917893689392) (lf 14161207443)) (node (lf 7583703057) (lf 7527082324569524437036) (lf 7583703057) (lf 7583703057)) (node (lf 61028331806791) (lf 9371981930616901648462) (lf 61028331806791) (lf 61028331806791)) (node (lf 7584194637) (lf 1022438074846249028) (lf 7584194637) (lf 7584194637))) (node (node (lf 10805797013) (lf 3285391) (lf 8191345265104976052286) (lf 10805797013)) (node (lf 105015777091735) (lf 102266661453876) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232775721043) (lf 1135032458745413732) (lf 52232775721043) (lf 52232775721043)) (node (lf 958563) (lf 7674566188674247294990) (lf 958563) (lf 958563)))) (node (node (node (lf 1351813) (lf 14093884496544902529086) (lf 8191291199919214952470) (lf 1351813)) (node (lf 99517413531813) (lf 12214919222) (lf 99517413531813) (lf 99517413531813)) (node (lf 1441185969377509408) (lf 139650191573046) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 6376071249) (lf 140752723296278) (lf 6376071249) (lf 6376071249))) (node (node (lf 7527046280383705464964) (lf 3178789) (lf 7674638258362913259556) (lf 7527046280383705464964)) (node (lf 59926403915789) (lf 16107233392) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302231115) (lf 9298086866831360507980) (lf 5302231115) (lf 5302231115)) (node (lf 66527500738601) (lf 1022438073504071728) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10256777027746147745798) (lf 3408207) (lf 7674701319752812838968) (lf 10256777027746147745798)) (node (lf 12282405043) (lf 837764094462738476) (lf 12282405043) (lf 12282405043)) (node (lf 131405666967695) (lf 14630715482) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980484301) (lf 140752723771472) (lf 16980484301) (lf 16980484301))) (node (node (lf 12684796045) (lf 3424633) (lf 8560262136579375169606) (lf 12684796045)) (node (lf 3825655861) (lf 8486430114392524308532) (lf 3825655861) (lf 3825655861)) (node (lf 5973401625) (lf 124807187365900) (lf 5973401625) (lf 5973401625)) (node (lf 2023635) (lf 1153025967741452302) (lf 2023635) (lf 2023635)))) (node (node (node (lf 598033) (lf 141304291885296) (lf 1153042461221421082) (lf 598033)) (node (lf 10847144912192639614982) (lf 102263642062906) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 11953940561512800755716) (lf 1035927977907241014) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1876195) (lf 1022408385615937568) (lf 1876195) (lf 1876195))) (node (node (lf 2214731789) (lf 3522861) (lf 1153040262869221412) (lf 2214731789)) (node (lf 130304812884133) (lf 131950321729622) (lf 130304812884133) (lf 130304812884133)) (node (lf 14698504331) (lf 8486529206778466173004) (lf 14698504331) (lf 14698504331)) (node (lf 8855486620552901755048) (lf 140752723574840) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5973155865) (lf 3359067) (lf 1153042463234687032) (lf 5973155865)) (node (lf 101716973740181) (lf 126455380754476) (lf 101716973740181) (lf 101716973740181)) (node (lf 62127843434573) (lf 17046683768) (lf 62127843434573) (lf 62127843434573)) (node (lf 1958119) (lf 6789041407241773760524) (lf 1958119) (lf 1958119))) (node (node (lf 12819112079) (lf 3408255) (lf 1153042465382170712) (lf 12819112079)) (node (lf 101716906541208) (lf 8486484157588052852788) (lf 101716906541208) (lf 101716906541208)) (node (lf 51133398212635) (lf 1022408384407977998) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980549861) (lf 7969669061156398088212) (lf 16980549861) (lf 16980549861))))) (node (node (node (node (lf 548871) (lf 13872496543863466033208) (lf 8191246162823429537812) (lf 548871)) (node (lf 270361) (lf 94566926450732) (lf 270361) (lf 270361)) (node (lf 12685058221) (lf 102266795671606) (lf 12685058221) (lf 12685058221)) (node (lf 8389369947) (lf 1022413882368851988) (lf 8389369947) (lf 8389369947))) (node (node (lf 1006739467) (lf 3244301) (lf 936852087324147744) (lf 1006739467)) (node (lf 11342766245) (lf 13825531982) (lf 11342766245) (lf 11342766245)) (node (lf 927851487757353094) (lf 119859250413626) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 9003074083391570215076) (lf 1022421580024102948) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 3422724115) (lf 3506491) (lf 1153022671488221232) (lf 3422724115)) (node (lf 16040583311) (lf 126452897874022) (lf 16040583311) (lf 16040583311)) (node (lf 130306960662733) (lf 1080977167783477326) (lf 130306960662733) (lf 130306960662733)) (node (lf 1941675) (lf 17181925564) (lf 1941675) (lf 1941675))) (node (node (lf 1269899) (lf 3408231) (lf 140752388063326) (lf 1269899)) (node (lf 34638441930775) (lf 6863008549512073887796) (lf 34638441930775) (lf 34638441930775)) (node (lf 1080978823360118928) (lf 1026940569861783642) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 132507057660081) (lf 1153029266142167052) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 1597579) (lf 1711436586065690716) (lf 846777895082197014) (lf 1597579)) (node (lf 29139809902627) (lf 1080962875676033076) (lf 29139809902627) (lf 29139809902627)) (node (lf 17114325179) (lf 8043708257722201391158) (lf 17114325179) (lf 17114325179)) (node (lf 52232909938767) (lf 1022408384944848918) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 1155085) (lf 3162391) (lf 1153030366995988512) (lf 1155085)) (node (lf 11611234467) (lf 14630838362) (lf 11611234467) (lf 11611234467)) (node (lf 13490512069) (lf 9371927876426256826426) (lf 13490512069) (lf 13490512069)) (node (lf 8781695141208057757862) (lf 1022435873809694758) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1220629) (lf 3342661) (lf 1153040263674527792) (lf 1220629)) (node (lf 16174686381) (lf 9371756731943835041836) (lf 16174686381) (lf 16174686381)) (node (lf 100949364644900102929465414) (lf 1144027563506466894) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7315693613) (lf 1022431477910601798) (lf 7315693613) (lf 7315693613))) (node (node (lf 10403094669) (lf 3457393) (lf 1153030369411907652) (lf 10403094669)) (node (lf 135802102669463) (lf 9297996781644673400884) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106488855) (lf 9372081028500401651824) (lf 48934106488855) (lf 48934106488855)) (node (lf 974931) (lf 8191102044336818536462) (lf 974931) (lf 974931)))) (node (node (node (lf 188423) (lf 141304358953199) (lf 1153042460952985622) (lf 188423)) (node (lf 6641602578041397330052) (lf 1035927978913873974) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97322144410151951708749891) (lf 100063611895862) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 6241853473) (lf 1022413882771505178) (lf 6241853473) (lf 6241853473))) (node (node (lf 1216014781417381894) (lf 3309861) (lf 846777896021721124) (lf 1216014781417381894)) (node (lf 11068532859376786243596) (lf 16912449541) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5302214723) (lf 126457528238156) (lf 5302214723) (lf 5302214723)) (node (lf 108807751456828358694338600) (lf 140754334122032) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 12282159251) (lf 3178833) (lf 1153025970560024632) (lf 12282159251)) (node (lf 12550856883) (lf 7600977387255553949740) (lf 12550856883) (lf 12550856883)) (node (lf 131406606491847) (lf 131956697071716) (lf 131406606491847) (lf 131406606491847)) (node (lf 7584211047) (lf 1022439175700070488) (lf 7584211047) (lf 7584211047))) (node (node (lf 846764701211852940) (lf 3539321) (lf 8560289158177139441734) (lf 846764701211852940)) (node (lf 3825639449) (lf 12080300084) (lf 3825639449) (lf 3825639449)) (node (lf 8120901657) (lf 1022431474018287628) (lf 8120901657) (lf 8120901657)) (node (lf 2056371) (lf 7969930266636251168782) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1187975) (lf 3195139) (lf 7305658338692754096160) (lf 1187975)) (node (lf 127005875314855) (lf 927853682484691020) (lf 127005875314855) (lf 127005875314855)) (node (lf 918844288368394372) (lf 9372080996614564446262) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1876069) (lf 124807187529760) (lf 1876069) (lf 1876069))) (node (node (lf 5436088337) (lf 3309873) (lf 8560081975002093977638) (lf 5436088337)) (node (lf 8707655931444491223180) (lf 138547525812310) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 51132727140421) (lf 1035940072535146572) (lf 51132727140421) (lf 51132727140421)) (node (lf 909421) (lf 107764756799556) (lf 909421) (lf 909421))) (node (node (lf 14563877015) (lf 3490139) (lf 972881985733853246) (lf 14563877015)) (node (lf 103916265447573) (lf 139649520484396) (lf 103916265447573) (lf 103916265447573)) (node (lf 5436448841) (lf 1135026961187029078) (lf 5436448841) (lf 5436448841)) (node (lf 1974385) (lf 1153003977374351372) (lf 1974385) (lf 1974385))) (node (node (lf 12819062935) (lf 3539327) (lf 12819062935) (lf 12819062935)) (node (lf 11585104751532957909018) (lf 9371927873127721943092) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 104576584825608357357895706) (lf 124807187382286) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8523817079) (lf 7674566191972782178324) (lf 8523817079) (lf 8523817079))))) (node (node (node (node (lf 286739) (lf 1040507) (lf 1153035863748902932) (lf 286739)) (node (lf 1335331) (lf 1144008872412823596) (lf 1335331) (lf 1335331)) (node (lf 1135011022429913260) (lf 8855274924974350483510) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 139103053766861) (lf 1022424877485293588) (lf 139103053766861) (lf 139103053766861))) (node (node (lf 1812062219) (lf 3162383) (lf 140750106132512) (lf 1812062219)) (node (lf 11879653541) (lf 1035941173053407310) (lf 11879653541) (lf 11879653541)) (node (lf 1035941177349128326) (lf 12483231802) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 65427989127239) (lf 1022435873675477028) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 5570224147) (lf 3375425) (lf 140750106263600) (lf 5570224147)) (node (lf 1071961176731369614) (lf 1135039056553410672) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 8707854109071898132676) (lf 8412697195586731589710) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1859787) (lf 972881979761164350) (lf 1859787) (lf 1859787))) (node (node (lf 14698111123) (lf 3211625) (lf 1153030369009254462) (lf 14698111123)) (node (lf 93696104730989123407855638) (lf 819754093999734836) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6107619411) (lf 9298239996915272777818) (lf 6107619411) (lf 6107619411)) (node (lf 141303419117745) (lf 1153040261258608652) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 7158066364012550996100) (lf 141304224522429) (lf 140750106050582) (lf 7158066364012550996100)) (node (lf 55528894308389) (lf 1144013270325116980) (lf 55528894308389) (lf 55528894308389)) (node (lf 2089151) (lf 9371873831031705026614) (lf 2089151) (lf 2089151)) (node (lf 140202699612367) (lf 124807187447830) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 81000834017446539126980612) (lf 3293463) (lf 1153035864554209312) (lf 81000834017446539126980612)) (node (lf 1532075) (lf 15301927012) (lf 1532075) (lf 1532075)) (node (lf 14027399365) (lf 9371972912422530613306) (lf 14027399365) (lf 14027399365)) (node (lf 66527500755045) (lf 1022418282294476848) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1243022085866012676) (lf 3260743) (lf 855787295641944120) (lf 1243022085866012676)) (node (lf 1080961228892078224) (lf 819749695953223724) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 114912858300615) (lf 15435874390) (lf 114912858300615) (lf 114912858300615)) (node (lf 110016824881924623227781164) (lf 1044959921408114758) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 14832328845) (lf 3359091) (lf 1153042464039993412) (lf 14832328845)) (node (lf 135801968320663) (lf 8412634130898297126964) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215151174) (lf 1022399588180606988) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 679987) (lf 7305739393590442262542) (lf 679987) (lf 679987)))) (node (node (node (lf 1237127) (lf 9445881521099734106334) (lf 1153009475872096282) (lf 1237127)) (node (lf 8412526040113757855876) (lf 1135007170716205110) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13624729795) (lf 8486484158687564480566) (lf 13624729795) (lf 13624729795)) (node (lf 1585318752055656480) (lf 1022424877887946778) (lf 1585318752055656480) (lf 1585318752055656480))) (node (node (lf 13892706443) (lf 3309863) (lf 8117396144929766834212) (lf 13892706443)) (node (lf 95119232770189) (lf 17046683653) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893214411) (lf 139651667968076) (lf 13893214411) (lf 13893214411)) (node (lf 128108608659657) (lf 1022424879901212728) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 2214797335) (lf 3359063) (lf 1153030368606601272) (lf 2214797335)) (node (lf 12550824083) (lf 9298077842039919706156) (lf 12550824083) (lf 12550824083)) (node (lf 8191291231262545068174) (lf 131956831289446) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449927759) (lf 1044959922884509788) (lf 7449927759) (lf 7449927759))) (node (node (lf 990895282450497676) (lf 3391869) (lf 8560262142076933308496) (lf 990895282450497676)) (node (lf 94300641405253634983526424) (lf 131953475846196) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1777816) (lf 1044959917515800588) (lf 1777816) (lf 1777816)) (node (lf 9224480056518695862450) (lf 8191327224318187470862) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 1187973) (lf 3416479) (lf 7674638256163890004000) (lf 1187973)) (node (lf 8486322021408760414342) (lf 13691314252) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1026932878649892996) (lf 8855355991966666555450) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 57731139018789) (lf 1022431475360464928) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 11879456911) (lf 3424565) (lf 140750106181670) (lf 11879456911)) (node (lf 11879669927) (lf 1135026961925505114) (lf 11879669927) (lf 11879669927)) (node (lf 100344827939109294114947140) (lf 9372081008709192351820) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 892971) (lf 114361826566224) (lf 892971) (lf 892971))) (node (node (lf 12416458905) (lf 3375457) (lf 140750777450566) (lf 12416458905)) (node (lf 134702591025301) (lf 1135001672419557420) (lf 134702591025301) (lf 134702591025301)) (node (lf 7583965257) (lf 1144039658134208598) (lf 7583965257) (lf 7583965257)) (node (lf 13577312605488510795824) (lf 7969714092754625363980) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14966841499) (lf 810742494416699397) (lf 14966841499) (lf 14966841499)) (node (lf 103916399648939) (lf 9298185932829023305780) (lf 103916399648939) (lf 103916399648939)) (node (lf 122610379350219) (lf 1022431474152505358) (lf 122610379350219) (lf 122610379350219)) (node (lf 8523800679) (lf 846773496901402644) (lf 8523800679) (lf 8523800679))))) (node (node (node (node (lf 1335429) (lf 2089211) (lf 1153006177068728342) (lf 1335429)) (node (lf 87650737709102135901454371) (lf 927840488345157684) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 8523341879) (lf 112162400469046) (lf 8523341879) (lf 8523341879)) (node (lf 138553297944780) (lf 1022438071625023508) (lf 138553297944780) (lf 138553297944780))) (node (node (lf 10403029131) (lf 3293455) (lf 8191210140623480274976) (lf 10403029131)) (node (lf 15637815465) (lf 1144027564110495822) (lf 15637815465) (lf 15637815465)) (node (lf 5973286983) (lf 1026922976333447226) (lf 5973286983) (lf 5973286983)) (node (lf 108203214782563297027211302) (lf 1022413883576811558) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 12013707411) (lf 3522881) (lf 1153029268558086192) (lf 12013707411)) (node (lf 3288703017) (lf 139647037456504) (lf 3288703017) (lf 3288703017)) (node (lf 8707854107422429315212) (lf 9371927887421373104206) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224444023323630321834) (lf 140754334236734) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14698111123) (lf 3359083) (lf 1153035866567475262) (lf 14698111123)) (node (lf 105015777091763) (lf 819754096281436212) (lf 105015777091763) (lf 105015777091763)) (node (lf 6107586579) (lf 9372081016405773746266) (lf 6107586579) (lf 6107586579)) (node (lf 9445818464107209818288) (lf 1153002877996924942) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 303109) (lf 9445872513899808129212) (lf 1153025968278323222) (lf 303109)) (node (lf 88255274414891845003001860) (lf 918834388467810358) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 3825606689) (lf 126456051843126) (lf 3825606689) (lf 3825606689)) (node (lf 139652943790286) (lf 1022435872735952918) (lf 139652943790286) (lf 139652943790286))) (node (node (lf 13758472331) (lf 3244315) (lf 1153043561135718432) (lf 13758472331)) (node (lf 1417261) (lf 15436144742) (lf 1417261) (lf 1417261)) (node (lf 15638077641) (lf 9372080998813587701818) (lf 15638077641) (lf 15638077641)) (node (lf 66528037642341) (lf 1022424879364341808) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 810731505810817156) (lf 3391821) (lf 999902483718062136) (lf 810731505810817156)) (node (lf 3959873587) (lf 9371765739143089799212) (lf 3959873587) (lf 3959873587)) (node (lf 131405666967751) (lf 17046683734) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175177901) (lf 1022438075651555408) (lf 16175177901) (lf 16175177901))) (node (node (lf 14832378005) (lf 3539315) (lf 8191291226307494019142) (lf 14832378005)) (node (lf 9076626847213796245654) (lf 113261777895476) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038389123694614) (lf 1022408384273760268) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007267) (lf 1153022669206519822) (lf 2007267) (lf 2007267)))) (node (node (node (lf 204807) (lf 9408965512754617893054) (lf 140750106083354) (lf 204807)) (node (lf 10846928731713944436742) (lf 12483338298) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 55530505150531) (lf 9371927874227233570870) (lf 55530505150531) (lf 55530505150531)) (node (lf 827491) (lf 1044959918455324698) (lf 827491) (lf 827491))) (node (node (lf 1140973581) (lf 3375405) (lf 140750106165284) (lf 1140973581)) (node (lf 130304007577765) (lf 119855827861590) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893198019) (lf 8855419052257054507084) (lf 13893198019) (lf 13893198019)) (node (lf 132506789388489) (lf 972878682836893752) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 3825410069) (lf 3490135) (lf 1153035866164822072) (lf 3825410069)) (node (lf 11363716797751741530148) (lf 9371873825534146887724) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 8781650092016033906830) (lf 16107110512) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194319) (lf 140752723886174) (lf 16175194319) (lf 16175194319))) (node (node (lf 14966595739) (lf 3506557) (lf 8560289163674697580624) (lf 14966595739)) (node (lf 101717040857256) (lf 98964100268084) (lf 101717040857256) (lf 101717040857256)) (node (lf 1794139) (lf 1022399588314824718) (lf 1794139) (lf 1794139)) (node (lf 8121131061) (lf 8560289127390813863950) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1253521) (lf 3178761) (lf 846777895753285664) (lf 1253521)) (node (lf 3825541159) (lf 1080976069815566412) (lf 3825541159) (lf 3825541159)) (node (lf 47834057990211) (lf 927843783591706682) (lf 47834057990211) (lf 47834057990211)) (node (lf 130307766132933) (lf 1044959918857977888) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 14026940557) (lf 3424567) (lf 1153030367398641702) (lf 14026940557)) (node (lf 11879637135) (lf 1035953267681312868) (lf 11879637135) (lf 11879637135)) (node (lf 114912724082885) (lf 126457662455886) (lf 114912724082885) (lf 114912724082885)) (node (lf 909355) (lf 120958896332892) (lf 909355) (lf 909355))) (node (node (lf 1269787) (lf 3490145) (lf 1044949475376562256) (lf 1269787)) (node (lf 9002857885867424759972) (lf 9371927868729675431980) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 132505178595533) (lf 1144040757645852758) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192074449) (lf 7969786150348663422988) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14966841487) (lf 837764097751072812) (lf 14966841487) (lf 14966841487)) (node (lf 9224218816401005428890) (lf 9371981916323250487348) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122610245001371) (lf 1044959917650018318) (lf 122610245001371) (lf 122610245001371)) (node (lf 7986798647) (lf 7010591491709087449108) (lf 7986798647) (lf 7986798647)))))) (node (node (node (node (node (lf 155653) (lf 66527500640313) (lf 7969849205141493235732) (lf 155653)) (node (lf 999903581619536014) (lf 981879285827190828) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 12685107373) (lf 9372080995515052818484) (lf 12685107373) (lf 12685107373)) (node (lf 9224371956382669815962) (lf 1022405086275698708) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 1646761) (lf 3326217) (lf 8560118000500578123808) (lf 1646761)) (node (lf 3825606697) (lf 13825064965) (lf 3825606697) (lf 3825606697)) (node (lf 98531217821735768226848774) (lf 9298086856935755857978) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9003074085041039229092) (lf 1022418281489170468) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1204243) (lf 3391803) (lf 7969822198936891752496) (lf 1204243)) (node (lf 11476983951) (lf 1144039658738401380) (lf 11476983951) (lf 11476983951)) (node (lf 121510062301381) (lf 981897974504931406) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958125) (lf 127558584074344) (lf 1958125) (lf 1958125))) (node (node (lf 1270064576834265106) (lf 3457381) (lf 999920076172542044) (lf 1270064576834265106)) (node (lf 1499191) (lf 1135001672419835948) (lf 1499191) (lf 1499191)) (node (lf 132505178579089) (lf 1144052852273938518) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507057856689) (lf 7969849200743446724620) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 1597575) (lf 14020088513050675347548) (lf 1153012774138593302) (lf 1597575)) (node (lf 12013854883) (lf 981883683873701940) (lf 12013854883) (lf 12013854883)) (node (lf 140200551866551) (lf 9371864823832450269238) (lf 140200551866551) (lf 140200551866551)) (node (lf 6376054863) (lf 1022401787874983958) (lf 6376054863) (lf 6376054863))) (node (node (lf 11476885643) (lf 3277077) (lf 7969885240535582031904) (lf 11476885643)) (node (lf 3959775243) (lf 14630469637) (lf 3959775243) (lf 3959775243)) (node (lf 5973352521) (lf 8855419042361449857082) (lf 5973352521) (lf 5973352521)) (node (lf 135805189808295) (lf 1022424878693253158) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 12013756563) (lf 3227973) (lf 1153035865627951152) (lf 12013756563)) (node (lf 11216124826914660876304) (lf 7600869300864496861228) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 44535523106831) (lf 9298239990318203011150) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584194605) (lf 1022439174357893188) (lf 7584194605) (lf 7584194605))) (node (node (lf 10805797005) (lf 3375473) (lf 1153042463637340222) (lf 10805797005)) (node (lf 135802505339063) (lf 8043618184630142189620) (lf 135802505339063) (lf 135802505339063)) (node (lf 48934106587159) (lf 1144039658134372452) (lf 48934106587159) (lf 48934106587159)) (node (lf 958547) (lf 8191075022739054264334) (lf 958547) (lf 958547)))) (node (node (node (lf 1613957) (lf 14093884496544902398014) (lf 1153035863883120662) (lf 1613957)) (node (lf 125905692598437) (lf 100064618528822) (lf 125905692598437) (lf 125905692598437)) (node (lf 175925618933792) (lf 1026920777310191670) (lf 175925618933792) (lf 175925618933792)) (node (lf 6376071201) (lf 140754333909014) (lf 6376071201) (lf 6376071201))) (node (node (lf 1171471) (lf 3195173) (lf 7969786163542802956324) (lf 1171471)) (node (lf 11068262641749675245580) (lf 1089656) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5167996995) (lf 13690912844) (lf 5167996995) (lf 5167996995)) (node (lf 66528037642313) (lf 1022439173015715888) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 84023517546404981246148614) (lf 3440975) (lf 7969849224932702535736) (lf 84023517546404981246148614)) (node (lf 12550840499) (lf 8043618180232095678508) (lf 12550840499) (lf 12550840499)) (node (lf 122609439695047) (lf 138553095848026) (lf 122609439695047) (lf 122609439695047)) (node (lf 16980484269) (lf 140751448006736) (lf 16980484269) (lf 16980484269))) (node (node (lf 14832279693) (lf 3449251) (lf 1153040265150922822) (lf 14832279693)) (node (lf 66524279136309) (lf 8855364995867386429492) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526426882121) (lf 1022421578413490188) (lf 66526426882121) (lf 66526426882121)) (node (lf 2023603) (lf 1153029266276384782) (lf 2023603) (lf 2023603)))) (node (node (node (lf 335897) (lf 17249059056) (lf 1153043560733065242) (lf 335897)) (node (lf 11342766243) (lf 1135009369739460666) (lf 11342766243) (lf 11342766243)) (node (lf 125907571876035) (lf 9298194941127789690934) (lf 125907571876035) (lf 125907571876035)) (node (lf 1892579) (lf 1022413883174158368) (lf 1892579) (lf 1892579))) (node (node (lf 3288473613) (lf 3211569) (lf 1153049058962374692) (lf 3288473613)) (node (lf 130303739076749) (lf 131950455947350) (lf 130303739076749) (lf 130303739076749)) (node (lf 8043708269824413548682) (lf 8855464088253328293964) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1049465172316979368) (lf 140754334187576) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10268893333) (lf 3391835) (lf 8560289150480558047288) (lf 10268893333)) (node (lf 103915996995749) (lf 131952938975276) (lf 103915996995749) (lf 103915996995749)) (node (lf 5436465225) (lf 139654889193596) (lf 5436465225) (lf 5436465225)) (node (lf 17114718415) (lf 7674485122781442850828) (lf 17114718415) (lf 17114718415))) (node (node (lf 14966595727) (lf 3441023) (lf 1153043564893814872) (lf 14966595727)) (node (lf 1531963) (lf 8855419039062914973748) (lf 1531963) (lf 1531963)) (node (lf 52232909905947) (lf 1022413881966198798) (lf 52232909905947) (lf 52232909905947)) (node (lf 16980549813) (lf 1153003977911222292) (lf 16980549813) (lf 16980549813))))) (node (node (node (node (lf 155659) (lf 13872496543862660726840) (lf 1153030366190682132) (lf 155659)) (node (lf 270353) (lf 94567060668460) (lf 270353) (lf 270353)) (node (lf 139100905971885) (lf 837769592020877366) (lf 139100905971885) (lf 139100905971885)) (node (lf 68725718605901) (lf 1022418280415428628) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 1812045835) (lf 3260685) (lf 972880884343177248) (lf 1812045835)) (node (lf 11879653543) (lf 113258623844430) (lf 11879653543) (lf 11879653543)) (node (lf 8486430125394151096454) (lf 125356808634426) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892455) (lf 1022424878559035428) (lf 1892455) (lf 1892455))) (node (node (lf 5570207763) (lf 3522875) (lf 855787295105073200) (lf 5570207763)) (node (lf 855780697633505422) (lf 1135033558995271782) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 121510062301325) (lf 113257751429198) (lf 121510062301325) (lf 121510062301325)) (node (lf 1958115) (lf 1022424880303865918) (lf 1958115) (lf 1958115))) (node (node (lf 1532059) (lf 3424615) (lf 140753059151976) (lf 1532059)) (node (lf 31339772698647) (lf 7527091336166825705524) (lf 31339772698647) (lf 31339772698647)) (node (lf 1080978823360086160) (lf 8855473103149164445786) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 141303419314385) (lf 1153030365653811212) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 1335443) (lf 14020088513050675347548) (lf 7674674279463350894614) (lf 1335443)) (node (lf 29140078338083) (lf 98964972961844) (lf 29140078338083) (lf 29140078338083)) (node (lf 1564855) (lf 8855364996966898057270) (lf 1564855) (lf 1564855)) (node (lf 69825364451415) (lf 1022413882503069718) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 42334217707533) (lf 3211543) (lf 7969930276531855818784) (lf 42334217707533)) (node (lf 12550774955) (lf 15301640197) (lf 12550774955) (lf 12550774955)) (node (lf 14027399367) (lf 8855464078357723643962) (lf 14027399367) (lf 14027399367)) (node (lf 9076870067985174806694) (lf 1044959919260631078) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10182836929063844724740) (lf 3162439) (lf 1153042462697816112) (lf 10182836929063844724740)) (node (lf 16174686377) (lf 6863008545114027376684) (lf 16174686377) (lf 16174686377)) (node (lf 100948774286038799349235726) (lf 9372081009808703979598) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8389501005) (lf 1022435875957178438) (lf 8389501005) (lf 8389501005))) (node (node (lf 12684845205) (lf 3482023) (lf 7969930296323065118788) (lf 12684845205)) (node (lf 100617327796375) (lf 9371783757939645825076) (lf 100617327796375) (lf 100617327796375)) (node (lf 47834326425623) (lf 16845865059) (lf 47834326425623) (lf 47834326425623)) (node (lf 974899) (lf 1153012773601722382) (lf 974899) (lf 974899)))) (node (node (node (lf 319495) (lf 141304358953183) (lf 1153043560464629782) (lf 319495)) (node (lf 8412490009117514285188) (lf 1080963975053443126) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13356277955) (lf 1135007169977696310) (lf 13356277955) (lf 13356277955)) (node (lf 6241787937) (lf 1022418280818081818) (lf 6241787937) (lf 6241787937))) (node (node (lf 1216014781350232070) (lf 3162407) (lf 7010591500505180471332) (lf 1216014781350232070)) (node (lf 97318390292645) (lf 16912523388) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107553867) (lf 131955086458956) (lf 6107553867) (lf 6107553867)) (node (lf 108807751488355205487591464) (lf 103366441852984) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 819738705199775878) (lf 3211601) (lf 7674737348549831868472) (lf 819738705199775878)) (node (lf 12282388643) (lf 112161729380396) (lf 12282388643) (lf 12282388643)) (node (lf 122609439662223) (lf 15301804132) (lf 122609439662223) (lf 122609439662223)) (node (lf 8523751535) (lf 1044959922616074328) (lf 8523751535) (lf 8523751535))) (node (node (lf 990879889287708812) (lf 3187075) (lf 1153043563685855302) (lf 990879889287708812)) (node (lf 8120639541) (lf 119858847760436) (lf 8120639541) (lf 8120639541)) (node (lf 12691900403601495359512) (lf 1022435872064864268) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1859795) (lf 8117504219226196017166) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1253511) (lf 3227907) (lf 8560036935707285307424) (lf 1253511)) (node (lf 12282290339) (lf 13690830853) (lf 12282290339) (lf 12282290339)) (node (lf 8412634141899923931268) (lf 7600977394952135344186) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 59930430971941) (lf 1022421579755667488) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 5436219409) (lf 3326257) (lf 1153018272770555942) (lf 5436219409)) (node (lf 8707709976289488486540) (lf 139647037456470) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535388872717) (lf 9298239989218691383372) (lf 44535388872717) (lf 44535388872717)) (node (lf 893027) (lf 124807724630084) (lf 893027) (lf 893027))) (node (node (lf 10805780629) (lf 3539291) (lf 140750240579646) (lf 10805780629)) (node (lf 134702859493557) (lf 981879282807259180) (lf 134702859493557) (lf 134702859493557)) (node (lf 7583965261) (lf 1144034160575987798) (lf 7583965261) (lf 7583965261)) (node (lf 62129454063665) (lf 6493947545257412608012) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14966546583) (lf 100064618266629) (lf 14966546583) (lf 14966546583)) (node (lf 11585104751532957843482) (lf 8486529193584326639668) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 104576584816600607743361050) (lf 1022421578547707918) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 8121147495) (lf 7969714097152671875092) (lf 8121147495) (lf 8121147495))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1007707) (lf 8191327227616722354196) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 819754097153851444) (lf 2617548835) (lf 2617548835)) (node (lf 1564735) (lf 837769594302578742) (lf 1564735) (lf 1564735)) (node (lf 14832853197) (lf 1022425976996937748) (lf 14832853197) (lf 14832853197))) (node (node (lf 2885804043) (lf 3211535) (lf 7674701306558673305632) (lf 2885804043)) (node (lf 12416524453) (lf 1080977169327194190) (lf 12416524453) (lf 12416524453)) (node (lf 1646665) (lf 138550948364346) (lf 1646665) (lf 1646665)) (node (lf 57731273252903) (lf 1022438072698765348) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5570256915) (lf 3408193) (lf 7969849220534656024624) (lf 5570256915)) (node (lf 1071961176731336846) (lf 1144046255673950320) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 8117504253868195217548) (lf 8486484171881704013902) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1859755) (lf 1022435875420307518) (lf 1859755) (lf 1859755))) (node (node (lf 12550627467) (lf 3228009) (lf 7969930293024530235454) (lf 12550627467)) (node (lf 93696104703966975552176150) (lf 8043600170231632674868) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5839151171) (lf 9372026973210245202010) (lf 5839151171) (lf 5839151171)) (node (lf 9445818464107210014928) (lf 1153042460281896972) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 1089541) (lf 9445872513900345131228) (lf 7674701301061115166742) (lf 1089541)) (node (lf 55528894341157) (lf 1144013269854748679) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228325425) (lf 12214517814) (lf 4228325425) (lf 4228325425)) (node (lf 14967070927) (lf 1022424877619511318) (lf 14967070927) (lf 14967070927))) (node (node (lf 9887797121270128132100) (lf 3326231) (lf 1153040262600785952) (lf 9887797121270128132100)) (node (lf 1400971) (lf 15435874309) (lf 1400971) (lf 1400971)) (node (lf 14564270277) (lf 9372026955618059157562) (lf 14564270277) (lf 14564270277)) (node (lf 66528037642343) (lf 103365904982064) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1243022086067363844) (lf 3293511) (lf 891816092660973624) (lf 1243022086067363844)) (node (lf 1466419) (lf 8043600165833586163756) (lf 1466419) (lf 1466419)) (node (lf 122609573945547) (lf 16107044950) (lf 122609573945547) (lf 122609573945547)) (node (lf 16175177957) (lf 140752723689542) (lf 16175177957) (lf 16175177957))) (node (node (lf 14832607387) (lf 3391859) (lf 1153043563551637572) (lf 14832607387)) (node (lf 7010591510958326464662) (lf 8855355988668131672116) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215151126) (lf 1022401787203895308) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 111830139851395718072385586) (lf 7674674275065304383502) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 1368199) (lf 9445881521099734106302) (lf 1153018271965249562) (lf 1368199)) (node (lf 1368103) (lf 1144014369970962486) (lf 1368103) (lf 1368103)) (node (lf 14161600707) (lf 8855419040162426601526) (lf 14161600707) (lf 14161600707)) (node (lf 1585318752055590944) (lf 1022431474957811738) (lf 1585318752055590944) (lf 1585318752055590944))) (node (node (lf 13892706443) (lf 3326247) (lf 8560118002699601379364) (lf 13892706443)) (node (lf 103915460059277) (lf 17046741118) (lf 103915460059277) (lf 103915460059277)) (node (lf 13758980291) (lf 1080976068271849548) (lf 13758980291) (lf 13758980291)) (node (lf 128108608659625) (lf 1022431476971077688) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 3825410071) (lf 3408215) (lf 7969930289725995352120) (lf 3825410071)) (node (lf 6863008549520194945170) (lf 9371864818334892130348) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8781587041621250719886) (lf 15436021862) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8523735119) (lf 140752723869788) (lf 8523735119) (lf 8523735119))) (node (node (lf 10805797015) (lf 3416479) (lf 1153040265822011472) (lf 10805797015)) (node (lf 101717107974313) (lf 12080578612) (lf 101717107974313) (lf 101717107974313)) (node (lf 14564262040) (lf 140752723214348) (lf 14564262040) (lf 14564262040)) (node (lf 2007157) (lf 1153040261392826382) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1253509) (lf 3514795) (lf 7969786161343779700768) (lf 1253509)) (node (lf 1384489) (lf 981896878013235276) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 918836586618650682) (lf 1630279) (lf 1630279)) (node (lf 107598678076773038304280644) (lf 1022435873407041568) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 14026940559) (lf 3473717) (lf 7674701309857208188966) (lf 14026940559)) (node (lf 12819243179) (lf 1144034161180262490) (lf 12819243179) (lf 12819243179)) (node (lf 100344827885064449117683724) (lf 13825130574) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 909411) (lf 124808529936464) (lf 909411) (lf 909411))) (node (node (lf 14563942553) (lf 3408225) (lf 972891881338503248) (lf 14563942553)) (node (lf 103915996881045) (lf 1144008871808516140) (lf 103915996881045) (lf 103915996881045)) (node (lf 7583965201) (lf 1080990361923141718) (lf 7583965201) (lf 7583965201)) (node (lf 13577312605488242360368) (lf 8191075021639542636556) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12819030159) (lf 810742499986800684) (lf 12819030159) (lf 12819030159)) (node (lf 9224227824150620029098) (lf 9371972909123995729972) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122610379350171) (lf 1022435872199081998) (lf 122610379350171) (lf 122610379350171)) (node (lf 8523800663) (lf 7674638249566820237332) (lf 8523800663) (lf 8523800663))))) (node (node (node (node (lf 1597573) (lf 2056411) (lf 6789122477532624715798) (lf 1597573)) (node (lf 11208532131) (lf 12080021509) (lf 11208532131) (lf 11208532131)) (node (lf 69823216705591) (lf 8486421108292781178934) (lf 69823216705591) (lf 69823216705591)) (node (lf 1826911) (lf 1022439171136667668) (lf 1826911) (lf 1826911))) (node (node (lf 11476770955) (lf 3326223) (lf 1153025968949411872) (lf 11476770955)) (node (lf 15637881001) (lf 704517) (lf 15637881001) (lf 15637881001)) (node (lf 7047028807) (lf 1080966172667199546) (lf 7047028807) (lf 7047028807)) (node (lf 131407277777095) (lf 1022418281623388198) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 14161191059) (lf 3547567) (lf 7969885249331675054128) (lf 14161191059)) (node (lf 3288702993) (lf 1144052852273938437) (lf 3288702993) (lf 3288702993)) (node (lf 8707854109071898083468) (lf 1026933972792016974) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941613) (lf 1022425980218163268) (lf 1941613) (lf 1941613))) (node (node (lf 12550627467) (lf 3391851) (lf 8191327250706466537534) (lf 12550627467)) (node (lf 101717107957927) (lf 9297978767246163886132) (lf 101717107957927) (lf 101717107957927)) (node (lf 14698569923) (lf 1035953266674679908) (lf 14698569923) (lf 14698569923)) (node (lf 9445818464106941382832) (lf 8191029986742780477454) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 565253) (lf 9335178535360133824700) (lf 1153029266813255702) (lf 565253)) (node (lf 99517413499043) (lf 927841587856785462) (lf 99517413499043) (lf 99517413499043)) (node (lf 175926021652528) (lf 131953610063926) (lf 175926021652528) (lf 175926021652528)) (node (lf 6376104025) (lf 1022438071759241238) (lf 6376104025) (lf 6376104025))) (node (node (lf 11611021453) (lf 3277083) (lf 1153012775078117412) (lf 11611021453)) (node (lf 26941055131661) (lf 16107044869) (lf 26941055131661) (lf 26941055131661)) (node (lf 15638143177) (lf 113263388508236) (lf 15638143177) (lf 15638143177)) (node (lf 62129454227529) (lf 1022425978875985968) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1237015) (lf 3457357) (lf 1044938479991849016) (lf 1237015)) (node (lf 3691405347) (lf 7527109346167288709164) (lf 3691405347) (lf 3691405347)) (node (lf 114912858267791) (lf 125358956118106) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980484325) (lf 1022439175163199568) (lf 16980484325) (lf 16980484325))) (node (node (lf 12684894349) (lf 3252619) (lf 8560226107782356140102) (lf 12684894349)) (node (lf 9076653869361651826838) (lf 927840485056823348) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777753) (lf 1022413881831981068) (lf 1777753) (lf 1777753)) (node (lf 2007251) (lf 972880883135217678) (lf 2007251) (lf 2007251)))) (node (node (node (lf 204805) (lf 141304359002353) (lf 1153025968546758682) (lf 204805)) (node (lf 10847144904496058220550) (lf 12483354682) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 11953832472922519257092) (lf 8486529194683838267446) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 843875) (lf 140752723329050) (lf 843875) (lf 843875))) (node (node (lf 2214731791) (lf 3391789) (lf 1153025969217847332) (lf 2214731791)) (node (lf 103915728511117) (lf 125353386082390) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698537163) (lf 981896877006602316) (lf 14698537163) (lf 14698537163)) (node (lf 132506789388457) (lf 1022438074040942648) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 5972893717) (lf 3211609) (lf 8117540271112959230008) (lf 5972893717)) (node (lf 11363716797751741530132) (lf 11543429164) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1712209) (lf 138554572243056) (lf 1712209) (lf 1712209)) (node (lf 1974511) (lf 140753059471464) (lf 1974511) (lf 1974511))) (node (node (lf 10805764239) (lf 3539325) (lf 1153043564356943952) (lf 10805764239)) (node (lf 101717040857240) (lf 1135006070466068532) (lf 101717040857240) (lf 101717040857240)) (node (lf 52233044189267) (lf 1022401787338113038) (lf 52233044189267) (lf 52233044189267)) (node (lf 8389566565) (lf 1153043559927758862) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1384593) (lf 3211529) (lf 7674674284960909033504) (lf 1384593)) (node (lf 7046766631) (lf 112159112495180) (lf 7046766631) (lf 7046766631)) (node (lf 56630687948871) (lf 8043708259921224646714) (lf 56630687948871) (lf 56630687948871)) (node (lf 130307766132901) (lf 140752723378208) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 11879587985) (lf 3178809) (lf 8191291208715307974694) (lf 11879587985)) (node (lf 16040468647) (lf 125353386246244) (lf 16040468647) (lf 16040468647)) (node (lf 121510062301387) (lf 131955220676686) (lf 121510062301387) (lf 121510062301387)) (node (lf 811083) (lf 124809335242844) (lf 811083) (lf 811083))) (node (node (lf 50031738707987) (lf 3514795) (lf 140751448539216) (lf 50031738707987)) (node (lf 9002857885867424759956) (lf 9371972904725949218860) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 114912858316945) (lf 1135039055815114838) (lf 114912858316945) (lf 114912858316945)) (node (lf 132507192074417) (lf 1153018271025725452) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 855771900466610318) (lf 918828891043889196) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 9224227823600260169882) (lf 1080962874669400116) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029675210) (lf 140752723230734) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 7986667575) (lf 7969822183543728963604) (lf 7986667575) (lf 7986667575)))))) (node (node (node (node (node (lf 90119) (lf 13872496543863466164312) (lf 8117423157731438084116) (lf 90119)) (node (lf 999903581216882830) (lf 1035922481355735084) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 139100906021037) (lf 7527109351664846848054) (lf 139100906021037) (lf 139100906021037)) (node (lf 1810525) (lf 1022407285298987028) (lf 1810525) (lf 1810525))) (node (node (lf 7379454317793767374980) (lf 3178765) (lf 1153022670414479392) (lf 7379454317793767374980)) (node (lf 7046832169) (lf 13825515598) (lf 7046832169) (lf 7046832169)) (node (lf 127007486189767) (lf 9371873833230728282170) (lf 127007486189767) (lf 127007486189767)) (node (lf 8707908163813707907236) (lf 103365099675684) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 1543675923) (lf 3440955) (lf 8117396151526836600880) (lf 1543675923)) (node (lf 12819193999) (lf 1080990363332509798) (lf 12819193999) (lf 12819193999)) (node (lf 130306155323589) (lf 1026933971449725006) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941731) (lf 17181409379) (lf 1941731) (lf 1941731))) (node (node (lf 1270064576834265098) (lf 3539301) (lf 1044956072446328924) (lf 1270064576834265098)) (node (lf 31339772796951) (lf 1144008871808794668) (lf 31339772796951) (lf 31339772796951)) (node (lf 1080978823360118984) (lf 8486529214475047567450) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 141303419347153) (lf 8117423153333391573004) (lf 141303419347153) (lf 141303419347153)))) (node (node (node (lf 1204363) (lf 1711436586065756268) (lf 7674638250666331865110) (lf 1204363)) (node (lf 8338730055520019054755) (lf 1026919677798285317) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1564859) (lf 113261912113206) (lf 1564859) (lf 1564859)) (node (lf 8523604055) (lf 1022405086409916438) (lf 8523604055) (lf 8523604055))) (node (node (lf 13624369291) (lf 3293461) (lf 8191246169420499304480) (lf 13624369291)) (node (lf 10994520700901422022666) (lf 14630821978) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 7047094345) (lf 981886981401952314) (lf 7047094345) (lf 7047094345)) (node (lf 9076870068535266394310) (lf 1022425978204897318) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14161240211) (lf 3260741) (lf 8117540266714912718896) (lf 14161240211)) (node (lf 11879686313) (lf 98967589650476) (lf 11879686313) (lf 11879686313)) (node (lf 52232238784527) (lf 9372026966613175435342) (lf 52232238784527) (lf 52232238784527)) (node (lf 8389501029) (lf 1044959921273897028) (lf 8389501029) (lf 8389501029))) (node (node (lf 12684894363) (lf 3408241) (lf 1153043563148984382) (lf 12684894363)) (node (lf 101717107859607) (lf 8412553066105004310580) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232775721031) (lf 9372081021903331885156) (lf 52232775721031) (lf 52232775721031)) (node (lf 958515) (lf 1153009475066789902) (lf 958515) (lf 958515)))) (node (node (node (lf 1105927) (lf 14093884496544365527102) (lf 8560262110191096102934) (lf 1105927)) (node (lf 125906229469349) (lf 981884783385329718) (lf 125906229469349) (lf 125906229469349)) (node (lf 1597507) (lf 1035927976699150390) (lf 1597507) (lf 1597507)) (node (lf 6376005665) (lf 1022405086678351898) (lf 6376005665) (lf 6376005665))) (node (node (lf 1215980696489771014) (lf 3227941) (lf 8560081973902582349860) (lf 1215980696489771014)) (node (lf 11068532859376786292772) (lf 983047) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6107537483) (lf 119860458373196) (lf 6107537483) (lf 6107537483)) (node (lf 66528037642281) (lf 1044959919931719728) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10256777044238889312262) (lf 3457359) (lf 8117423177522647384120) (lf 10256777044238889312262)) (node (lf 12148170915) (lf 837764096744439852) (lf 12148170915) (lf 12148170915)) (node (lf 113813078204559) (lf 139652607492186) (lf 113813078204559) (lf 113813078204559)) (node (lf 15906480301) (lf 1022438076188426328) (lf 15906480301) (lf 15906480301))) (node (node (lf 14832607381) (lf 3473785) (lf 8191345269503022563398) (lf 14832607381)) (node (lf 8120639543) (lf 927840487338524724) (lf 8120639543) (lf 8120639543)) (node (lf 66526426882073) (lf 1022424876948422668) (lf 66526426882073) (lf 66526426882073)) (node (lf 2056419) (lf 8117459183229922230286) (lf 2056419) (lf 2056419)))) (node (node (node (lf 598057) (lf 17249042672) (lf 6493992592248802672672) (lf 598057)) (node (lf 12282306727) (lf 1144016568860000314) (lf 12282306727) (lf 12282306727)) (node (lf 125907840311491) (lf 1135007169977974838) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859779) (lf 1022418281220735008) (lf 1859779) (lf 1859779))) (node (node (lf 5435957261) (lf 3244337) (lf 6789194543922755797030) (lf 5435957261)) (node (lf 6936768500368374268044) (lf 8053768197) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1679437) (lf 1026932873280389196) (lf 1679437) (lf 1679437)) (node (lf 1080992019110232232) (lf 104466221916222) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 10805780631) (lf 3440987) (lf 1153043562746331192) (lf 10805780631)) (node (lf 99517816152213) (lf 11543707692) (lf 99517816152213) (lf 99517816152213)) (node (lf 7583965263) (lf 1080983764853276758) (lf 7583965263) (lf 7583965263)) (node (lf 2089199) (lf 1152999579327774732) (lf 2089199) (lf 2089199))) (node (node (lf 14966841505) (lf 3473791) (lf 1153049062452035672) (lf 14966841505)) (node (lf 34638576050203) (lf 981883682867068980) (lf 34638576050203) (lf 34638576050203)) (node (lf 104576584825608357357961290) (lf 1022418280012775438) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16443547829) (lf 6493974571253223391252) (lf 16443547829) (lf 16443547829))))) (node (node (node (node (lf 286731) (lf 13872496542763149099064) (lf 7969930269934786052116) (lf 286731)) (node (lf 1319065) (lf 1135001673158066220) (lf 1319065) (lf 1319065)) (node (lf 16980091061) (lf 8043618185729653817398) (lf 16980091061) (lf 16980091061)) (node (lf 8389369933) (lf 103364025933844) (lf 8389369933) (lf 8389369933))) (node (node (lf 2885787659) (lf 3293453) (lf 990895282852692000) (lf 2885787659)) (node (lf 12416524455) (lf 113258758062158) (lf 12416524455) (lf 12416524455)) (node (lf 1035937878814244998) (lf 126456320278586) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 65428391796839) (lf 1022425978070679588) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 1812127763) (lf 3244351) (lf 936852088397889584) (lf 1812127763)) (node (lf 1071961176731369638) (lf 1144040757645852679) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 130306155323533) (lf 1135020364117229646) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958091) (lf 1022425979815510078) (lf 1958091) (lf 1958091))) (node (node (lf 1794203) (lf 3457383) (lf 1153029269497610302) (lf 1794203)) (node (lf 34638307581975) (lf 7600878312461798129716) (lf 34638307581975) (lf 34638307581975)) (node (lf 1080978823225868432) (lf 1035947769116541018) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 141303419314353) (lf 7969930265536739541004) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 1597587) (lf 141304224719037) (lf 7969822184643240591382) (lf 1597587)) (node (lf 55528894275619) (lf 1135006071204577332) (lf 55528894275619) (lf 55528894275619)) (node (lf 17114325175) (lf 927841586850152502) (lf 17114325175) (lf 17114325175)) (node (lf 69825364451407) (lf 1022418280549646358) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 9887652990688889487364) (lf 3227927) (lf 8117504229121800667168) (lf 9887652990688889487364)) (node (lf 11611234443) (lf 15301910628) (lf 11611234443) (lf 11611234443)) (node (lf 14564270279) (lf 1026922977675739194) (lf 14564270279) (lf 14564270279)) (node (lf 1908841) (lf 140752723427366) (lf 1908841) (lf 1908841))) (node (node (lf 1243006692703223812) (lf 3211591) (lf 1153043562209460272) (lf 1243006692703223812)) (node (lf 16174686353) (lf 7527091331768779194412) (lf 16174686353) (lf 16174686353)) (node (lf 100949364644900102929465358) (lf 14630469718) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389500973) (lf 1022438074980466758) (lf 8389500973) (lf 8389500973))) (node (node (lf 14832328853) (lf 3506545) (lf 1153035866970128452) (lf 14832328853)) (node (lf 105015642742935) (lf 112162266251316) (lf 105015642742935) (lf 105015642742935)) (node (lf 65427317907527) (lf 1022395190134030348) (lf 65427317907527) (lf 65427317907527)) (node (lf 811091) (lf 1153018271159943182) (lf 811091) (lf 811091)))) (node (node (node (lf 581639) (lf 141304358953151) (lf 1153049058022850582) (lf 581639)) (node (lf 8412526037914533249156) (lf 1080963975187660854) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13624713411) (lf 1144014369366655030) (lf 13624713411) (lf 13624713411)) (node (lf 5973352481) (lf 103364428587034) (lf 5973352481) (lf 5973352481))) (node (node (lf 13892722831) (lf 3211559) (lf 7231952429390097743908) (lf 13892722831)) (node (lf 103915728511147) (lf 16912449543) (lf 103915728511147) (lf 103915728511147)) (node (lf 5302214667) (lf 13691191372) (lf 5302214667) (lf 5302214667)) (node (lf 108807751488355205353373736) (lf 124807187726392) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1253401) (lf 3244369) (lf 7969885253729721565240) (lf 1253401)) (node (lf 12282388627) (lf 8043699245025388494892) (lf 12282388627) (lf 12282388627)) (node (lf 131406606491791) (lf 138553766936676) (lf 131406606491791) (lf 131406606491791)) (node (lf 7584211023) (lf 140752723837016) (lf 7584211023) (lf 7584211023))) (node (node (lf 990895282853200020) (lf 3219847) (lf 8117540284307098763344) (lf 990895282853200020)) (node (lf 8120639529) (lf 125356405981236) (lf 8120639529) (lf 8120639529)) (node (lf 1777864) (lf 1022438071088152588) (lf 1777864) (lf 1777864)) (node (lf 1859763) (lf 8560226076996030562318) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1384583) (lf 3260675) (lf 846773497706709024) (lf 1384583)) (node (lf 15503515811) (lf 13691297868) (lf 15503515811) (lf 15503515811)) (node (lf 1026930679425286276) (lf 112162668904506) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 64328477483077) (lf 1022424878290599968) (lf 64328477483077) (lf 64328477483077))) (node (node (lf 9731956877) (lf 3375413) (lf 7674674288259443916838) (lf 9731956877)) (node (lf 8707709974640019669132) (lf 1035947770123173978) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 51132727140365) (lf 1135019264605880396) (lf 51132727140365) (lf 51132727140365)) (node (lf 1007725) (lf 108864268427334) (lf 1007725) (lf 1007725))) (node (node (lf 12416393365) (lf 3342685) (lf 1044942878306795588) (lf 12416393365)) (node (lf 101716973625493) (lf 1035922479141011500) (lf 101716973625493) (lf 101716973625493)) (node (lf 5436448785) (lf 1035953265466703958) (lf 5436448785) (lf 5436448785)) (node (lf 13577312605488510992464) (lf 6493974566855176880140) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12819062927) (lf 125353386082309) (lf 12819062927) (lf 12819062927)) (node (lf 11585104749883086422042) (lf 8855464075059188760628) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 104576584825607806998102042) (lf 1022424877082640398) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8121147479) (lf 8191075026037589147668) (lf 8121147479) (lf 8121147479))))) (node (node (node (node (lf 1138821) (lf 1007675) (lf 1153040261795479572) (lf 1138821)) (node (lf 2885984291) (lf 837768495663366196) (lf 2885984291) (lf 2885984291)) (node (lf 4228341815) (lf 9297996782744185028662) (lf 4228341815) (lf 4228341815)) (node (lf 16980353243) (lf 1022431474555158548) (lf 16980353243) (lf 16980353243))) (node (node (lf 2885902347) (lf 3244303) (lf 7969849211738563002400) (lf 2885902347)) (node (lf 15637749925) (lf 113258758340686) (lf 15637749925) (lf 15637749925)) (node (lf 4899528773) (lf 139650460008506) (lf 4899528773) (lf 4899528773)) (node (lf 108203214782563847118798918) (lf 1044959919126413348) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10134659219) (lf 3440961) (lf 8117423173124600873008) (lf 10134659219)) (node (lf 1071961176328683662) (lf 1144046255808168048) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 8707800064226900869260) (lf 8855419053356566134862) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056363) (lf 1044959920871243838) (lf 2056363) (lf 2056363))) (node (node (lf 14698373275) (lf 3309929) (lf 8117504245614475083838) (lf 14698373275)) (node (lf 93696104730989123407757334) (lf 8486322028001467220020) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5839151123) (lf 1135026961187274842) (lf 5839151123) (lf 5839151123)) (node (lf 9445818464107210014896) (lf 1153043559793541132) (lf 9445818464107210014896) (lf 9445818464107210014896)))) (node (node (node (lf 106501) (lf 9445872513900345131196) (lf 7969849206241004863510) (lf 106501)) (node (lf 88253503491431971867082756) (lf 837769595174993974) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228325409) (lf 119858981978166) (lf 4228325409) (lf 4228325409)) (node (lf 17114587355) (lf 1022425977131155478) (lf 17114587355) (lf 17114587355))) (node (node (lf 9887797121270329483268) (lf 3162395) (lf 8560280130087163756576) (lf 9887797121270329483268)) (node (lf 12550758563) (lf 15436128358) (lf 12550758563) (lf 12550758563)) (node (lf 15638012101) (lf 1135009369001230394) (lf 15638012101) (lf 15638012101)) (node (lf 62129454243913) (lf 124807187660848) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 12147925139) (lf 3342663) (lf 936852088934760504) (lf 12147925139)) (node (lf 3691421747) (lf 8486322023603420708908) (lf 3691421747) (lf 3691421747)) (node (lf 114912858300559) (lf 983126) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980517101) (lf 140754334302278) (lf 16980517101) (lf 16980517101))) (node (node (lf 10805747853) (lf 3424627) (lf 7969930297422576746566) (lf 10805747853)) (node (lf 9076653869361651925158) (lf 9298077846437966217268) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511405016791359471638) (lf 1022405085738827788) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023669) (lf 7969822180245194080270) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1630343) (lf 9445881521099733975230) (lf 7010591495007622332442) (lf 1630343)) (node (lf 56628540153895) (lf 918836587491065914) (lf 56628540153895) (lf 56628540153895)) (node (lf 14161633475) (lf 981884782378696758) (lf 14161633475) (lf 14161633475)) (node (lf 1585318751787155488) (lf 1022435873004388378) (lf 1585318751787155488) (lf 1585318751787155488))) (node (node (lf 1695887) (lf 3162411) (lf 1153022670682914852) (lf 1695887)) (node (lf 103915728511141) (lf 17046683655) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698520779) (lf 1135019264605601868) (lf 14698520779) (lf 14698520779)) (node (lf 132506789404873) (lf 972878681226281016) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5972893719) (lf 3424599) (lf 8191291218610912624696) (lf 5972893719)) (node (lf 1482805) (lf 113261241024556) (lf 1482805) (lf 1482805)) (node (lf 8781650092566125297806) (lf 138553901154406) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194343) (lf 140754334482524) (lf 16175194343) (lf 16175194343))) (node (node (lf 10805797007) (lf 3441021) (lf 8191345275000580702288) (lf 10805797007)) (node (lf 101717107974297) (lf 138550545711156) (lf 101717107974297) (lf 101717107974297)) (node (lf 14564262040) (lf 140754333827084) (lf 14564262040) (lf 14564262040)) (node (lf 8389599349) (lf 8191345238716696985614) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 1384581) (lf 3547567) (lf 8117360113933724549152) (lf 1384581)) (node (lf 2751782949) (lf 1035940073407561804) (lf 2751782949) (lf 2751782949)) (node (lf 47834058006599) (lf 9298077849736501100602) (lf 47834058006599) (lf 47834058006599)) (node (lf 107598678076773038304280612) (lf 1022438072430329888) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 10805715085) (lf 3522869) (lf 1153025969352065062) (lf 10805715085)) (node (lf 11879669903) (lf 1035953267547095140) (lf 11879669903) (lf 11879669903)) (node (lf 100344827939109294114947084) (lf 119860592590926) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1007727) (lf 118759873077336) (lf 1007727) (lf 1007727))) (node (node (lf 14564139161) (lf 3440993) (lf 990906279848018000) (lf 14564139161)) (node (lf 134702859460773) (lf 981879284820557868) (lf 134702859460773) (lf 134702859460773)) (node (lf 101553901283135817486237712) (lf 126451891093590) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13577312604388730732592) (lf 1153009474932572172) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14966513807) (lf 819749699241558060) (lf 14966513807) (lf 14966513807)) (node (lf 9224227824150620029082) (lf 8855473082258443518004) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122610245066955) (lf 1022438071222370318) (lf 122610245066955) (lf 122610245066955)) (node (lf 8523800631) (lf 1153018271562596372) (lf 8523800631) (lf 8523800631))))) (node (node (node (node (lf 1138823) (lf 2056379) (lf 7969714098252183502870) (lf 1138823)) (node (lf 11476967587) (lf 12080685108) (lf 11476967587) (lf 11476967587)) (node (lf 1432213954964701238) (lf 8855355989767643299894) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 6376087639) (lf 1044959918052671508) (lf 6376087639) (lf 6376087639))) (node (node (lf 13624254603) (lf 3178773) (lf 7305793446681575456800) (lf 13624254603)) (node (lf 1400875) (lf 1089622) (lf 1400875) (lf 1400875)) (node (lf 5436416069) (lf 102262635151418) (lf 5436416069) (lf 5436416069)) (node (lf 135805324288167) (lf 103365233893414) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 10403111059) (lf 3359043) (lf 1153030368069730352) (lf 10403111059)) (node (lf 7583703085) (lf 1144052852877934716) (lf 7583703085) (lf 7583703085)) (node (lf 1695823) (lf 9371972923417646891086) (lf 1695823) (lf 1695823)) (node (lf 7584194661) (lf 1022431477776384068) (lf 7584194661) (lf 7584194661))) (node (node (lf 14698111115) (lf 3457387) (lf 8560262132181328658494) (lf 14698111115)) (node (lf 101717107957911) (lf 9371765743541136310324) (lf 101717107957911) (lf 101717107957911)) (node (lf 14698569875) (lf 9371981942711529554020) (lf 14698569875) (lf 14698569875)) (node (lf 9445818463007429755056) (lf 1153003977508569102) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 1155205) (lf 2089087) (lf 8191246163922941165590) (lf 1155205)) (node (lf 125905692565667) (lf 12214255621) (lf 125905692565667) (lf 125905692565667)) (node (lf 175926021652512) (lf 12214796342) (lf 175926021652512) (lf 175926021652512)) (node (lf 6376104017) (lf 1022439171270885398) (lf 6376104017) (lf 6376104017))) (node (node (lf 13758505101) (lf 3359011) (lf 6789194542823244169252) (lf 13758505101)) (node (lf 24741897609229) (lf 16107217008) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560262142083443769540) (lf 8855365009061525962828) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129454227497) (lf 1022431476434206768) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 47832447000599) (lf 3490125) (lf 140750106329144) (lf 47832447000599)) (node (lf 3959840803) (lf 7600896322462261133356) (lf 3959840803) (lf 3959840803)) (node (lf 131406606508239) (lf 126458467762266) (lf 131406606508239) (lf 131406606508239)) (node (lf 15906676941) (lf 1044959922079203408) (lf 15906676941) (lf 15906676941))) (node (node (lf 14832377997) (lf 3375481) (lf 1153035867104346182) (lf 14832377997)) (node (lf 9076653868811560468630) (lf 8043708256622689763380) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973401673) (lf 1022418279878557708) (lf 5973401673) (lf 5973401673)) (node (lf 2007219) (lf 140750105985038) (lf 2007219) (lf 2007219)))) (node (node (node (lf 204817) (lf 141304291885296) (lf 1153035864151556122) (lf 204817)) (node (lf 88859811120682653817520134) (lf 102263641784378) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681079912863791333380) (lf 1026920778652483638) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 811075) (lf 140754333941786) (lf 811075) (lf 811075))) (node (node (lf 3288473615) (lf 3440941) (lf 1153030367264423972) (lf 3288473615)) (node (lf 130304812916909) (lf 126452763508822) (lf 130304812916909) (lf 130304812916909)) (node (lf 13893197963) (lf 9298140910026889052236) (lf 13893197963) (lf 13893197963)) (node (lf 1080992019110461640) (lf 1044959920468590648) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 3825475609) (lf 3277145) (lf 8191327247407931654200) (lf 3825475609)) (node (lf 11363716796102272647188) (lf 119858310889516) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 44535523156041) (lf 139654083887216) (lf 44535523156041) (lf 44535523156041)) (node (lf 17114718439) (lf 140754334580840) (lf 17114718439) (lf 17114718439))) (node (node (lf 12819112087) (lf 3359103) (lf 1153049061915164752) (lf 12819112087)) (node (lf 833265998702641304) (lf 1144013269855027252) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 52233044189211) (lf 1022405085873045518) (lf 52233044189211) (lf 52233044189211)) (node (lf 8389566517) (lf 1153049057485979662) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1646737) (lf 3227913) (lf 7969822190140798730272) (lf 1646737)) (node (lf 3288670245) (lf 112159246712908) (lf 3288670245) (lf 3288670245)) (node (lf 98530627489893313900199942) (lf 8412643141396086767674) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 134705812644005) (lf 140754333990944) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 14027071633) (lf 3309881) (lf 1153035864956862502) (lf 14027071633)) (node (lf 12819243151) (lf 1135032458745249799) (lf 12819243151) (lf 12819243151)) (node (lf 114912724082829) (lf 13825409102) (lf 114912724082829) (lf 114912724082829)) (node (lf 811051) (lf 122058407960670) (lf 811051) (lf 811051))) (node (node (lf 50031738707979) (lf 3375461) (lf 990910677894529112) (lf 50031738707979)) (node (lf 9002839869819446395028) (lf 9298194935630231552044) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 132505178595529) (lf 1144046255204073558) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303419363537) (lf 7969822179145682452492) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 999887088542466190) (lf 927836090298646572) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 103916399665325) (lf 9372026952319524274228) (lf 103916399665325) (lf 103916399665325)) (node (lf 9224371956933029675162) (lf 140754333843470) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17114783975) (lf 1153022669609173012) (lf 17114783975) (lf 17114783975)))))) (node (node (node (node (node (lf 155655) (lf 13872496543863466164280) (lf 1153025968144105492) (lf 155655)) (node (lf 1318945) (lf 1080958476085460999) (lf 1318945) (lf 1318945)) (node (lf 16980091067) (lf 7600896327959819272246) (lf 16980091067) (lf 16980091067)) (node (lf 6241869901) (lf 1022408384810631188) (lf 6241869901) (lf 6241869901))) (node (node (lf 1138699) (lf 3195149) (lf 855787294031331360) (lf 1138699)) (node (lf 7046897705) (lf 13825064967) (lf 7046897705) (lf 7046897705)) (node (lf 127007486173379) (lf 12482953274) (lf 127007486173379) (lf 127007486173379)) (node (lf 9003056068993060733092) (lf 124807187562532) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1812111379) (lf 3473723) (lf 8560118009296671146032) (lf 1812111379)) (node (lf 16040386703) (lf 1080990363466727526) (lf 16040386703) (lf 16040386703)) (node (lf 114912724033677) (lf 1035941170838683726) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941707) (lf 17181728956) (lf 1941707) (lf 1941707))) (node (node (lf 1269907) (lf 3359079) (lf 140752253845596) (lf 1269907)) (node (lf 34638441930791) (lf 9372080991117006307372) (lf 34638441930791) (lf 34638441930791)) (node (lf 941365585509941392) (lf 8855464095949909688410) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 141303419347121) (lf 1153025967607234572) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 1335435) (lf 1711436586065756252) (lf 1153018271696814102) (lf 1335435)) (node (lf 1351717) (lf 1035926879402246196) (lf 1351717) (lf 1351717)) (node (lf 17114325179) (lf 927841584568451126) (lf 17114325179) (lf 17114325179)) (node (lf 8523604047) (lf 1022407285433204758) (lf 8523604047) (lf 8523604047))) (node (node (lf 7453250302387237781643) (lf 3326229) (lf 8560181050895361425440) (lf 7453250302387237781643)) (node (lf 1417387) (lf 14630469639) (lf 1417387) (lf 1417387)) (node (lf 7047159881) (lf 9298140900131284402234) (lf 7047159881) (lf 7047159881)) (node (lf 9076870068535266394278) (lf 1022431475763118118) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7748434236364146507923) (lf 3293509) (lf 8191327243009885143088) (lf 7748434236364146507923)) (node (lf 11879686289) (lf 8043591158634331406380) (lf 11879686289) (lf 11879686289)) (node (lf 52232104501263) (lf 1135020364117508174) (lf 52232104501263) (lf 52232104501263)) (node (lf 7315693645) (lf 140752723673156) (lf 7315693645) (lf 7315693645))) (node (node (lf 14832378011) (lf 3441009) (lf 1153049060707205182) (lf 14832378011)) (node (lf 135802102669479) (lf 8855274923874838855732) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232775720983) (lf 1144040757646000230) (lf 52232775720983) (lf 52232775720983)) (node (lf 974947) (lf 1153011674090078222) (lf 974947) (lf 974947)))) (node (node (node (lf 122887) (lf 115457101795695841518534718) (lf 1153040261929697302) (lf 122887)) (node (lf 125906229502117) (lf 1026920779524898870) (lf 125906229502117) (lf 125906229502117)) (node (lf 4765294659) (lf 1080963973643943990) (lf 4765294659) (lf 4765294659)) (node (lf 6241853521) (lf 1022407285701640218) (lf 6241853521) (lf 6241853521))) (node (node (lf 9961593089371192508422) (lf 3260709) (lf 1153018272636338212) (lf 9961593089371192508422)) (node (lf 11068532859376786292748) (lf 1106040) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 5167996939) (lf 125358016593996) (lf 5167996939) (lf 5167996939)) (node (lf 108807456308923179341512744) (lf 140752723509296) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 12282175639) (lf 3490127) (lf 8560145035292481929272) (lf 12282175639)) (node (lf 12148170899) (lf 9371783753541599313964) (lf 12148170899) (lf 12148170899)) (node (lf 122609439694991) (lf 126459138850916) (lf 122609439694991) (lf 122609439694991)) (node (lf 1957999) (lf 999917871176597592) (lf 1957999) (lf 1957999))) (node (node (lf 14832607373) (lf 3506553) (lf 1153042464174211142) (lf 14832607373)) (node (lf 66524279136297) (lf 9371873829932193398836) (lf 66524279136297) (lf 66524279136297)) (node (lf 8120901705) (lf 1022425976460066828) (lf 8120901705) (lf 8120901705)) (node (lf 2056403) (lf 1153030365788028942) (lf 2056403) (lf 2056403)))) (node (node (node (lf 79791760605869320014184452) (lf 3162371) (lf 6789149504627947126816) (lf 79791760605869320014184452)) (node (lf 15503532199) (lf 1144016568994218042) (lf 15503532199) (lf 15503532199)) (node (lf 125907840344261) (lf 1144014369366933558) (lf 125907840344261) (lf 125907840344261)) (node (lf 1859747) (lf 103364831240224) (lf 1859747) (lf 1859747))) (node (node (lf 3288604689) (lf 3260721) (lf 7674638259462424887334) (lf 3288604689)) (node (lf 8707709976289488486564) (lf 9060679766) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535388921869) (lf 9371972922318135263308) (lf 44535388921869) (lf 44535388921869)) (node (lf 1080992018976014504) (lf 124807321976894) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 12416393367) (lf 3473755) (lf 936853188714823742) (lf 12416393367)) (node (lf 103916265447589) (lf 138550008840236) (lf 103916265447589) (lf 103916265447589)) (node (lf 5436465169) (lf 119854821228630) (lf 5436465169) (lf 5436465169)) (node (lf 1958095) (lf 1153002877862707212) (lf 1958095) (lf 1958095))) (node (node (lf 10403111055) (lf 3506559) (lf 1153043565162250332) (lf 10403111055)) (node (lf 11585104751532957909034) (lf 9298140896832749518900) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 104576584825608357357961242) (lf 103363623280654) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2023543) (lf 6789122476433113088020) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 548875) (lf 1024123) (lf 8191291198819703324692) (lf 548875)) (node (lf 1319057) (lf 1144008872278605868) (lf 1319057) (lf 1319057)) (node (lf 16980091053) (lf 8412553067204515938358) (lf 16980091053) (lf 16980091053)) (node (lf 1567320846287716428) (lf 124807187431444) (lf 1567320846287716428) (lf 1567320846287716428))) (node (node (lf 5033271307) (lf 3326221) (lf 999902482107449376) (lf 5033271307)) (node (lf 15637749927) (lf 981897977524863054) (lf 15637749927) (lf 15637749927)) (node (lf 1035941177416278150) (lf 131953878499386) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 61029942616103) (lf 1022431475628900388) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 3422740499) (lf 3350935) (lf 972880885416919088) (lf 3422740499)) (node (lf 1071953479747289230) (lf 1144040758250029158) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 121509793800333) (lf 1144027563506188366) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958059) (lf 1022431477373730878) (lf 1958059) (lf 1958059))) (node (node (lf 12550627475) (lf 3178857) (lf 8117459209618201296958) (lf 12550627475)) (node (lf 93696104730989123407855654) (lf 100067638165556) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1728595) (lf 9298194960918998990938) (lf 1728595) (lf 1728595)) (node (lf 132506789224625) (lf 1153035863212032012) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 1597603) (lf 141304224653501) (lf 1153022669743390742) (lf 1597603)) (node (lf 29140078370853) (lf 1144013269854748677) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325175) (lf 9298086854736732602422) (lf 17114325175) (lf 17114325175)) (node (lf 69825364418639) (lf 103364160151574) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 9887797105876965343236) (lf 3277079) (lf 8191291205416773091360) (lf 9887797105876965343236)) (node (lf 1400995) (lf 15301640199) (lf 1400995) (lf 1400995)) (node (lf 15638012103) (lf 9298185936127558189114) (lf 15638012103) (lf 15638012103)) (node (lf 62129454243941) (lf 140754334040102) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10182836929063844724740) (lf 3227975) (lf 1153049059767681072) (lf 10182836929063844724740)) (node (lf 132503030833321) (lf 100067101294636) (lf 132503030833321) (lf 132503030833321)) (node (lf 100949364644899552838074382) (lf 15301640278) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7315497005) (lf 1022439174492110918) (lf 7315497005) (lf 7315497005))) (node (node (lf 12684845197) (lf 3539313) (lf 1153040265016705092) (lf 12684845197)) (node (lf 135802505322647) (lf 8043699249423435006004) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232641372183) (lf 1022398488668962828) (lf 52232641372183) (lf 52232641372183)) (node (lf 811059) (lf 7010591488410552565774) (lf 811059) (lf 811059)))) (node (node (node (lf 1171591) (lf 141304358756543) (lf 7969714100451206758426) (lf 1171591)) (node (lf 8412526040113556504708) (lf 100064618807350) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14161584323) (lf 8412697182392592056374) (lf 14161584323) (lf 14161584323)) (node (lf 1585318752055656528) (lf 124807187480602) (lf 1585318752055656528) (lf 1585318752055656528))) (node (node (lf 1171595) (lf 3227943) (lf 7969822192339821985828) (lf 1171595)) (node (lf 103915460059301) (lf 16912539772) (lf 103915460059301) (lf 103915460059301)) (node (lf 6107521035) (lf 138552156323916) (lf 6107521035) (lf 6107521035)) (node (lf 132506789404901) (lf 1022421581366280248) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1677910037) (lf 3260753) (lf 8191246182614638837816) (lf 1677910037)) (node (lf 12550824099) (lf 918828890037256236) (lf 12550824099) (lf 12550824099)) (node (lf 8781650092566125297862) (lf 139653278580836) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523735143) (lf 1022439175968505948) (lf 8523735143) (lf 8523735143))) (node (node (lf 990895282853200012) (lf 3375485) (lf 8191327260602071187536) (lf 990895282853200012)) (node (lf 8120639513) (lf 126455917625396) (lf 8120639513) (lf 8120639513)) (node (lf 14564262040) (lf 1022439170599796748) (lf 14564262040) (lf 14564262040)) (node (lf 1728691) (lf 1153035863346249742) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1646727) (lf 3326211) (lf 7305703374689027883040) (lf 1646727)) (node (lf 15503646887) (lf 13690830855) (lf 15503646887) (lf 15503646887)) (node (lf 1026932878448541828) (lf 918836584336949306) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 64328477483045) (lf 1022425977802244128) (lf 64328477483045) (lf 64328477483045))) (node (node (lf 10805715087) (lf 3391797) (lf 8560118003799113007142) (lf 10805715087)) (node (lf 8707709976289488437388) (lf 119855828107354) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 51132458639373) (lf 1144026463994839116) (lf 51132458639373) (lf 51132458639373)) (node (lf 893003) (lf 124807858847814) (lf 893003) (lf 893003))) (node (node (lf 14563877013) (lf 3318163) (lf 140750643232836) (lf 14563877013)) (node (lf 134702591025317) (lf 94566053756972) (lf 134702591025317) (lf 134702591025317)) (node (lf 62127843418129) (lf 125352379449430) (lf 62127843418129) (lf 62127843418129)) (node (lf 13577312605488510992432) (lf 7674566187574735667212) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14966546575) (lf 9060679685) (lf 14966546575) (lf 14966546575)) (node (lf 94905178124557991190806554) (lf 1026919679140855860) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 122610379350227) (lf 1022425976594284558) (lf 122610379350227) (lf 122610379350227)) (node (lf 8121147447) (lf 1153009475469443092) (lf 8121147447) (lf 8121147447))))) (node (node (node (node (lf 1204357) (lf 2072827) (lf 1153042460818767892) (lf 1204357)) (node (lf 2886000675) (lf 918833288956182580) (lf 2886000675) (lf 2886000675)) (node (lf 8523341883) (lf 7600977392753112088630) (lf 8523341883) (lf 8523341883)) (node (lf 16980353229) (lf 1022435872601735188) (lf 16980353229) (lf 16980353229))) (node (node (lf 9597722763) (lf 3260687) (lf 8117423164328507850784) (lf 9597722763)) (node (lf 12416589993) (lf 1135020364855738446) (lf 12416589993) (lf 12416589993)) (node (lf 5436416071) (lf 981886979388653626) (lf 5436416071) (lf 5436416071)) (node (lf 108203214782563847118798886) (lf 140752723410980) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10403094675) (lf 3473729) (lf 1153025970023153712) (lf 10403094675)) (node (lf 1450033) (lf 138547525812344) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898132620) (lf 9298140911126400680014) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1663147) (lf 140752723623998) (lf 1663147) (lf 1663147))) (node (node (lf 12550627475) (lf 3342697) (lf 8191291221909447508030) (lf 12550627475)) (node (lf 93696104730988573316399126) (lf 8855256909476329340980) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6107586627) (lf 1144034160576233562) (lf 6107586627) (lf 6107586627)) (node (lf 8892402629997261095088) (lf 8191020979543525720078) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 172037) (lf 9445872513900345000124) (lf 8117423158830949711894) (lf 172037)) (node (lf 88255274378863047984037892) (lf 837769595309211702) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228259873) (lf 125356540198966) (lf 4228259873) (lf 4228259873)) (node (lf 17114587343) (lf 1022431474689376278) (lf 17114587343) (lf 17114587343))) (node (node (lf 11610988683) (lf 3195163) (lf 1153042461624074272) (lf 11610988683)) (node (lf 12550758539) (lf 15435874311) (lf 12550758539) (lf 12550758539)) (node (lf 14564335817) (lf 1144016568390189114) (lf 14564335817) (lf 14564335817)) (node (lf 66527500755017) (lf 1022421580829409328) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 12147957909) (lf 3375437) (lf 972880885953790008) (lf 12147957909)) (node (lf 3959857203) (lf 819749698234925100) (lf 3959857203) (lf 3959857203)) (node (lf 122609573945543) (lf 16912449622) (lf 122609573945543) (lf 122609573945543)) (node (lf 16175177933) (lf 1022435876628267088) (lf 16175177933) (lf 16175177933))) (node (node (lf 12684894357) (lf 3506547) (lf 8117504250012521594950) (lf 12684894357)) (node (lf 9076653869361651925142) (lf 9371864822732938641460) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215052822) (lf 1022407284762116108) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056437) (lf 8191183109130111352846) (lf 2056437) (lf 2056437)))) (node (node (node (lf 139271) (lf 9445881521099197104318) (lf 1153022670011826202) (lf 139271)) (node (lf 56628540137507) (lf 927843786880041018) (lf 56628540137507) (lf 56628540137507)) (node (lf 1613893) (lf 9298140897932261146678) (lf 1613893) (lf 1613893)) (node (lf 1859683) (lf 1022438072027676698) (lf 1859683) (lf 1859683))) (node (node (lf 1187857) (lf 3244331) (lf 972880884611612708) (lf 1187857)) (node (lf 97318390243469) (lf 17046757502) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758980235) (lf 8412697194487219961932) (lf 13758980235) (lf 13758980235)) (node (lf 132506789404841) (lf 1022435875017654328) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 2214797333) (lf 3473751) (lf 8560226100085774745656) (lf 2214797333)) (node (lf 31339638464533) (lf 927836089292013612) (lf 31339638464533) (lf 31339638464533)) (node (lf 8781650092566125265038) (lf 139653412798566) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17114734831) (lf 1044959923018727518) (lf 17114734831) (lf 17114734831))) (node (node (lf 12819112091) (lf 3473789) (lf 1153042464845299792) (lf 12819112091)) (node (lf 833265998702641304) (lf 139650057355316) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 14564262040) (lf 1022398488803180558) (lf 14564262040) (lf 14564262040)) (node (lf 8121131109) (lf 1153042460416114702) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 1646725) (lf 3383707) (lf 1153018272367902752) (lf 1646725)) (node (lf 3288670247) (lf 1035940073541779532) (lf 3288670247) (lf 3288670247)) (node (lf 56630151028807) (lf 113262180548666) (lf 56630151028807) (lf 56630151028807)) (node (lf 107598678076771388835266596) (lf 1022439171941974048) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 11879456909) (lf 3408183) (lf 8191246172719034187814) (lf 11879456909)) (node (lf 12819243175) (lf 1035953265466703879) (lf 12819243175) (lf 12819243175)) (node (lf 100344827939107644646129676) (lf 125358150811726) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 909387) (lf 124809066807384) (lf 909387) (lf 909387))) (node (node (lf 7969822190145161576596) (lf 3473761) (lf 999913479102775376) (lf 7969822190145161576596)) (node (lf 6936804533563976614036) (lf 9298140892434703007788) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 114912858317001) (lf 1135033558256894038) (lf 114912858317001) (lf 114912858317001)) (node (lf 141303419363561) (lf 6789140486433576091660) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14966841495) (lf 837764097616855084) (lf 14966841495) (lf 14966841495)) (node (lf 9224227824150619963546) (lf 1035926878395613236) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122610245066907) (lf 1022439170734014478) (lf 122610245066907) (lf 122610245066907)) (node (lf 7986798679) (lf 846777894947979284) (lf 7986798679) (lf 7986798679))))) (node (node (node (node (lf 1204359) (lf 2072701) (lf 1153009475603660822) (lf 1204359)) (node (lf 12013838499) (lf 12080021511) (lf 12013838499) (lf 12013838499)) (node (lf 12819325111) (lf 918834387595395126) (lf 12819325111) (lf 12819325111)) (node (lf 6376087631) (lf 140752723279892) (lf 6376087631) (lf 6376087631))) (node (node (lf 10403045515) (lf 3195157) (lf 8560172043696106668064) (lf 10403045515)) (node (lf 3959791659) (lf 704519) (lf 3959791659) (lf 3959791659)) (node (lf 5973286981) (lf 1135009369000951866) (lf 5973286981) (lf 5973286981)) (node (lf 128108608413863) (lf 124807187578918) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 12013723795) (lf 3178821) (lf 7969930285327948841008) (lf 12013723795)) (node (lf 62125695672337) (lf 6715425585324827770924) (lf 62125695672337) (lf 62125695672337)) (node (lf 52232238784583) (lf 1035941172046774350) (lf 52232238784583) (lf 52232238784583)) (node (lf 8389533805) (lf 1022435875822960708) (lf 8389533805) (lf 8389533805))) (node (node (lf 14698373275) (lf 3260781) (lf 1153040264614051902) (lf 14698373275)) (node (lf 105015777091751) (lf 7600896326860307644468) (lf 105015777091751) (lf 105015777091751)) (node (lf 119860928987282) (lf 9372026978707803340900) (lf 119860928987282) (lf 119860928987282)) (node (lf 974965) (lf 1153006176531857422) (lf 974965) (lf 974965)))) (node (node (node (lf 1220741) (lf 14093884496544902529118) (lf 1153030366324899862) (lf 1220741)) (node (lf 125906229436579) (lf 12214902838) (lf 125906229436579) (lf 125906229436579)) (node (lf 175926021586976) (lf 138550679928886) (lf 175926021586976) (lf 175926021586976)) (node (lf 6376103969) (lf 1044959918186889238) (lf 6376103969) (lf 6376103969))) (node (node (lf 13758734477) (lf 3457315) (lf 846773497975144484) (lf 13758734477)) (node (lf 26941055082509) (lf 16107044871) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663051) (lf 927853681478058060) (lf 1663051) (lf 1663051)) (node (lf 66527500738633) (lf 1022435874480783408) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10256632912558071889926) (lf 3359055) (lf 7305766438277950718008) (lf 10256632912558071889926)) (node (lf 3959840787) (lf 102266124582956) (lf 3959840787) (lf 3959840787)) (node (lf 122609573945487) (lf 131956025983066) (lf 122609573945487) (lf 122609573945487)) (node (lf 15906676909) (lf 140751447810128) (lf 15906676909) (lf 15906676909))) (node (node (lf 14832607393) (lf 3408249) (lf 8191327255104513048646) (lf 14832607393)) (node (lf 1515577) (lf 8412643138097551884340) (lf 1515577) (lf 1515577)) (node (lf 8120901719) (lf 103363489062924) (lf 8120901719) (lf 8120901719)) (node (lf 2023651) (lf 8117423154432903200782) (lf 2023651) (lf 2023651)))) (node (node (node (lf 335889) (lf 17249059068) (lf 1153040262198132762) (lf 335889)) (node (lf 10847144912192706764806) (lf 981886982408585274) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 11953940559313576148996) (lf 8855473083357955145782) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 811043) (lf 1022407286104293408) (lf 811043) (lf 811043))) (node (node (lf 5435957263) (lf 3457325) (lf 1153035864822644772) (lf 5435957263)) (node (lf 103915460010125) (lf 126452897726550) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698504387) (lf 9371927886321861476428) (lf 14698504387) (lf 14698504387)) (node (lf 1080992019110461608) (lf 140749837197368) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 5972959257) (lf 3342681) (lf 1153040264211398712) (lf 5972959257)) (node (lf 101716973740197) (lf 125355869110316) (lf 101716973740197) (lf 101716973740197)) (node (lf 5436465229) (lf 16912449656) (lf 5436465229) (lf 5436465229)) (node (lf 16040911055) (lf 5903597691702104670220) (lf 16040911055) (lf 16040911055))) (node (node (lf 14966595735) (lf 3383707) (lf 8191345279398627213400) (lf 14966595735)) (node (lf 101717040758936) (lf 8412697181293080428596) (lf 101717040758936) (lf 101717040758936)) (node (lf 51133398278171) (lf 1022407284896333838) (lf 51133398278171) (lf 51133398278171)) (node (lf 7852564533) (lf 5903633724897170210836) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1384601) (lf 3260681) (lf 8117396142730743578656) (lf 1384601)) (node (lf 3825541157) (lf 1135019265344110668) (lf 3825541157) (lf 3825541157)) (node (lf 98531217785703672605851654) (lf 8855364999165921312826) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108474179749) (lf 1022408385884373028) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 14027202705) (lf 3326265) (lf 846777896827027504) (lf 14027202705)) (node (lf 16040583345) (lf 1135032459483644004) (lf 16040583345) (lf 16040583345)) (node (lf 121509793849541) (lf 138552290541646) (lf 121509793849541) (lf 121509793849541)) (node (lf 614443) (lf 124809469460574) (lf 614443) (lf 614443))) (node (node (lf 1270046982567772170) (lf 3391845) (lf 999917877149286488) (lf 1270046982567772170)) (node (lf 9002857884217955877012) (lf 9371981911925203976236) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 132505178595473) (lf 138546787582038) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507191877809) (lf 1153022669072302092) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 999903581619568790) (lf 11543814188) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 12685107381) (lf 1135006070466347060) (lf 12685107381) (lf 12685107381)) (node (lf 9224371956933029609626) (lf 1022399588717477908) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17114783927) (lf 972880883537870868) (lf 17114783927) (lf 17114783927)))))))
set_option maxRecDepth 524288 in
private def p40948 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13c029830ea6a3270c47c534f8fbe4d364e189b5936a1eca477c9d311dd22464e58890a697105c20c8c14a4fb1fdc2d8927d0d29221e4e688869ebb05cc79ac0fb01093abe7ae8eaf0d263cd29a4c0fd01094d1e3048d3aa68b18ac3168d04a687019c11b9341918621ea43fc87f025a2684451533f90fa26ec4a6533d809e0c52462c9bb11894cee0798084a3fb47f421d533982ea021299bc29f07d54cd619493338eb60c42998c15302c216ca997c3eb121617b2996c45309114cae40d876309b621643e085faa62b206c2ff85fd0e1a4c52994c18b240b100c902532786a20d3c95352b790321d9495b490b9216246c4b5532590321ff43ae8852a647205420d8978a6430a7c1508234a5df4bbc42949559386255298fc97b128d4c7607f8084a637246c485498d9356263293bc815083649da4eec9dd1202210640888410f560f9a98cd231139d4c5e3b7831706194c563e08858a627205420a9276a623164430e85e4a61f03fc2c6930d81060cc2985c9d312e524fe4ef893ea4ff196c93f53098fe21d3c41f53078e221f2c300529f88f61a52411c823253d4c16203930383160ac440e842507ed4c0636f92ff852e0f8297ec5790aa54bee2688510a5f312d404252f78e6a218a45ac9cb116949869308066a3e7207438b82b5056e47ca47ec96f11f94bd62c885b2a5e71a7c371487790ee2362978c7370f254bbe3e183f2933b1d2c41f4701933a1c02976c75b06194aa640e87cf069e0d449548602a5d720742fe87cf07f521c643889d0a5d315843b85291902613143959290a5cf0ac438c52e5a54e1c62967c2b1259d4b8e26892e181aa155295dc18b25754b7e40e82b1084e1d941f987c310b14b76158840325b71d1405f82eaa5b3277c4b0529f902617a42f386f7253d21164088844a5af25cc32952d58ea62112911c81d24454b4e3ab8856a5a327444e98912a45748ac49f49798fea210a411c80f13ba278443b8871139e258c411487390e625e2411c5e90bce1bbc3d18822a59f062c40e842907f61f0c96452bb903a0d2421083f48ba31cb495d883e8b9b173404085d0a59b20742148858a597207421283faa5932074214876510b14b1e4d18770a58b1d6438c52c389ba136401852c19022208c95fd283257b20443f8874f10811a6632d8698a5774a0c41452b990b6214a95bc42710a54ad62168852a5670a3c1448682933321dc4cc870092d321cc4b452b18e56182c957c62d10224ab441189cf10ee25844ee9218a55b18b4265875310221e7c3d1883f0b121792955c9d312c54aa626f8030a54f135c26980308b1316244b152a5814a11540928030a5470c743b752a1a502278a94fc7a9107d4a76332866700614a6e3f9862f107d4a664eb893b935624ea94bc76f252b27444e989a4a52747ec4d1529193c221c44b189dd10ee273c30588230f461792947c74b251b2044420528b863a1dc2936c81d084a0ac493652898cc21f8439d8682a50f2074936528581aa0ac42128310a50749a44ee52819386262a1edc3db0e0149fe23d8698a4fb26344d58956a4f71c044b389ab133949e605f82eca4ef0ce41f3483f902220fa93ac55b0ed949ce2f284f512c2277c49b527182ea0f82937c92b131d49b60c583faa4d72584934c9df139d499e3b08270a4cb045409c52638ec248f2930c9a110fd497e1a687d102420eda1c0c44b09150dde0208289043609320c2c3770f7a0e020c1c1850016060a08cc11b02321f4292ec34307e547be1a083b6a1ef20048f750a3a29e09e487b50a1a142428c24b90aaa143126425190a0a4b700fc0b68084a4931a7c2579248a4b3086c12582490fca0dea92bc21b0495429e02a845109a2122284fc28b05120b9a84ed09d214e125484f509d8936128484e45438a8611442445255895212ac28852538a8647b2922c2a724894946007800108b549260299248a0cb0a141409064a49f014c1468084a49b0a9c3a2924b89aa1c62924c271005e1232923c4ab0a6e162a922c761061d490e02a84af0109490616d8330a47f06d40dd837e91872734461401980a6006291ec28900a6086c138401984e20064042492b939624aa91dc8170e761f8441a52398972021291bc9cf10ee24044d883e70dfa1eca91ac6eb0de21ecc1f389b513862412919c0790b9d06763b38558833306640ce8030a463277c480522f90220ce43fa83ef241e2102916d2150c9d48ae4ef89708b1321c44f045858b0a01f42c452298abe130427a51f1a3e2180a913c55f0ca5489615380d506211a063308680a4470fd41fb87bd0e1220ea910c8ad1376225290fc227243b0c5c162521b90361354300521990221d4c265883f0f52179290bc8170e82135441d87bb0c0124664f4843f10eb21d448c5215a3f625c2909c8290de20f9a908c7dd0e5a2092905c3e90f4a482a907c9e11207274c481520d8abe193a905c3eb0de22092904c4b50dc9481e408896112c621dc43889cf13c2208c374883ea40b0aac1fb499b8e0227841edc9d313350f661ed807f07b1480e3ea872b104948062df87ed23ff1f641e58808a3fb24448fdc9df13b947e63968828a3ef21cc4f351f58c021f3c1fc51f38c0247c62cd859d006147be331876104de1aaa8f6c451092147ae3ff8858a3d3188c260847b0a511b7e03c807f06611b7636e80830dbd) (q (ReplayFast.packedGroup 6 0x4da291ac815265d48be40992728ba3203c2e8521985260f72909c80f2425482e00e9354a3f3196c93e51f1903647c28fbc04124b11bb63769234a3eb203c90551e98fee4a7a79ac81925dd277e40e91f493a718b490c49cd883648ba4e5c75123d1270e32d91f69383206495a49bb903a4dea4dcc04926b526de32d936a93630a5c79a49ab902249a24d4c0392641268640a9336933f204c9884997901e47e24cac74524f1264e40c92b892f320444bc4987893e49424c0c0f724810fae40a83ea8ce7196433946958cb61a5211bc039046d08e601c8238846b00e411a445d8076117222dc03b08b5117e01d845e816300d405840b3806a02ca056c035015902be01a80ae816b00d405a41438092050a0a0c049028105160248144827f012409f412f806e04ba062c0470189031e02380c68197011c065425b8096096a12ec04b04b90966025825884c3012c1304133806e04ca230c03b08c1097e025825e826300dc098412d806e04b223fc04d08fd1206026848088fb013423e4483809a120a421c81110851a5e32d869691b7274c46d493993a624e24bfc9d312fd22f64ef88bc8893277c224488193be22024bdc9df130d25464ef89508e632684398486d934221b2492c9a11249231e4d088c69117268444548e79342239a44bc9a1112d253e4d0894e92632684498486b937621aa497c9bb1325248e4dd8922919f26ec46748ad937622b2450c9bb1141246e4dd892e91eb246c47a48e1923623824acc97b12b124f64bd893c8e0326ac3804219935608624b7c9ab135125b64e189c091e3270c478495f93862602487c90f12d924a64878928926b243c4cb4921921e257a48ec90f126923a64b7899491af25bc47448d192de2342464c96f119121a64e6886891ab273449048b7939a22da152c9cb0549219e4e588669197272c46547b393721eca45fc9b70f6522f64d887b28e63267c3984449923a1122152c8d50549220e46b82a4843322fc10c4881917a0862033c88300cd21ee440806690f321ec033486f90f2019a009c86f002521b6436801290d721ac009486990d2004a9dac9e9108d258e4f089d312c617b296ac81125a90f9e40a83e687df20541f743e9902a0fa21f6c81507d920ae407882a9053203c4145203901e480a423c811108d17a640985e88bdb204c2f645e5902617922f3c8130bcd17ae40985ea8ceb196433a46778cb219da298c0550a614dd640c9374a6e7198c9b949dd8e6e2772996c0552659481640e9204a65320749945335854e4cd2969c81925a54cae318932aa4cf014c93352b38cc24aca932c03f24c90e0602a8380a50b1d9c942529b8ea64a6a92ec81d24b9494e02a92528a8701542a152578512495a924c28f249109c60298270891b0154246449180aa1242245c0550915122602a8488891f015424751ed80aa47b242ac81910a9214e40c885290af206442b48519032214242cc81910b147ae40c91ea8497010412545ff903617fa2fec81b0bf90fee40e83fa8c07206c30145fb903617ea300c81b0c01485e3089216906f205c41b42258cce0892355c6630d55052e028814a818300f40604139807e04e2341c6610d051a1e33086868d53198c35446a78cc61a9a352c6630d490926020824884a30104128424d80820932127c041049d11ae021846a88d3010c234446f808611ba236c04308d911c6021847087e720741f943f5903a0fd21fbc81d07ed0fe640e83f8a423203c90846858cc21a12344c6610d1120ee40b883a9073205c41c4835902e20d2419c81710654e9640793a4a013010480453818e724e02983c81b260d219e43380128257019c095889f10f54ece246866508a61f429d8c7d1024e4eb29d7d09122f619348c053ad8e261c44053929ca757424489e843922214ea622a84e3004a167a8fbc74f0d2d251e40887530a5a211c8fb89468a6314c4228848aa74f0bcc17883b4a74b204c40a8ca6a7471ca411982c4a74313042af852ca6ab00a426e9354a73f137406880a6a73b05d41eb500980da00841264f97a01e3e5c2919008a617014402983bc93bb1d642bc879893a34c2c4e84901901e277243bc87712014e6e3ed8725104b203c41248f9938623e41c853998d5a0c5c3ca539786b20b149cac8f311bf26ac46f5393a1b240041ab913ca72300fc020938f9c1e3a1c1ab8ecca71b22d40bf4827901e209a9c5c2cd0e3149a62c8862b0bcd2776412926913b925164d58944a71318ac41f538793b621d421d52bf901e4afc4125385866e0d621a9c3530fa1260e1ac8983135623ca9c1c29f26254e0601e804106520a9c17448dd9302270c46e49b59386163c4da537f85fa3c529bec2751d554d769ae8066a6f70bd417e83faa6f3019c9ae80b4a6ef1d6c158841f06294dd63ab8852a6e71d543535371a46224424b0c96113be25c4327498b9316270c4a1536f88060bb29b6c9ab1305032602380c8a6d71d3c34a487d937621f4033533fa67e019a9a0c067268208d29b4c7db0e4a19641be82270cea20949b3c981138627529b2c167010922a64e588a8a6c726344b34f3582e23cd24d9c9d313661eca9b0c609255d4d7e2d48a8c90ff21fc033489f939a227a9aec88710f54d6e08281409ad7187430f86211a1d34666b586231a314d6631286271a054d5e6a18607199d4d562468558a6a7) (ReplayFast.packedGroup 6 0x235e43d88d706451aee32691e28d6b09ec025803904261ad412d88cb118221bc35d8236ab0f552c46055859252223aac1c0832989560607f858caaff142c2c6557d81f2162aabdc13f2af3004412c5577aad604b2abac18d0bf950de3099436aae712bc24755718e061c3428b556f96ca16fc5ad556d8e8a51e2ab5c929114d55a60b985d4aacf44ac0dc8ff4a77710c49dd5565a022558e083951aa687244421e46b580721ad43579342aac3020c03d858aaabf126c43e555d8e3e556e3ee8824aab320043b0826f0d4d555e383871705cd55563a195538fc620eaaa8c4fd0a1a1c621ddc27f007201240a9926087670eec3e183b2aa9f056c08285a9028555363b38554aa97232c12d54fb81da53ea091c1230fa15526082812caa8f087c12655458cfa0932aa1c12f001602b2aa0c02d091954fe24985d6aa7b19fc236553b8a761222a9cc50308d154de083812caa6b221c46655338a6e1222a98c8ab2a5f227c096552d820a04b444e88a9137154ae11c952984ba549e46588c0aa4b232445255238716084c12e551d81125472a90c887112552ce09794b302815476063951d1125547e0868181028222b445c551d910e02baa8dc08b015a54660c09517916a2212420d1fb24622102a8ac9131222240c8fd8840aa271f343df83b8aa232054a878701120e2794420550f8f4e1ebca86d28d2a17483c1f3550989b618cc301550785220932a58d2c329615416149824aaa070cd41e08358aa030544a70810d29ff22544568140a5f3010c97c54fd8cfe11c2a7dc097018153e63048d3ca9ef25b440354f592b2271aa79c7df0fae2f4aa78c5911a8553be3f685bf0c3a16c2a76d17f22e6191484554eb8dd24a32a74c8bd1379539e3d583e6a9cb043409f54e382da0da41f054e18122031aa6fc8ad027d53762518f3ca9b705b41bf54d983f2153aa6bcf2b1d521a4c7a554d590f623a436654d38b223512a68c7eb0faa201c4e289bf131a21c434a86e91049533e1d0816707bd533683a91250c9a4482a65cd610fb22f5aa64c7f1257a4a844db54c7824e00c2a62c08107bd49a62549268a98725b44f154c1842608d2a5fc0c70122388aa5ec2d7049552ee332848ca973457c2199128a96f4a0c41454a186925282a5ac12f2967227c45554b18ebe1c62a57c8f106b552b61a483b6a887109ca2154ab856251c2a54c28124c14ade21382b1256e1f0c1fd54a78faa209aa52c88b1145528e19b83e8a943107ca4fc2b107f55276229859e92bb49844ae549b8fd2210a4aec95d0b95526669985bf1ab1525e3f98842a92b09bc1de54938e5620a2a48c7a90dee1792a47c2ab08060fcaa46c9e713b2211442186e90f3e20aa638cc7f0abe31c2a45c743106952261a487d0a90f1fa4a35548584661f7c33a5483866a4d32a40c7ab108d51163f188349e6b511479a883493831ffc3b289c0a8b7516c1f6547f854e0baaa3ec2a7062151ee3f287d0a8f30a9c38c547784660d62a3ac24706fd51ce1ff8343285151c61ff925ca8870ac495b94430f8606cc1fd546f878a2022a36d2c30e314f363f293cca8d720ac9418842a8d31cf4a33c7e50d011bee37d85e4a8cb1f74396882aa8c7025c01854618e564d6aa2fc2470d055176252933e8ff3196c3fc934ca8b71bfc2f453d5a77e4f542d9545992da2022a2bc5b3070a2022a2ac87d1129514e041945180fe175aa27c4730b6d513638b82eaa8971644699544991ea1ecaa23c6ad0d053cd638187091e6951163da87bd10a61c3c1f954438eca0ac479a5441a4d617a2a1fc17107bd50f603c858ca7cb100c9f242e185c21c62a1dc2470e7e1a22a1cc401107550de26a941ca86b1d0c207883aa8670654911543192da2412a17c4d50c261802a16c3430fa150ae4e88650a8530ac41fc5427894a0a1c99fd33f0ae950961e5835aa8471c943ed882aa843185c41d5223880e488aa0fc44f08d150763a280bf0a2d506e3968824a40f481c2f286ef0dee20ac941883ea8330a741f754178b7e1942a0ad1fb0bca1bdc41f54138d5a504623986a4a81f25a42f3540da5062092a05c7610d49502610f8248a80f112c244532f8c1a4edc2af932f13b150164ac88bea8071d743fe84ad09761a92a00c75d0ffa1aac352828f0dcd4ffe85890a90a463e929fec92d11aa11729fdd2ab0bc94fe622d892900cd4fde39d87e110654fd68f4880512f725ec4de53f3a16642a42d4901e88cf1cf42338680a7e30ac418a53ef92d222fa9e1c73b27854fb643889bea7d705d42eb53e985361b829f3c7d70d62201a9f2c2ab07f14f8e14d86e4a7c30ffc1fc53df852e0f5a9eec87b27b7234412c53d986220c4c1578270a7af16c49eac95512c94f4e13d887ca7a30ac41f953cfa6b617a29e6c24706f14f2e143827913854f264348892a78f050c9e2c8a910dd4f0e3f08680a7831c1c41953bf8c0e13144cf53bd8c0e4bba9ddc76510ad4ee62af91b8a76f18349bdc72b10554de693588269397157c4e5536b8faa4da6395860b26224d6e935882aa6ab25144b353378c2e1d0441c532f90e6193a990c7410c2e20ca988c5910c164bbe26285e4a5830a4412852b985321b8295ac4cb0bc94a7e395860d258149f62df8804a4f30a643725273928625542d845518e1a1542934c44b091949663588804a4a300d49bc5241901e))) (q (ReplayFast.packedGroup 6 0x5b2604580acad8f19843339506ad8b05bc2eb56c381d603746f84bfb83c60c525fbcbfb17ed5b06779864d1ded536e1ec94db07bd5afe140827b1cfd5af601d80391d155aee25284a11e394d061099340ad6f5adc43c56b981c203a46e45543913e550ab5bc89f02655ad6287846ead0b5a1469a56b3806e00ec70856b186da5952b57cf3d0c9a3d2ab56c04b008e3782b55c76b11ad3a6674c8ec504ee3aaa74cc28504f63a62b54c4ad29755a9e7a48e731cee19047384f499e923cdc3218f3a9e9319343228f48ad4b385c3268e14ad4722bc0a053e98f1e4fa26ffce130b5237fab50c07b00f20f82b4fc08101060f82ae4c71d2b915a7633086631ab25a6e6a586af1aa55a666668cc90d62331a5fdc6af17f55a5e06c9260ad2b1984331969385361b8c04083e0acab19843339654ad233b6c4018f44ad1f48c4476568d8ce239b2b45c15102815a2649288aead0f01340248e34ad0b19843318d310d6234bab41cf5b1e9a200c7705681909e218ab3fc3cb176159aeb3e8e752cd639cab3ed67d0c9a192c7a2567d9e72192479b567b8cc2199c14a824cacf31874b3bc5910bcd59d6330866508d952ee33194baace73d347a0864d1cf559c6281966f896211aa197c32f05361e52b36c38b1c4959ae3238e70ac9700fcb2556698f7e1f3421583b6accf3a5470e83571db9599625880f90a0e1632b31c6af1aad59864f0890307d1597e76e84391d89597674186711da1596e73a8edb08723b02abfc0f92afd596607c8586acaf232c437565585260932b29c7df0ce20d62b28ce651cbe0d5c701564f9cf63b8421c8ec69c7b3cbc7a485a91c7959361948794ac97045c04c929cac9312e43c780ff0b15591e20796458fc220eab21c7630c6e47aa9b8c41527064dc421f56418e961fa4946545f8fca517ab1fc625192d1a8602486a11f3958f63818709062158ee1bb962f25e71cfc3404aaf82d2052a350c04b1f5601347e386a1155e0e947dc963d2c6e3f4c97984af2c754bce3f2804b1f5601347e392f32c7558f60268fc72c7a58dc7e9563da4ca3e640258fab155e0e947dc86a100963eac50f83571f4e0ddc33e963bac763f72979c28f25e558e6225846c955f012c7d5804d1f8e49247ee96391fa62abc0408083158a200c1ef8fb8955f58e47e9804d1f8e012c7d592491fba2abc0a581672c792abe350802d2c7e1f942368fc3158a2abc40186711f720dbc7d3563f80963eacacd963d9f7258ee4018ac4ac730134b1b8fc68d4301347e386a12c6f05a4b19c4ad0ba51a8e26d85548d431a847d2816500963eac0268fc71bfa37ecb1996370d4656aab1bc04b1f5601347e39635005a00ac1388083091958d60b2814aac671a847d2804b1f5601347e380511bfa37ec1d683b107560e947e0925f0fa23ee4229859f0866077c7d696332766124425584db05f61552b19c04b04de3eaa350c6a11fa558c614682708d43012c7d5804d1f8e37f46fd864d0c863f3c7ed84ab0a6e54cc2a1848f005a114c34f86a10d461f441d5814b00f2491c2c387370f2a0bc4b12526582c64992b17c21b049153be2c894eeac5b1a2414a8680ac571cf42328688ac531d1417655bd8fae56f2b13c0f701fe1452b12c7890efe1c62b11c051009e081215bc19f25520ada365c6cb11d2229215bc19f056e0fea954c7cf25510ade38b82b5056e47c2a2cc41912f20f14a2c89e2ac43108c8f5561f853605c41f0561d8fea4a32ad9d5b3137909461498250ac37225c45d479d8fe616443ce5619a81a20fab0bc2332891513e2c89616a40f10d4404479d8c12481a3cdc79d0e061e6a8f4c65b23d117de09d944e8bdf1f3c2f785f723e60feab0bc6092c2b20ac93592b4ac271d8c31b92ccac23506c94a92a2ac1f1fb430485bf2c1b20acb05d3ed10094fd63a6865b0d664fd2954c60309c24aa29c4c7f3271158262608528ac0f1ae44025489903a5222b02d31b13d24a32b01c8711049580642d8834ab7f1ca41e582332b7d57fe20c928cabfb1abc3a492a2abf756ec40255f9900a57de4bd8694abeb0d1c08c837eabe74a3437c83e6abe3201caf7c96d134d57b618e82c4abd70f2c9c252a38e464a8aaf4c6cf0eaa1e4aaf3c3cb066e26cc4df8806a893540c19a9448abcb0a5412855e3866a22f2af0c74b082e5442aefc417053e5432aeec609256a576e4b489d9105157661e284152706575e9b8843aabab20643ff95d386821f42ae8c93d1359573e18e843aab9b0a7c1f355cb8d5a0c5c3b755c98e961fa435c95af2519571e3e18378ab6b56d44f255c5848e1cfc173497f92fe2692ae1d4f713c5570635c95bf8cea56ec40355bd8d7219caaddc97f137d56e61a3813506f556de17782eb04760ab401855b592de1dbaad9d1fb107d56c6949883ea8bf1cfca2f55afa5261db2ad6cb5d0c122d9aad5c14b023f048408f87d0ab5313443b3956c9137247444d55a78ec20c32ad2d59910dd146e082812e8a27146c3838512ab470d3c15a83f8ab431254223812d2ad6116aacfc69304b5567600280aeab37059c14683a507b95666454813e8cf300d4072886e8a0b19e4282846aab2f038401a8049020a21faacac7090e2e145aac9c987015d56463c087790e31563e1b68138ab1b1f94344558b923a22ca2abc12906ae0df45e645518aa2155aac4c75d10b1) (q (ReplayFast.packedGroup 6 0x20e2c02c20f041a0212c01d23107cd600636c8466ac571f9412389952c560ab41548031068e04d41bf57ff89aa184c2ff544588165112bfed75f0d495fee2f48589108d543637486f12a195fe640086aaa6730a5c99c57f78ec21aa2bfac46b00520302bf9c29105ae0cc2bf8c4b90f1e5fbe14c86e6afdb26cc47b838eafd70e940a5578988d25e2423657e9894603ac43757e7895614dc247576b896a5daaac2c0e509d61184ac280b4afcb16a40868142afc7169428f847cafc301240aa887ca8cf0924a33824aafbf084c11b57dd88fa003c06357db8ece154aa7ec4b529f95f6633f824cafaf041c0ad812cafab0a1cbe9c16110f95f4639c8796af9f00ec491887d0012116abe6c70f0e2e1562be5c4ef2a395e4607c9790a4730a6491c40a3814a028c38c45398d3614e424552798f1e49e2be4c5072ebd5f1e1a28030af8b112ca9c57c38a7e5f060798586af7f1d6426887370e315ef639584c50c1613c29a4c165269150b640e942caf771d942188852af730f2c9cd93ed27cd5ede30b9552af6b064cbd9c18f25395ec626084f0af5f0c74a0d97ada52a1dc2bd5c4ab09155a26a70810d2d110c4e44888a9018e002c09f430b86261c3c18557a98cb61d244cc56458e765912bd3c73705321e3c97c8510af4b1f54b0c51bf855a029a7e8cfd1239e148c8df57a38eaa1a92bd0c60103b217eabcfd1fb25355e7623d86b123f15e6e0c088b5113954c6082953087471274223851f07455e660a79548af2f221cbab57958e661a0abc9c6711a5d5e4628380c0af1f21f444a80c4af1b2254b83412589125ce42464123824a048abc5c08901b202ba9edd3db11615e2639e8682af0f084c12c5785888e125422d4017803e005c0b784b701095e0e2568084af030244b97490b811600d40748151009221bc43c8645115222d4443813f028206040bf96cb015e16449c1890b27795dfe276951caefb0e941ef553b895654eabbdc4e5015d5de63b48584aeef022c072935d2eb15dd646a845a85df0a9c17342e585ca1c241775773805a1222bb8c1432edf562c240576d90021b8ab44d221027d553e223954f2d12117a4adc5cb2a5e256abb5c67f0dc55da634f8270aa6712aca995767896a11b2bb2c24925e60932accc51b2b322272bb1c4bb0ba55d8604480c4a8f70d04a3d575f889612a4234575d8a0e161abadc4b30b9d5d6607284eb015d5d5e04580aeadbf0a6c0425531829e54c4b6f575581b213ac292951caea7022406c80c6aea31ccc3ca574f82ea0f7aba6c4ad09115d2e274845a874716bc23e439987460e643e85749852a490aaafc7ff10a9215e3b1885686df0134aaf4015802a0074042435f86de0d7c3e85543910e550aba3c4ef015d5d1625b80fd0b0d5d0e226846aae8326cc4c48698ae7f013422393f8ae7b0d7c126573b85361b8a1b8c13906c20dc43e857398ebe1a9a04ec1572a6d026e04d809d0e315cde25b973582d2173ab99c87d000e04b2b98c67f08d554f625a953cac5f0a24b17572f8a46031ab96c07b01060304014846890ff00dc43f572b806e056c251887e8a83111c349847e8a6b14d42a08718ae531d8c42c57278faa2092420c417053e2102b92c7f508320f048fe928caaab102caaa5357ae4a4d5c3068cc4ae4b18249ab57238c6617eab90c619036648ea180c2f506021c62b8fc1072b415c762d48140ae37041c1ab812e85930afc05842c385861bc4164467d8cfa0ddab8cc8d104b95c5e01c81550092129ca54523380fa48cab8ac275042608e2b89c29b05261a0ab88c14f2a595c3e2c585872e1b1cdc28c570b8952152ca03523981fe48e2b84c03b093e4982a9cc4b12a715c1e04880c4ae0b1f8c3f0824cae0718540e75701886a3b9ab7fc5a91c7d5bf621b8eb4adf73ad421c8ecc9eaf3d2c3218f56adf3027c94e550181b65402b7bce550c9a394ab77c7132ddd5bd602880532a255bce3268ed6ade3036c6f856ef85da5b1c17556ed8ed639c2b75ce0302b639cab71c2fd27595a76b4e840f2dc639a2b74c6b31a8d5b9e037806b0bad5b963308663158e2ac43588ab8adc71d0c3dc840f10761c4cb6688350f7e1c2c3e587cd102e069c0de81b905da0bac14896c706f650fc194842b10c64c2c42c81df03c64ec2b70c14f2dbf041409f56dd95f24af458156db8f7e1f341de930b02924eb2b68c7bf0f9a07840ed83bcad3b1d0c3dc840f106a5a74b6856d99112082443e56d785fa37b2b4ec6630cc25b54781832917db19843318bed2d3a351c3308bed0d663522b5fc4b70bad2fb63318bed2d392fbe3578ce897db1ae43588d5097d719843318beb17de1acc5f656bbad763c9424e8f3ca6fb5afc9be8e94adab1e3436e56d18cc21d0c3dc840f1076185c332846f0e265b3438587cb0f9a198c17582e7036202dc0e196d72da259ec14a837b0dc601bc040929d07be049c1d0830c9c2f057c0ab8e16ada35b44b6a56d78e265b343e587cd0cc2198c33387b900a6427c1388377253a0dec1d28126adab5acc33186671e063ad47668e4f1c1e3bac14280e7052659540ab810709420d5409788a324c2012c0248e9f1c625b4e1d28270ada35acc3e686610cce1ee41df815d06f60934804837704e64a740818f031d6a383c7758e9f01ce1284025887ead9f228c09656cd808200f417656cb81c2) (ReplayFast.packedGroup 6 0x10243f2943b28be091ca3a93cd2e2612d417280bb24b563ee017846530e90d361a68030b1f30a7c16293952bd56206c4092a2b1ef17ac37f83eab1cb1d34c7258f58ece136c38c58f388da144ac78c26f076963be0bc85fe91c31ae44705865aab2619487b58ed8e825eda4c2c42b062923863918675130a257c47089a7058a1be43b758eb8e4608ccc74c6b92b8219d43d58982b1cf1c7435c876cb1cb15843b6497f92fe1db2c71c2a725b5575eaeb9826b1c30a3418558df8dbe62c2c6ec4312b114c5e3fb934c92f71d2435c871d27ce25ec4e2825312de4c5a1a2c253077e0ed211dc3450475636e3ae87fd0d4d62d6b1598b484770aa411d58d98e0e1c5c17658d7889e6332280c2a7316a1d1415386612876091c28058b58cc21cfca1d98b53199635618e95d8b1a70c7421f58d18eca633e21691ea89cf139c3b858cbab1a632c341547ba876517ca3d844f31956336a1d945f319712d423458c989a2145aa3ac7e528e9631e21294aaa4971cdc92554838fde520ac62d75f0d09630e07b80c0b1831cbc38058bf889a138ac5ec42726514ba63a692e8b17701ec03c83deb1071acc3b74bffb1062ffc1e08c64b1070f14c4158b987f61c3c38b88590f82180aa4fc427293d570638e95c0b16f022405695212ea562d62268718b167113423758b1852e0f7ac57c875139108fe11f8030b15b61d4c458468b1571134234525d884a4972c54c6830d0e12a4225873d08d1629e35682270d05626ec4d8c010782319ac52c70d0c0557deafb8806abfb1c7435795fd12fe5212ad3c26f2b4d628e14c8330a92b2004a4a589db13a10cc21a9072b1431acc6ce589f80fa4c32c4ed103086e41f2c4dc3cb078a2e72c4cc051009e080ac4bd75f0d0212bcb16589581fe0cc2c49c4550b3d4bae97587170bfd62469598270b11f014c99e588d8dca1a0ab16d62d0dca1a02c45d875010612d41248682b113062c1fb497b8fd61d24359869712f6201ac43c723058d6216289851700864a9ac41c3cb1735482634192090d116206af78804b0ff0f7c1be587d862a03c4198587b831661baba0c7fb0cb611ecba088bf071a25642dc5879844e1a1ac3bc0d5040161d6344962d049161ce0c594a0b0e3263434c586f869210841fd586d8fd21fcc69a52e18ece4b82c35c4192c394b2e15892caa7f74e242c8862b27f62782c34d2a31332268ac33c6b90e3a4db446f896f2b7a0b1c2758774b0cb0a6c25786e6b0c71ce43cc55c78f6a571ac30c26f100255641da86ad077e201ac2fd85f082e1054620585f992a106460455cb8ec20c34ae586a6a4bb0ac492e585d8fea47ec918928d0df24c4a112c2af04d60892c2dd55921ee12bcc2cd32d0a861802c2bc7e90fea30f2c2ac7250fb619d2c29c6b9301d53ae3f487d51226244443891fb29d62092c28d84f033217f42ff859d09c200c2c27c59b09be17eac26c4d5017e1d1428c580f8fde603ac25c04100ea00fc03983df03095106262860b2882508ac24d4db06f108ee11d8224b08f062c1a193e4b08b1c7435c936d12de56f4274876cb0871ce415582e6b0831ae4c1fd5c32c8160f63eb87db1abd60ee39a89930f6a20d2c1cd69f30670a6c37355b58e961c74b2086b92b695a3e11998272d1e57aa43bc71d306621dcc1358378e960c74b92583587821054898583384660a7caf658318ec2556413786ad262d60be41289cf2462105c3fa93130df25032c16c75b054e0ca439c830d06ee0b9ac01c9cf0df2600ac15c2a70e721c62c14d0f72ab258a62578488aa0f1d14b14950705d54f3e262860b279d57c6af8876ea81b50349465827866e5732c12c86d11760602b74c6b92dd1608e1e187ef100d5d0632d9740a963198ca58499b9022266ac08c71f302160860ab952e92b7056c4ad573f892a5cfa1b8c16d06e151663f49458abbb187caee53f58fee4fd2adfc7df2b7d4ece02a93b2a45f131491756058fea5812b15c4092c55561624e9584afab129cbea57cb81b25f2abd7c71f2f5d553e24c954eaf4b1fa4bd2490b821a242abbfc0df2efd58fe310963eab2f0544acb550f8de6543a8fbc28923ed605619c9814ac3b1d2cb0e57e582aa5f92bf1c4992fc54d260289348ae370564b8d578181be5e02164c0e305915cbe06f972e8a8312842a0547b8cc251eab8ec1552e390cbe39c832eb03f055c096581d81b25472acfc27b2b3d4f9e3f593e68893197422442198cbe0862440c65f1101603639e980cafe703dcbf9576b852a5daabecc2952fb1141625c85048a7312bc29c5279897249e2bdbc40d2f6d551614a9544b03705ccb5f573d85265cf29cec29b27395cc625a9730aed30a3cbb4572389b65c8aa60c275298156f638e95bcac8f1cecb2356ef8e0a5bbaac7c16d2b1d47a63a891e8abd31cccaf454bd852252f29e5c7f12795270e3f889c29373053c4dc49b78fe226da4c9c7571325260614b89808d43011c3505639895258e2b21c42f2c8560662599674ab131ff4ac4543b8fca50eaa03c4a9280d14c62558530870312a41c052578082495ac0bc76701aa0c52b02c41b2c0a49dac0ac29f08360f9abe3c6cf10c5266e32d899b25790d1e1a397c6b0274a9c993818f07f16046a06961cb01f0f1440355eb8fb257aa280d56d0a020ba2c06c6172c8d602e42d923ab0130ca4a3f5807881e)))) (q (q (ReplayFast.packedGroup 6 0x543cd1c83c312da608c40485bf11e20d6411386ad0e6a6754d1e840f2add68f61198d2e8b431fbc20d83390f66543c4b6829f302a581498d874b13d24c8ca3785a11a6568e62069a3d302a4c6c4f49323347268fe3108bcab47b1034d1dc40f164968e63f7841b06721ecc2c7840d302a4c6c4f493230c360ae4d1c84db337968e65dc9a3916494836313920cb4730a7c3a99604b46f1d4c3168846a78317f42ff87bb278168d63a9862f108d66a619c841b335168ce153830eb4631c1c3868794b45f0b2c16c8718b45b1d543545a018ea6680226bc0b909ae145ad15c163029508fe3f2823eb4535434a065a278ece51e2d0bc01f342d689639c8794b4470f9c98c882ab3d31d54cf45a21848e6512d0fc253071d60463a59810b43b23c41ac598f8c26663ad0cc7033431686e38f882ab43355c428c84b10b15685e0358138b42b0a5c92d54218e825082cffc6050c0152bea5789d48bf7106c19c85fb0c02186c0bc99ff1085684e3da8992b4230a7cb02541389821db4a098528b41f1cd43f097fc8df727544e7934d25b21beaba0c7512e8161c6c388956b41b0634ce659e98e6667a2d05c4b90b0d68260c69876b40f48f41865a05854e5712afdd323335a278c379934cab7b1ae4afd95bc9e6b101c79a5a03856262262039888b403205414f98c189826302cffd20f07dd0b063a9883e857b0af4160870093571fa44ce4589935616249c459ad902620fc4f199ad13c167f633186dd1eb5237646e93a2b26f2004c9b59fb8c3617facfcd6390a21554e2069552b3ef186c42159f5a69a25942f259f381aa1d9c97099f18e2e0c42cf7c0c3062967b6918897cb3d71f8c2068834b3d31b3c3ca59798eb6206c39b9978b0ef18ccc3b46818e661a02cf3c73905d157ce8fd92312be5679635889c2b1ff196cc7f59e38e9e1a62c26c613309967863ff8854b11b2194992588b8492622cc4659df8f72198492b8378b3bb06549f2434d81ba5c1a1a5c34b0699676e8c0918b100644f2cecc71709be1384b668030b3af1854aaa59d58fc21a0ace9c6352775674642088d8b39b136cce659cf8e6a216c41959cd8c6617faccac7533329671639799c4b39762748a1423fb19608fa3d7c9030f5e0f6acdec5fb0366180a42ac855337a2162ce4d10f087244dace3c041007e0dface2c75309825442ce1c7e30c2a4bdace0c3cb2bad66fe3189728b37b1d5c43259bb8c6a6342cdcc18b084a4812bfec7552ff94bde41b92f710755ff636797fd0d0166de06a830ab36b1e34185582d885660b2cd9c297287d66c62e6915eb35f067c96559ada69a4aac37d59ab8eb215e43cb47b390221ecacd4d50d305d4a2e391928ab2ff2054481997eb34f25b4c30590da60e643430059a588566182cd1c4d10af24b82cd0c80126e5667e0ca94a0b33b1d2c38f940cb337103ccb9524d90361d6c92659998e5219daa87c9052a1d1ece37e87b3269a4c6ca87c9e32be51bf637e950eb32f1d6c97359958e5a5032cc9c4b52ce966460c38126b0571d6cc15598f817e073acc6c65b099663facc5c635319d66163a09984b31306ec7be5987882a450acc2c617080e20e2cc1c42f10a71ffc42959818ffe10bc9ba58b98c6a10a40cf98b8b2ff1ebc4d9597d881265cacbdc6352fff0634bff597989aa184ca179307321b166c2ce990d0e31632639b857931914b8e3ab86370af24b8acbbc57932eb134428a59738652638acb5c13b32d565c62bc84d1283965be9f6946eb2db192c88f596b877e47bacb4c1fb109e07f2cb3c9c910ea10f2accc105029e5662cb2c43132c718dcb9458afb15e110aaf1d5e328dd658620392bab2bf0f2cc75595d844e656e1538994abc726f43f795e2b2b3205419c87ef29d251bacabc341026e0f541bd59558eba1a92a3cc7432d3a51e2ca9c55b0aa16406c808140b2a325bc4bb58818e921acc3f59880b29f1f84344c73b0d11653631b9588b197010c0208688847f08fcc65594b88524f42ca4c4292955651e10381c8b21f1d94c87594585ca070c0c2546f8fde51baca1d69f27d54f361a093ccb0df0654a39521f8e661e5c90f8682af6721b4451530b93aa506a0cdc7bf06921084c37819b26165ecaca0c16725fd63f6a2f878d31f964fe407841506721fec3769237104964f691887aeb2771c443e8593987fe4aeac18c42b306164de3af86a4a79b10249e6585b868e1f42c27d82930b6613a3d7c6fd0f5e0f9ac9ac4db0bfd22361e8888d015d64ce4338884b263540c21d8227062e0ba2c97c13b04a60ef2882d115220964b6338845ca7c30d0c9f0592b894a21f247ec7bb0c01223647e888cb2530d2420f948eb24f4c64a0d592589821c02c91c32311ce22bac90c3c106b5647e1138317053a0b9ac8ec6ad2ab1646e02980550d55646638b82e8b1071d24c4159178e56600626284f4a22b600488a59158e921acc3f58696ab9f506c96895ce872b1cfc342433b87220e5419d804b2cae096a2b7c56f01c21dc437b84f4b22710cc21c9096b223041c097590f8862216298bc65b262d08961a5822486a700b40178352b21b0acc1578030b217136c970590988565252c00c43520e905de3f29800828f051c0bb59058e524db446f9905058e115c0548512b20f58e428959058e5219cac81d3832862603ac80c86d115d63fe3a88998b1fb) (q (ReplayFast.packedGroup 6 0x1ab49444a2f83c20c3a47cc10510fd239676f87d511f21da412b83390fde10541e29a7929a65714d3b88f7122626fc1c8838f0876603c13b84a7146610f40a880e70646235c4728003145e22b4a4185a30281520e20a87d5067220543f786ed104a27544e7993d290557163ea94d334f20f1420a8257067220543f78b6932fa4e646688d4f240619644ea8d3926a24d342d18390a9a7649c9c15399854e0ca420495c49dbf095c76f94cb273151262628700a7330e0c76f83d9078a095c6b18d390b9a16fc89b946f081e26fc5b4890327053b7e1e288f904ae1fbc9cc83c511f2095c3f78d631a721f8c2068735107618542df94d332b2196476f53998f461f5c76fc4150672358c6a78817081a63b4280964519a22da43028615270635144828909246213149a8896912220e442f593bd087a04ec0bc861b0c3e081c0fe80d51a0123e69cc9853103e0f8c42e83c507060f6489e841105723b7cd3c841504ae0ce43f78ad115aa35745eb8d392aba51244ea85a311f1614e9cc881f10ba614cc5f5a358b2264fac29da79078a10543ea8257067220543f784091e0a614c6ae871f104a27549a8896d269a0e4440385a30d5a517c6b85853b4f20f1420a87d504ae0ce440a87ef273627549a8896d269a0e44c2985a31af95fb6944962f0d4d512620a87d9067220543f789b332b25124bf68913137e170c2e28275046e10ec190887aa73368d412b94cb1ac6218c9cc5a3584ae358c4319a34b4f31f54a3789bf34ef240c43893130de22092d24d3ed273568d6a2298beab0f09d4ac359fd8cc267f2cefc7cd33bd6636409998cb32f2074ccb59e3894264b2c7dc73d31f563d640d98f4a497206c925479d8c421e72cbbc7f33469642e3f899e2b0771cdccbb5479902e51e20cdc71303355cf6319990aa90b1ca4a4249df90b660ea10fc21f2e79065630a8407032a0fe43de9a4913bd69d602595a48aaf0efc2ab5a7380f616329ccc25707060f14d398b69317e5764c81875b0e6a4e62d39c40f288a0f6489e5a7180f61b9ad37c4c50c0e13d21cbc6b1072e4f9a4c1c729290a08cc4c15a6d8e6e1e52d35c15710fd62fe12b8d5d31aa2da2280c75b06521402050c0a1317d69a625b8586b00f1d0cc0359558ffa6552d33c5790a9d69962ad8516b4c70f648af456f81ce15bad30d2ab133d697602680490b69696e39d98cab4af01e42c35a4b81aa0672bd8c55f2f616926383883ab4431c74cd4c6b92c0e57bcc77598f92e6193ac77c74d0aca1db2c73c7490ed95fee048951eaf6f63b4c068248abf7115c35693c294671fbc025804914660f0c1c954b3829e0414a5952e98e424ba2addc18d331d16863a6856531cd0fbe1538329061d095e1f78257264618842b6c6251a590fbeadd84db0ada18542b682572646186c20d87ef251a1be42d0883d25ee1f4c1f755bb84ae4c8c20d87ef251a1d4c3128cf287df63bc1f7456d84ae4c8ccd49a48872f56ecd254257b4ae16841cb942113c2240c9c18257255620f497b861516ba2d2c9df8b5a872f278c9a8841b06721fbc1e2838f07222784481938304ae695c1cb89e910ea25b447887d30fc6603ca378b25094e09ec0aa9a5a84af695c3a189e12556168441e9a5d33ae67acbdb886304ae1e8c3eb856d198e675469d456da8be1e34d02425793c625b4d2b9a5d33ae555441e874333d6218c3f785a134422794bdb8605078a51bcc07935108360ce41c79a5f04f60e440aa84a70ed20d5415c839713ce21cc4f0890326da205431085bf2bf65fec2cb859902fa050445888ab115e232447494c104ae15b4661425784f62aac12b5a5f8b7e34b2d10d45f0d5a1e3440383bf34416976d2b874313c24aac2d09a5d0fa61e8c3ec942110762eb430a99d5179569764f1896d301e4d4420d83390fde0f141c7827b072251bc0aa84a7072e27a443a89e1120623c4d2d85bf1791696ea51843b087a1ecc1ad811301ce21fa2b6c7270cee5c24105856c84af095c3635a57b352695ad2cc44b08d5695e4f0890334b24e0cd2b5a5993c625b43eb946f0b7e34dad2bc83d10be278c4b687ef070635342e683c516ce34dc2df880b22be1ab4a2f83d897f707945fd564d8e721d6cb265a558eb2154ad29c7ad277969463d193bcb49f15943b859258ad61c843b859018e961db2913c627244d58262af96088adb15b4329546d8eb251b21cbc04b00920e5ac11c72b3249095e12b8868939b1c3428c48378fc620da4dac7d9304517ee0aa990087df106c19c881507de27342fd89050de626d2b03c7d72c0d69364b6950eb44f205cd1357fb87de1be437f97fab4971f5c3938674a88b1d0ca225a45a4425c1a2d0da4d349669142d099a908122f52d26da4b335216845b35a4bb3521684c0a931b13d24c8cd24c6251a6d691620d83390fde543c4b6935111e26912d23c76728f969161e187d930460d6c1ac8391071e09ec11b88a52f3108de1098236b48716fc3275a41894e21f2d1ec3c5072168ee153875b06520c32d1cc717061d66a63f787d53351675631093bcab0f084cac382388b431034cea85a10fb268eaceac5a10fb2605498d89e9264618942068bc88b43106c19c87ef2a1e25b49a888f134720f0cc11835b06b220241c8838f04f6084c2df99d50b4226e4458823791a2232412d93e7046d675620d83390fde) (ReplayFast.packedGroup 6 0xdac9cd83fc868b64bc1b583fd0e4a0d143a597a4868b0dac1fe939b325e0d143f487e50fa61ef44ea89cf12da47ec421930908261edc30298f110463094c308cf890471cdc26880d50af267e4bed47b787fa64bc1b59acf139e47ec98492d913aa25b41a287bd0f721edcc9c9ad725960ac40bc882331e25efc67a58f1987663c46a85939b5ba3022a20c7d30f7a66921b5d92f0fd21f8ca2088432612105c20c8d5519260dac61f5441868a64e4c97883d07fa1f8c4f4887528821ab43588d550eaa69f418b9559187e6a9620c83c5087551064f1896d13ca2634c9787e90fc61f4cc078807187e0efcc9783fd0fc61ef43da9440b27364bc1fe87e50fc61f4c3de87b5354a356c4d595c313ca0efc1e2898d187e51062159ad50769505696c94148d331eecd464345868a1a64d6c87e3327230fa1a2d92f0d326b643f487e30fa61ef461f8c93082e210c4f1896d08560d14c308d548d3364bc1fe8699359e6b5ca20920318d96b76c9787e90fa61ef4215834530c23232a35c26f34755106d6c869935ae0ff4c979acf0fd21eec4ea89cf12da47ec984883f108632342099a8d0ea61fa43e987bd30c2301a34cdad907fa1ef4a359add35be306434c9440b5bf64e4a355adda8d66b64c9c8c34a8d70ff4c979acf0e4a1f4c644946b18d96b3e3f49acea8d71fa4305936b28d66b6e20b8c86b5b36b6cc979ad907fa1c943f487e30fa610649ab946ab5b764bcd6c83fd0e4a095c1c187e90f7a66bc41e87d318da617c306946ab5b364bc12b87e907fa1f8c3e987bd0f6a324c20c83c5293661044f189e11ab64d444b692ab301e4f9c3568d5526e6094c1c787b1335e095c6498ccf1a8613142f6817907fe50a2d6bc7bd335d679612b8c32b08b61149fd4345a612278c4b69281325e0ff43de87b533ca0d149f354118eaa5042d67d39b139e47ecd675ad584a609bccf28d54b5a71fa44d594c32c0d595eb2b825eb5a31fa4d67c41710856af620c8978b25f6af41fe992f2736273c91891fb318e3244d67862129cd6b3e3dd9acf351a3502d67dabd07fa64bc9cd89cf23f633f494d8d34a9cf105ca735acd858e0c5c42f89dcb597106495e8c8ca9cf211442186f929cd6b2638b854506296b0618b8310b25f6b046b045b9b25e16e2d60dac10f6a6b146a05ac7b51a3292d62c635321d6b06d609abd0c120ff439287d31056273c96c95c51a696b063da9ac0b5871ed4cb25ac1b2ca33f2d5fc18d285d22360708209111952d6082814f29695206408875309821c0448389e529020f9ac38d8710b716af63f18d5eb5774a0c9cd5ab98e962112d53c6af31cd63c63f2842b30ca63c245fc7e30f6a2194bdd46eb8c626aca34cc17925950ff63f28d4b354e1f9445f87e50dd60ff46a7842d354e1f4c3de86991a5e1fb4b9393ed30c11a663f286eb07fa353cc689aa70fa6351cd5c882b0d32273c37b875125b233dc3188d2f133e34ead5cc7650c12662c69d46998fca0ff46a786eb0f6a6a9c21698d11a8e1fac30d87d30f7a20ac4eb89d5131a25544b69abb04a61a64d5c83b7027634bc2df847b25ea33dc3188d3ab5731f946a387eb0fa66ae2d5dc9d512da1f941fe8d4f0dd61ed42168d470fd61f4c3de83b535730efc40485bf1a5d6ade4ea896d13ae26343f587d30f7a1ed434b8345100d669e3ad924a87fb6a9c3f286eb08566adc5af83fd0e3e1cac6a4997d198d0ff6d5387e507fa322c20b87e90dd61f4c3de99a72e4d6aded5387e507fa322c20b87e90dd61f4c3de872d2836669e95f89d5334e351a1fec6eb0fca6a9c3de836b2576351c1fe874f16be1cb4bd299af1a7618ac69746eb8fca30dc3758d3b356e353c12b986f19156ade3f28c370fde0f143f29aa70fa66adcca48c8ab56f1d9419c9a77082a534c47b891316be10ec1c782a7356b0c5c129945788620c3245fc71f0e561cb46a48cc732fa2d7a375c7ef354e203c3f287d30f6a6ad46a7876508622164697861b0c6e164467b86090b7e4ad4b0a896512d21bac4aa896d28ae22fad5ac257318e322ad59c4db0c0551c6212947086d7107c95d836b31e16ac625782950dcd63c63de87b531e16abe9c6889cb55b1cdcccb5aab8b9a467ad54c7eb0e3e1accb065aa78fca1f8c6a6596b8fa61ed44aa896d0b6665ac4045a998ea618b441f579f89966a62b74d79f1379570e3f495c313555a6eb74969ab54b356c6af86b91a996a8e67d8cfd0d7233dad50c7630a9d4d6e39586070f521e7c9ad93bca91b181c948948d108625a43d499d4b53f27443295a9d8a46410ab6fc4b92dbd6a6e1e587d9100d6a663a993fab52f136cd2559538c9e11ccca95a958b7e47fad49c31d25d16a4631287f31339486e0c6921ab51f1f04d46c18d2a11678621799e0aabf10bcaaf5a8b8c524da2d44c7e9107d6a1e0b98085095a12dc2a855ff8fea57fad42c7a310556a0e3cb879b0e6a217a9a0c275268155ee45688cf2af5629e2598043009e03c499c49b58fb223c44b69503314e26d2d40c437229104ae0ad8107025569fe451812eb4fb1cdcd3dc85f0f29485e0c69216b43b13442bc8510b27b03a499f59278c8244d29f7c813277e16449f758bf8e6e4b2c3e69327332d614ea3282332f7b68744ea52f18af21d6497855c58b2218a495a5483b0aa4d9ca114edf893e128cbde4a33844e))) (q (ReplayFast.packedGroup 6 0x6c1e325864923a56c16a57882aa38b0da41eb498b9396262c8f44fd5a3aa3f5429191c4b5533f3c29391bca3971f54d544fdba3b6472c2918fdab60746e487d86930dca4762d6ec4db35b96c063b184d10ab14dee30f855f0c124deccc75affa61232329bdd2ab10e24ef43d1937aa5fb1d6402a804f09a24bf292cc7eb24b16a263a99a88b5fb1d743fe991ab5f71d6438385330f256b5e25684b70a9d692e9709ad7349515b638f87d50ada5c9ad7bc76104de64f4a3c58b9a77e328cd488ca8ae930104ba45773895a5dcc55754d18c4a18846b24b138d625342570daf73172186c570842516252b86d7b819f0c366becb1182b70c4a2b82d7dc42535ed6be69e480c6b5ef62e46598625193562e621898b8a127190484958b98c36323cae7c19f31721f0c3e795ce962732cc58a8b13056d6bd6276852530396bce0aa951eb5e310dc8b55aef87160972bc1c0552f056bb63a1883ab5d71474311855f0b0a473ad74c41523356b9e2af860d23ad67be12999eea6c7132c4cf936324fd6b964319806b5c727844819ae1882e609a4cdc74f053e1cbc4cd537b8c164dead6fc4cb2b8a4d5429757418b225d02d6ec7630ab15536268954c93874af495089c2b5b323c4a875ad789561232d11c3370fba688ad6ac6ad23d16b3e3d28824a4ff1fdc93f585b868a206c38884e130b564ee40d993b0c056b363f88846847f166c2ce8707047d20de2068836b56f18549e05ab5a41e65dad3ec637277561a63919868b4cf02e428c5a298cc6198437158018e56182cc00582f8fb660bacfcc29f082e240648099f90f4a542acfcd28d0f3e2402cdac71f1049665639387db0c1620aacb5c73533d565764b489e712d64c6ca73593d8d561a9c2289628b2730a6c1ee434f852a092a15ac34f056a0feac97c34506fe0dec149943eb20b0d1497b58f1857e36d293fc75124fd511e41794470edd629604c8030b0ff1da443158038f621ea43d1979d882e5434d149803104952563c69466a8e30d14020803f06f934666b58d18a8830d1403a8041007e01ccc3f423f89c2135411f521b8c8a464a51ed10f106244923f1c47329dd16d63f68809100a0e142da46c18ea25e722fbc61d0c4630a21fec61d0c46345a1bac4d134cd0d161a2992f07fa1f8c3e987b524361c942fb8609284627544b683752c8610bc42a861b0d8233ccb0a87a928826292360c7e3068a1ed41ba842f10aa186c90d83fd325e17dc304942313aa1fb42df859132d50dd690d83fd325e17dc304942313aa25b41ba87d30d823024a3788bf8b7e321a360d92f0d821fbc3f68c328d83486c1fe992f0bee1824a1189d910e6273c96c89d512da255445f8725101e1f4ca4a861d0b7e16449df95c52c1e51c432786511012697499886bf0d8228f4c9e5495a4360ff4c9785f70c12508c4ed8875139e48c44ea9351068a30cc19c8415078a4c4c21d838f053a1d94d5a547193aa25b44aa87ef0b7e164497a8809070a1bea2fbc3450f6a6b14a4a992f243651c445f834507fa1f4c3de87b51a7e33d461a8757085e633c9cd8d2d34be186c4ea87ed0d3225544b68809100a34f41df86ad076e17dccaa58a59a621ac43a89ab6a92b0dd41a287b5292a6b1464455cfb14a2162a4ad92f24360d143da9ac534be69e2a38c7b532ca0d1245fc769117e0d1290dc7b52436643c1a2521b868a18dc3f1992f07fa196469b85bf06ea324c3e9921b29e2656461f83450f7a33fc21786991aaa4c9443294952ab209bc0fa99b4a43718d41a246998fda11ec3a8869886eb65241a2c34531e233441fe87e31ac60dd490d84092736275c9b6995d30a9486e1a28b69068a63c466883fd0fc6358c3928375325e1f4ca388d5d320a573c64a939b13ae4db446f867308ae2394620921b307602a4d66521b868a34043f18d630fa664bc1ba990531e23344c9c8d450c26486ac9cc3fd068a1f8c6b1939b139e27544b68725325e66346ab94410fda34e290dc34531e233443dd921aab9f1f4cc97834506ea1f8cae78d62b20b0a7c64a95cf87fe4aec620980f27da506aa38c3450fc6358cc9787d328e20a7c64a83ff2956104cae754718fa61f8c1fe834506ea0c74a3898f119a2358c392939b13ae4db446f896f0ce6621c3b7877508ae02a43a6855b0a2a13446805471868a63c466887371aba0c741a287e31ac664bcc788cd10e6e35741fe9471192a4e6c4eb896f053e1c941ba87d30eea156cc8286131a8a583c69c54718e1251c2ae7d2bb18820f14ae758f1868a1f8c6b18375325e1f4c9db89d512da34e493ec7ed24f96026257848aa1c31ce4c0447e58a22071c28a4375b25e0ff435c83451aba0ff4c9786b1068a355c3f1885f325e0d143f287b50eaa1ab4352963907fa34e42e685bf235e19c487083752301618688c8671218d16d62da95f98d5a11cccaa49b78d6226da93ad27525c1208e20b940c8d331ac4afc456d8e961fa44eb89d5139e25bc4b691fb0ede201c219964086d71064cca434590460d14313856d0f7a66bc34c8c77082e0daa34cc6990ad9208e1a286270ada1f8c3dd9a8d19fd15b61a286210ada0d121b5c3fd0e4a64bc3f487d304ae4e6c95f940d13aa1d4c4b6836a8f6f1d642a7436b99f251046124345b25e0dac1fe83450ea61c94bd24345b25e0d143f487b7139e47ec20c88428f6f) (q (ReplayFast.packedGroup 6 0x199c3dc947106f20deca5e9b1c8cdf6e049f68ecd03361c4c3e686610e0a198c33387b907163a7c138923d051e427c1bc8e871e062ca45f98c03175619bca695b81a7da0f047665b7980a2014cdbc5b7f9c5238fc3498e34acdb59b4730418983124a72dbec3c136f708cc7415b799c620e2c74f5b778102020c1eb5a8b8fb66a2adbadb751e516dcedb98e6ea7db4fb40cd95832ce95376a6e84a7094a3cdaa6ed4dd1e9559c633086652ce16dd679e86931d4d6dce73086931cf16dc6272846eb6df01bcb3a5b65b6ca3d6adb6ce8b2e2a3a8a8e2c16d23896dae33186672c616d9e78d86711d194fb6da193ecb6cb3ab43498f32a7db066c9f69b5d82ea0f7c04185d6a8a35ed496553edb6ba51447819451051a3aac02582971d8a0a4c74a82731e4a3d2c24f803b0cc24fb4db28e1d1a9e2da4119831b057e04ac6e881af1cb16d961468eab00960a5c76282931d2a09cc24f836924ca06dc0e081c51c7e39e46e88f5102aa039c15f84ef24a14fb6b4e93ecb6bb4fb4a288f4b1eb6066c3e686610cce1ee4b4e824b287e536c73c88310c923d42d9fcc9533db31044728d60acc70a5cc4a4d9f9eb63c9c3388e9697fb5a3473c4b819b3e2e045fe54c58e261f34d9f4a65882a29929f4c6610cc612e49f454518cc6066c14d8661298a1b8a72bd48533da609a0cdc19b2cc61c143dc9b671cae20d441981bf36c5395eda19b6b28a26d0cdb586612cc61e2c0cd969d0cce0d3c72b883136ba06e4d9a5b5d8f9a1ee41bf9695271e2f5a72bc19b2d3a1984333834f0cca5d9cb5e9b670e221c143dc883b2aa61444b3e969536ca06940db9b2f36ba3a4c7608f391e423b6c72b8f451c3209f4075849d06ae2b540955b5db6ba372478e84ef19a16d763239b5d1b956d96b2d9b651ce16dae0cd9b6b1ac2066c33086631aae1fac7818d4f2b7e10345eb5b6bad3a2da2db3db4303365a74b3196ed36ce1e345b48e9536d619846a7823317ad6dae2068f02b6cf6d0cdb35b6989766d7adb3c6610e0a066cb4e866333d6353c6b08d5716d22f5c3f595beb6cb191c739945189765144d145b638e161c143ca87992c9e6d8614d8c00b6bf0a64d145b4b8cc2198cda58b7ab6771c143dc8835038e20cab76c6610cce5bb2d9ccdc509da3c72c78c2db035e63c2d88cdc11dd613ac7795a7badaa3c1a0cdc19b27db0efc33086631ac6353c6ab8d6127da4e6ab7ac2fd07794fb69f693e6acd336d473182bf1cbd283e5088a0f2f69392e125836705d52de67248e4b087239120cdd669367669ecb7d96f53686598c3e687b916f20df40cd803d038e06bcd90965b36226ce46018b2917d202fc3058bb6b6736d0cd3d966936765bec3e687b92cc65bd45bc837d033606bcd88803d0cce1994d9c94c7016e05240185b398cc2198c5bd8b7f170e2e14bdcc7eb2f716c4615c98f1a94210420cdda7b0f9a1ee4b319b432dea59a4d9d8b7906fa5bec389870505d210440cd9b3931e2398c21a84213621066e507819a96f35bec3898705007e07140e09b2105d26d7c5bc8b86b6bf596cb2787110e0a6ce4c788ec51b761e2c28b8ebd36bb13b466858f1887263c472f5b579c8e392415f8db2a98f1f2c38987cd0e0a199c33282e9038202dc0d794c6b6776d0cb319b3b36ad6d663c68ee0b677598c1949a7b2dea1f343dc9b59082251c41be81ab026a0704d9d5b59adea528456997b4acd369ecb31966906526d64dad81a529416d6e3e687b9082206dc1be5b59acc659a4da19b579e061e347835b5587f61042da9cec11d260afc6e65b399d623a0c15f8dbcb63709fc1418e80b4f7598cd8d96c72cf61c2c3829a7ab637598c330866736721f343dc9b5306f66d0c38986610e0a199c7819b1b069d6d4eb31870b0cc21c143339b1908120d3cd3d4b7996f21824b2d5b519cfe19c47515b4f8c1a3342da6d7b507f56d2e5c286b116fd6d263308d4eb68f12c4b3a5b458f7e1f343e286630f7212ac9d95b438cc2353c3319b419aae1ac46b05387a70e4e6ad9fd7b507f16cf63df87cd076e0bdca895b3bb63e4eb2b46d68d1cbd6ce6148832904956cde0da81a127596cd6b608e689b33181c6cc5b338e261c1419482e89b4b36941198b8699bf18243068cdeb4cf1c443829a66b643199c3329b20b6630d5c7484d218e921d346905b2f8e0a1ee40dd81bd10756cb603b806f0f7e1f2c3e687c50f7206e40d393b0b143198433186dd31423572d95c1bd0a213b1e74b8ec7057e374ad94ce971dc20d5c70f5b278f7e1f2c3e687c50f7207740eb93b0b64b1984331807d00f61b82c04c6630cca6022b31cd5d10c667f43319662b6470c745b45b2183324c1ab2fd65f1cf162863318f5b2cc7598c33086633142368a5fcc7cd0f720df433086631eb63a5c7708e1f06ae2fe2d8fc7bf0f9a0bf417c83b4b63b04549d65b1b85d606d4b7dd6fb1cd16c66330866705aa5bb6148824aacd31c2c389842b2cd2076c18853a39cf25bb47314b8184662e029cac3370fbe0a7c11993a3272a0d62d8bce930ce23c82d8ac7110cc21c1433284b13627145c23756f9823a5be2d88cecf1d6e10e47354c01897268a25fccc0117e61ac45fc5b0f8e121c3c3ca533b896e4ceaa7bd4f713a94abe38f92aeb2174c24950990ab61b1cb4b935b0ba16e475c32291e6b61342dc8f0864d23ad) (ReplayFast.packedGroup 6 0x4143df87cd0f8a198c3dc93eb1e3e4eccb6bd71d1e355b1e3318665092659b4db08f2509365ace2468f1aacdb198433196b2a8ab59b4a2a8eb8ad7b0364bb0566dacda3c2c3858713062e07cc18756b3ae765aeab36c4130e161c4ca2a830ca977198433187690ed61b74792545582ce62c4a28cea307062334943825904263a2cb2a934186ce3baa943c27704f63ae4a288f249e2f0e941c196e11c652c06025827b10f128be02580491d460e9471948fb91f628bc0ae81531cda38cc028811503b62c02517d287145e3c5c13c804b0cc2199c94a96ed297a0ae46e2803510f221bc44388cb04b20034056529580963a2cb5e821327b928be78b88fb007e09e402587110e261984333838b070e38cc7858051022a4a7494a81f303d2029c7368ded1ca252f40ae8a2f2e0e5af4a2a4f179e2e3c9a517c0db2dad23ee47d8e6d077e531c7088e8b06ae084c0ac96b304f2012c9438f271e2e21bc9a088cb0572096c5178f250d263c6ca5d84ab095a3c743268f1e9e2f198433184932cbe3c5c792565f8926126ca89d4bb1e3523ee1df94c7252a23eaa63c7cd0f726c641bd96c691f738440ac96b304f2094c0258e8b04260d5c12c88cd1196230c47d9b6d07a24a1ca28886f0d7e3c92a28c6610cc65b54793539189266d7cb5d528784f24e447458213298e3ae4a8992871cda232c94a8258a50f544c73692871bda0364a28529587160e1c71981dd1e154a1ea898e6d11824a1c47d93911d16017413c82fd1e160e1c1e88eeb06ae06dc7085287a7223a2c12983cb078a6db494394c11c660c6c75c92951cda544e21a80db2dae3c2a94ac3bf0f7e1f340ed8ded01be3c7494a81dd07694e469c88eb9298f039c07194c59cda51466e293ed83763baa9c8db191dd54a1e1df82530276544c1e283cb04f23a2cdb682132982096415c831b11a23ae445892871cda4a5478e80e51b8a4e4406f8deca7231c443829b2b29f54a5633086632fe23c9435886b91e4e1e4462f528781c23bacb708dc50382384278bc2990f1a1b826d2c157025d32ceb7682b9015932c621c8eb8980709e41c5825897e7036c0738de297035c047664b01807e6cda532c28f1801283e35886af1ab119be71581151c110fce3858713311d066e33784130e161c4cc47866f17022c04532841307e64fb40cd870b0e26198c20a8bab07823b345078bf3061a0c44758923d086e531c0ed8e64960319bc20987130f9a4a1a1f9c3f30cde104c0cd870b0e26198c580923d061a5bb4194885d31412fce3308cb107e632e43ed87250cc6323418b832919661abc3a4876f252a66d2580d3ed0f9a1ee41be94710cde104c0cd870b0e262fcc029938716020c425f9d3ed0f9a1ee41be94710cde104c3858713062a013c580c135019e4a72518c38d1c59283e5a3866119624fb4333824f36f62eaa1f9d69d17e60fcc2068bf327da1f345078a31267a2eaa507c6672d3a19841278bf318061c4c3e6866f08260fec5c093ed16026df45074b018cc22c0499e4c0397024fb43308cb136fa2d1a1f9cb810cde104c9f687130f9a198433383f319622d1c601824f36fa2eaa601c70b0e261f343dc99df06f25bb41864bf99dba0e1c7554bf38cde10545c0c19b18812dee70584391c1119be0cd866f188128be3c68c028cdf19bc5bd8bf9145e2e04c50832936324fb43e687b908220df40d581c1026a51c43308f1717e65b8a5fccb81145e19bcd8c93ed1b4a2fe401f933c9b4b28bcdaf807726792e06517866f062e2dec5c093910876244c438885d27da6c6474186610f1a0ca476e9b4b07fe2f5c9088da4a72319bc5c083c129894e1e3318667051609c299ed39100a64cf29bfd66d1cc94cf63858713084a4cf49c84b81945e0c5c5bd866126fe2f5c6b18b811a9d4dfe5bd885d0cde28bcd8c93ed0f9a1ee41be947116f619843c6832917e604d40d581c1275a6d0c9bf4bf396062c745338a110fb6534a5c0c3c1270d28be5bd866f27da066c38587cb0e261f34333866526a62e045189b4317e65144517830f03da033c0f98031024e04d45eb4a2f83364fb4331923d145e597cdad81dd298d53161ff8bd6a8a32e04389870b26a61f349f68a3127231f34a284a31a8e228c25c0cb8106aa4fb40cd989b36863b725c0c19b0d5a2fcc2128b809db700fc3338665013e045c0184bf38e161c4c1868a2f1e292e061aa8b7b0cde10441e087130e164d4c9f6819b0e0a3b3c76e967b145e0ba4187803d03e6531a5bdc66f081a5a7433793ed0cc22fcc5eb939116f61f7cbda8b81298a1ab4c5188310f163b6c5c28ed3301e192ccb358a38e0a1ee441981bf2c9d2e06b4e866116f6198c5bf93ed0cce093c7418b810d5e1b7476e57b5ad3a19845bd866316fe4fb4333824f1d065ed45c086af18063b72bdad3ed36b25316b4e93ed36963b729c8c6612d3a4fb4333824f17ae6df4da44c03b64a628a5f9c19b313528be3318667051e09c2337d3ed1d9a3b9c33787b92d3a4fb40cd870b0e261f34c4d837933be5bb451796fa8cdf4fb47669b790cde2fcc9c894c497e74fb45f98ecd36f228c4a624bf38f9a1c4c1fc8ecd36f251c4bda466fb70219bc71893ed1d9a6de433081e903ba07cc72796fb1cd237a404882f701b63a7c0628895118a6c745f98c0317565b1c3ed8e8729a65302d8ec7cd0cc2))))) (q (q (q (ReplayFast.packedGroup 6 0x3b6e39287db257d3b466e58dc90c82373a75cc6612c713a8e1c58a429d173cec2918f2e9c7b38f474585a50b4e38d2745cf2b0b5e38e2736c051023a3c2a728c5250a4e3ca2708d521015928be036806f345108d638887050f7208d21a6d4f91aa908d60da81b7145d001e11a80071c221c4438287b9069a06e40da81b71e4228be28c8a2e9c67013ca31434d9cda0d3479080071c22192c3248f1d0dc23c7a11ac0071c22063411a93069bdb323464e847b1901371608a929c99631e2c36e4a2f90764d5a47dc04f1db51b860b796be869b001c7088235838a3baa003c007145e3b44094828304fe3ae4a638e8a800f0d345178ed102b2001c7198105046a371447d812f28aa1b8247dca2f1da21984333835506ae3a2c77582df049d08d60038e33020a01241a68f1d145e3b440ac8129006e198433380e50dc204bc1aa83571d16531cb3d824f1d723c94b5d82348dc3012478e8a2f1da2056401b86630cca228c9308493092e5aca003c34d1e3a28bc7688159006e01443708cb1114623ec0038ded008e21e44438ea31d160d5cb8d812f1ca2040c7858dc52f166ce4b808eea9e17199c332803d31493a8e1a68f1d11f600dc3708a2f1da205640038ded008e21e44438cb11146014409487cd0cce19943dc80411d460d541bd812f0206041c0188e5101323714bda978a9d4728bc09494c71d72011c7688159006e1984333967b049e3c9411ac2b92d55001e1a68f1d11f632c445186e100a228bc7688159006e19843338f0b1d72001c74580412df23944083812f06aa0ddcb3d824f1dd63a8c79282b905be2c046e288871e4d001e65888a31e163ae41a68f1d11f61b840288a2f1da2056401b83572e3604bc728800700225be443c803d1186371415f82349e1728bc7688129298e3a2cb8d81e71ca123ee5178ed101d6037c75c8ded11f63c2a658c34d28aa32c2785c2f91d4532c61a68f1d0dc228bc7688159006e1c2c3829261009a012c0238f1b1d4637b465884ad095e3c7c79282f910063ae43cb876b1ab132c601b834d1e3a1b845178ed102b2498402695128dc3124c24b9512869b28bc768815902521f343dc8f171ca2041c370835506fa04bca63889d1d722244658834d1bd932c651781290f9a1ee4370837d298e3ae47688439086639b40f08f0a8dc328bc7688f231cda32c47918e6d145e3b44a6286e11bd9531621a82fd1e151b867918e6d1e2e39440838a2f1da20564370812f27db2274448928781b65c1a791cf171ca2041c5178ed102b21b84097889d116a1c2c38886630cca4a1c47d8ea3270e6cf4d8f8ded03be633c04881811e46692c6b55287a50e3a2c78b8e51020e28bc76881590dc204bc451888b1d724fb46e282bf1e4d4a1e78b8e51020e28bc76881590dc204bc451888b0252198433394c7049e3ae415c8f271b8a0b7c7754f278116038c05646e19e2e39445178ed10dc2056409480370cc2199c1ab8e8b1dd6531cb3d824f06ee0b7c75c8f2505723a8c6e280e300965b24444965f10f93c5e7758f17145e3b4421a84391e163ae417b88fb1d451b86330866304e60a1c1418f251d721e3c25c86e0996726fc4024a2f9e4e39b45178cb31e3e4a1c3248f20a50f06cc7754cb399664a1c71981672d7d4a1e94394bb913e5e629a0c28506dd4a5617484109e4f28bc0d28eea9e2f06947364a2f945e4a1c72881071966227c097815b029e3c7cb9b8e32945f4a1c4438e51145e37147938f171d713c9e07192952d913c5e78b8e6d06aa05c497f4f179ca228bc6e28cb3250e221cb6582b9252a3ae414b80ff06621e447934a2f9ca2041c5178cb3250e227c9f68e6d02ae04bc1aa96551d165b1c78b827d05023ae49f48f24945f012c5179b6b1d453c5e6598e51020e4a1c44f8e6d02ae04bc1aa8eeb1e2e3ae44c0879107b26cecc784f179cda055c728803701ce21f444a94c51cda00f465981290f961f343338665009e025c018812702ce07d479186432d7e3c7a659c0371e2e3a8c025945519663ae413b966d1cda055c78e94bb268221f444a88d705724a547758dc50e221c143f281af29f63944a62d7071bd94a56330866705720afca828e8a99675e3c65994c51cd932ce94a8ded2f1e371404492871e2e3a8ca2a804b26823c74443803702ae32cc745978b04ea21f444a855f018d5e3e94a8ded1e2e3a8ca2a804b268200dc3308667297a3a2c13a8eeb035e394404881bb1cda055cbc74da5820e3692b6bc7110e0a0b6c0e3851129f54a5678b8ea328aa5b5c9a0966d1cda055c94a57b5b6725c060d98f20a52b3a2c13a82fd1e164a541c1838d1c665b8e0b398b0adaf013c14b9287110e198433380412caa092ca5e835505723714aa196c9029e3944b7c8e32acdb4fb4a62ceeb1b8a4a1ca2a8887034a06fc7288f2136725d5aa2acf1d01ca03a4a624f17a6823c7478b80eb01be3ae417c8deca683124cb364f179e2e6dac1d28e33029e28bc1c1803724c222bcb704f178cc2199c78b88af112e4d0475c82f91bda5d840648dc50a3a148ca5e8f1b1d1660241408f24a683198413e8e8b26820ddaa28c3832dc14a1e45592871e2f3c5cdb55287806e3a8c025945128aa38cc0a792872d8e21e4b6b97011e395b5ea2a8e33020a5b8c45584b709565b5c78f570181d603a475c99b31cd95b8ea2a8e331156) (q (ReplayFast.packedGroup 6 0x59c404f81b32d8111be04f820b013e2fdc0038a072ce2537475c93072572057c33086651c2a00dc43c888708de001c5039671013e19347a4815f09ca143c6e48bc12f1607bc6f84e15813e19345fb8007140e59c4a6e8eb9260e057c1df86610cca5ad42378e15275a37242729463af2e21e29d6c037007200d478d8daea60f39447239686a573027c0038a072ce25aba792c007140e198433296b49dd7041c43f4bf7800e281c5fb809f2ce21984332846f0a1e372c3268dc89ca71da41984e159c2a06b47294bf7813e2fdc0038a072ce2537433096af1dd65a947928ed7257258e479552b9850e027c0708035000e01341b78889006a21e444f86610cce1994b3a846f01061394057925100160ae4097824b36613c9604f8007140e59c4b578eeb2d4a3d24070803517ee53743268ed3050e2f0475c8f29009a21e444f979903d638da75cceb9000d2f0604f8007140e59c407096f71782022c01a86610cca0dbc44494629dd7027c070803517ee001c50396710cc21994237963909ca06b4b7b808b015e2224775836f1e5619347944eeb9dd60a1cb794f1d85364be278dcdb72d6236f2775c28705023b4cb588e8e9b8b01446e24a07800e6d1c5034e5f81ce03846dd4e51809a012c7524deb898a105c4cd4ddb9dd6001a5fbc15f17d7057476b4a3181d25bc2503d67d013d11ae7a596ff1e610b2674d8a311d9d027e003809f059211acb3a8a07036a6c52507c79110c9281e02196751e4a6c52235c09f000e0b240dc846a8bef198c5f58bf7141e1ae45fa446b809e010c33386651ca2033c01842c9813e11ac00382c9037e37a2164c2c9140e1984b1c9b6f1bea010c3df870b0e221f2c38987cd0f8a1ee40c48ddb1bd206ecd9393b1275a37ac1fd81df029237dc42c85590bba066cb1f8627083617dc6814a078e221f2cbd042c9b68e3c7204fc46b000e19843328ddd2ece6d1c73c92b91cbe0a0401c804f0086198c3338e71094a027cc0c8e73140e398c98380eb05922314bf08e25022a4a7404b96691e360a34b694f1b9cc253041aa9264859323ec72288891e36198433296b508de36d4272808b0591281ec0c8e731ce219843328a0701ca36d4b5a86471ce94e8e20b8c8c940f4ae472f82f91cc2027cc0c8e7311f639e473884a5050200e402780430cce19945038db5012e00c408181151c4a05549d14a079cc2012c7228e791ce2129472f828100721984332808b140e21e44439463aef611ba503d8191ce605840aa8e651c4a49941b48e68813f39e473884a51c0653146da80e5140e027c0ac815b1cca629c739409fa572397c17c8e61009639e41408039008619843328879110e027c7229b712ead027e17c8e61009e199c332809f2df200c47128103274769d4735c38d05fa39aa503ce71298a36d40728e031cf2129495c8e5f050200e402780430e161c4c38293a30f2e59a41748a0728c65be4712814f0cc21994db89250a8c7281c6da8e031c8a5b24444887d02b6518aa7cc7cb0f9a3c5c09354c58cca19842378e710a1e3c6ec0c8f1b1ce9518ec0c8e72a60f399473c8803260d4ae673c92b91cca0a1cda38e71094a19843338665303239cc0b08803260e52f4b768db5057211bcb1c80e509ca39bca2ac04d24a14c1e385870527461e5c6ac52b99cf26d1c73886610cce199414996552d62092c1aa83671c066064739815b25725ad401b82b9094a1c4c3828db505d60394aa18b0105f2398295cc711283a3baa797c29b24b53c963338665009e025c0188e8b8f961f340ed81d5024d394602787cb0f9a06240ed812697ef198c5fb8bea9c031c2c33087050cc61b74daf879888d7001c2358e01000e59d425886630a3a0e047288e8b0cca1984037846f0186001c78e80430f7e1f2c3e687c50f7206240ef93b1024e02e494e4f238836066a785c40904953806331851d070239bc2918f0a88d7001c330846b1c0258e47374e01800e6d1c7004189830e0622700c0071d7238040dd8eee9c0338047754bc18cc258e4794446b800e11ac7859b4717823c760da81b91e392f06cc99b471e7a126c239870b01861c4c70a8f2317823c9418a938707060e94a988e369e4b030c385871306212f06787871108e61c2c06185531da62f042198ebc97833b4c70a8f3d0f9a198433187b9298e3a3c1be835717822efc3588bc49e473854388870b0186154c79182f736ea198c67c4f239e7a011c0618ebd2d860a1447c81dd1c6d23e60a788f89133234444c4f218bba16bca8f4ed18cc2198c7684f1f89325f4a785db471ce13b463c792b89c8f0e94db5446b800e11ac7238e7501be1984332846f09ca143ca8e8db49c8f11ac003855b0cc2199426b846f1c03030c78e98192cea6cb427281df303a3b4226bc1bd03763bea235c7110ab6125c06f8047000e1c143028f0b08d63c740d181b51c023bac26b941d2cea010c33086670cca01bc04184b5096600c41258e591caa040c723815b050221fa78ec7110cc21c143329b1288d7391478b86050ab61c4433087050cca145c23584b31e37191c7394f17835e39a2785c6050e2211cc38580c30ab6154c3e581790c023c2c3048cf49e17191c302871108e61c2c061855b0aa61c14775851719fe024438287b910766cbc0e08e731c0612ccb978107112a2284096814d0b9d3bae330866508dd) (ReplayFast.packedGroup 6 0x5c6d680dd1b76397c6e881a11b6604340a088ab115e235449884810d2636e49c39b3d077e3c6c338845e802f004c6da87bf0f961f343dc88fb1b66078c6e7993b037237342ee8d2c8027018400380e101b619bc00b96b91b5a397c17c8dd11b7236146e384470d26004c6d88a311b66043402b80cf0902562cb4540cf9b0a371c2d486e11b95015e00b80e1002636c403096b901b636b433782f91b72397c6e88d851b8e1a4c02b8007088e013c06b87cd0cc61ee46d780cf0b52372c25b9339298e36f41be9b3d1b6e0d5c1c58b949463001c6c28dc7088e23ec0f78daf1b9e16bc067d76f1371004e07080170cde5ae472f8dd101b636b417c8db91b0a371c3498057009e5be40094057800e1984331804115ea19c46db4013802600fc6e2801701c2036c0678dac8027038400b8db30cde036c6d682f91b725ae472f8dd11b0a371c349804f000e1efc38587130f9a19843319947363236dc338801315ea0bf494e8dc307f632340fa814910b23c8c62d4013802e038433780db1b5a0be46dc8db70426001cb5c8e5f1ba236bc0838d851b8e1a4c223805700c200ec043801310da247445d81f50a8212040c086291b9d005e07480170cde001c51884572dae3bca2abc5a70281005e333866f0cc252f406d80071cbe005c6fc8ddf0ce26d146f785571c4637cc6f08053270e0bdc1c18e6d1c8e379471a88031a3611ec6b74e6d9be637bc10380071bb2553c6eb964b03f5378606d80171c466d146f780070cde397c6fc86670cc252f46ef86711bc21a4c71a82970cce1984a5e870b0e261f343dc8dfb0f222604b3194db2d3a0c54216885c9c6b37cc6fc86610cc637946cdc8031b35388e06d8017368a37bc003866f1cbe37e43338661297a377c338803d01ae198c25b8e231bb2386c6f0869315f24ce4d9e8de50716316a711c4b70aae001c06d8017368a37bc223866f1cbe37e43338661297a377c338803d01ae01440b49339010a37941458de10d2637d449399e309ca59626fac21300c2017c46888c911d20974b8a83c30d91155e06d8017368a19bc3338661297a377c01e8e232e6e00f400b86670cde1984a5e80db1bbe6d1471180510a3a37bc0038e5f1bf219c403080d70f9a1ee46fa8e351bc20a2c72380851bca058c2ab8dd69c6b001c22386711c6a15026fac0170cde036c2be8df5130237a26fac0db002e37cc003866f1cbe37e43338661297a377c33887cd0f7237942ab86491bae070c6fa4e238a3a036c6f780070cde397c6fc8671040e19843318dd91c4601bc25b8df30b5235b43498de105ee06240fd4e2381b6376400384470cde397c6fc867100c2388c6f985a908fa38d649688d508bd388e06d8dd9000e19c4337805f01ae19843318e1b1bc21504349893315f2234499c95231bc9386e029938726726cf25f9c05d00c22fca6c2c53b1c0d005e00b804f007a025c0c3929c97f3001c22b9b670d266d4200bc04f007a025c94e866f05f2397c3338661297a015c3df87cd0cc6005c06a82fd13762fe47038e1b03ea3614c878e7f1d1a3a240cd86932745386e08180070e221f2c3e686631c46049c7138e291c6a6dfc0e18213088e567c64686011cda2332703c6630cca5eaa6c2c00717f219c404b80d50cde00f417c87bf0f961f3433086630f7237140fa993b321e6d140cd8e811c36381c6c28e129d031efcc87819b0f9a1ee43e5993b000e19c417c86610cc63a0477f8e9f1dde36169a286931b093a060038671009e00f404b929d0206017403080d705b60304272957708c2001a5fcc66f012e0bf400b804f007a4a7408182f91cbe199c33094bd00ba017c71f8eab1d2a3c546e28e1d1eb61e44740812f113a228c46588c72f0e53045fc82b92cc53a063338661297a599c4c08f029cdb001c01d86610cc6084c338886902fa361272fc4b91da12fce5f981409cab111c23e40178cde025c027803d253a1f2c3e6813b024e0bf472a81030cde0be4027805d01ae04fcda28017071a0e2c7868ecf2e3a0a5c0b6933b1e25005e0818ea11d4a0e24b8e8e9b1d520a5c00b4e558cde0bf40e0804f05f2199c33094bd00be22c44688e551d3e199c33094bd007a017c06b838d07163a247678213052e4fa40b6825b010a3c5425586931e1939564688e9f2f0e3a1a724d3db027d2fce457893108f919be0738bf31cbe19bc09d804f007a025c94e87cb0f9a392475b81ed024e070475a4e49adfa39240e08e089c9304ec3e587cd02526642337c04f007a025c94e87bf0f961f343dc866f1c5639b40fa8e4932763b0c04e889d116a395476085dd030605240f98c35082a3ada72ac1c72dfa07cc75b4e1584e60a1414382811c2a3ac2658c6610cc632c2725c6610cce09cc13e824d1d252fde4509732940f1e2c2c5446f81c20274a529756813f126c9304007800e60640039993000e281cb38809f040e19843338bf708de09cc7258f4b17820a14b2a824b1d7e0d9cb4e94bd21c22194b394e4b800e281c33086652d6a027c23792b905022fdc13982851c2a001c5039671040e198433396730c9a3a3c1259b192d3a43844324e158e26198438286671d02392cb2a4ddba4425b825e0cf4b05023a42237c0070cc258e45fb83bf1e4a4eb42378dcb013e001c50396711e6e03a4a6e93071bb613945e08e552db25d5a5e0c007140e))) (q (ReplayFast.packedGroup 6 0x2a145529381289e1cb44ff4427868251c211bcac300e600fc020807507061fbc1e28339082a0f7c8658ff920aa109c5659a790faa69dc0ad94d311ee26fca9b838f114a09d411b4427958601d403b885b15ba2af455686e70d72451a1fbcad3084e61cc51f8ac303160ac41fb83fb0f7a0ccc1a18a1d0fb20f140208043240a101c4ff8acb28362754478896d06b2603c11986ad0d0e2ab2202c405130936c63ea960e9b3712fcd134bf98112036470897608a9f186cc68854f010a2b4c6cd854f010a2fe4552862b153936b606a876708560c44185871704de692a5fcc0d50856006c30d973d352e1234aac826f17f2605a6cdcd9b0a9e0214542862f1539366e2a780850c36634456948dd91ba521262dc2a706612fe618582a70f1e0cc256ec7e134b52ac62068a309517103c4c24a31868a0d04ce34985854e1d0cb66454f8c36634402780550a9e261454c819d085619ba4c2c61b31a2153c499c62315d523ee02980510f9e1f041de466f80a6013c38b870d0629153e30d854f0856588c3138a8d0c560634547454f80aa014c027861b0ece5f344c242c9895269620cbc19706a24b2a0c8c035008e5a5a067d5252e3502ae8c598392279005e30d93ba8023004c00880171c4a06ec71840578a6e381a00bc0110026005c0da81c11cd1005e0088191002e0044009800708ae1f2c3e686610cce049c05580571bba037c06e8e711cc612dca5e8e5f17fa035c008803d1c36004c7018661156254c499c937e80af1f2c3e68127002e00440b981bd365e015c06f96bf0a9d015e05581bb1bd1005e00880cf059206ec6f48011002e033c0c882c903761f2c38881bd0c026cbc06f854f00ae3bda2a7c7cb0e22180400384570e0a14449ab8f3880af199c0088661297a001c0549b451cbe015c7028dff2f26387202bceef020a16a402b42c9802601747398e031bba041406f812d1ce22274da288a92e3a39ba0c8c01303463c5a067c01100261f2c3e680ab024e068ca7c40178f961ee400880a900261f3438280171cc639cc70180dd01d604146ee8e711b0a02ac7378127032216a40d881af1076015a00bc0110e221f2c3e681bd03466cbc30081270156005c0678df30b520b22067c0df01ba3af475f9b450b523aea00bc0cf0592037400b42c99bc637bcda296c2819f0044054801701ba375c0828df301d6015a055c03d0cce1994719405780ba018400386612b4234bc4ad8d371a5a181c39387d710564a64c8b40179d8234dc3048d2c8023004c02e80070e261c1400b80e3019e153cda280111d76398c7158ebf0b52015c0dc81bf1c120bac08295a101562d6a02bc00708ae1c44382851900ae3b02008c54f002e036400982c900220e0c9c388fb1c4a37747358e608023005c06c801300220be46ee8dd92a62375c0db8de880230b242a78e5f019e6d1400b80d900260174030805f000e19bc47d8e731cc26dcc73784470b521204bb8893300225c6247dc17111f662c4b688dfa91f71efc38587130f22598cb4e8bfb321e2182337c54f1cbe033cda2801701b2004c3df87cd0cc638946ec9b7f03c20ef40f18e3d18890b262a78e5f019e6d1400b80d90026198cd9e9387059223ec3378e391c7e38b4dbf8a3091f72a2c732466fb67a4e1c72f87b9368a1c1433788fb15ba5a0c50781b7037220ea56ec6610cc631746308c4917f211aa545c6631ce639e4db98a3190063182337d6ed2d3a6cf49c38e5f368a198c507968318c23124a6b85a91c7a078c6f742c9b67a4e1c72f9b4526fe0b2433796ed2d3a283c720838b1d5919be3308663146238e471f9b7f0cde366a518ca8b14610b26d9e93871bca07841644a8b800e115c330838b1d4a3aacda885a9100635ba518ced707163aa247dc7cd0f720df43308663186e30e45c78bf92ccd153e067801701c6036407280131ce237c475e82f91d4e3cdc71b87bf0e161c4c3e681e11e1e0ef40f181d5071a3cec42c83fb0b4e302c20b819a819f5aa447d801701b203940678df1002639c4385871103c6153a47dc0cf002e03940718ebd01b237c417c80131ce2035c3df87cd11f6020c25d84ad36ea28c40f083bd2e9d28c600b80e501c63af406c8df105f23a9c71b86631da66cf41c58c3891f70be4753804f02e638dc00386610cc6199424588fb267202147699b3d05220a641c58e8f1e7a6dd43388c5a91f73ca471b87bf0e161c4c5fd990f1e76066c2d786271515033ec0d80ce8cdf001c22b867136a259741c58e26819f12dc00b80e301b2004c06b8ddd1cc6033c29f858b0f2239ea067cd850026397c17c9b731cf239bc0278e25096e035c00384570cc2198c73b85af1ada2b74b4693390522531c0b7933a80af13bc6614017802e371c0098db500ae078c6d680df368a372202bc0171b8e1c443318665368a4b8424840179b62005c02b85af2e2236ba02bc0131b6a373c02b81e31b59015e00b8daf000e111c6d8806108ae1c4438280df01ba37246dd8e5f1ba2015c28c8dcd019e19c46db96ed36325a749ab818d03a1033e003845f1252229cbcc4057802636d40df8dc0802f36c40098db502d6005c2d785a91b9e372c02b8dad01be5afc6e44017800e111c6d880171b92037c6d688fb1b6604340678dcf0a3e2fca067c0df1b5a015e00981e31b69005e0098db5000e111c6d8805d00c2) (q (ReplayFast.packedGroup 6 0x203cc114e8f8fae56f2746c70733b13a2639997fc9d031f64caf4e7f8e4657b273bc7d72b8139b6c8991149cd71fa4c1f4e618fd2610271fc41930b938e601d973e9c6f0d14afa4687803212ec14c8f5c800b13acbe78889015e001400786869c6b113cbb34e338cfa38c634f93b28cfb0d1433e4e2d89d62952715c14f020a16bc6e296a29c4f424421a913c9c4b21c448183372ab61bc41f34e23885a1d94a3e4e1b8fe65e72708c0190e266d32704c4db2fb5381620396449bff2aa43048ace9bf71344bed4df98e061c1c2a94df38e76554a6f2c15f02ba20226f1d03d0a4641026f0c055009e42bc7d185232149377e9df9355139515362a685470e310df61a2837c9bb3006492f92e49baf0064b6f4dcf893628226e5c03528c5371644b89312fb936ee223849508bd0d86146816d06c20f5a582c03501ca21ea57ac49d007603a40ae887895bb111cba54acb806a03644374ac382de5d6a55ec47b29dd2ac600c92390f1e1b7a556c0d50ece10949f84a8bab2a55c428982e90cfe5f4253dc7e90fe2363253ac7d51a8129663ea87dd17a52956070975694971c743f685bf3351291e3f685bf2c0d28fe3a6896f128a1584a094a39885a51aa51ac4c10e9a14a2515c56b277e187496c89713485260e6a7833711ba0f8c6a782330d5a260c4769231304e617caac9b40930757ac6b048dd8fbe0a7c46e89830866395a50ec0190f924c9c9734a1784de605cd7b4a15942a426c2199084942b10e4d404a13893e116a504c039295127fe0aa814093ef1bbc41449ab836e06ac0fd48f9803201449b2485daa822aba343c03b09d612749fc44278b7e457a202c7df28ed0fde3f693ee878f1cd43ab879486771fcc19d43958fd2202219dc625107d01de19a8a8480eb3fb4807864d202501ce4f2896f320101c620c831d23fa61aa021d1fd108901063a5876e807f1884cae99d4807b1d2c9514033809223e200cc019007a2b0c3ea803f0066010451f825714b236ec50e921104660f0c19a97bc808300cc561804113aa25b42138686808300f401f872d2e4e2b0a019c03f003200f456187d50fd201cc038807500ee506c4ea89cf12da47ec019854f13564c2402086ad084e201a020c041008655645828af50e661a12019c019007a2b0c01f87d52836276c43a89d512da4d4439687e900660e541e383c50832603ca379aa5257e10f4253815f050a0c6c363833b126a012403343c78082010c5238a4b0e661a14ac686ad078e201a1cac07500e60f7c00c803d158600fc3ea941b139e47ec15c881f107a01c43b4874b063a61ac42e83311082442451a8dbb078d00fe561803d0032010402189ff27022af42b686ad0d720e54556403d807a2b2c504803d159600fc20289fe807f2b2c56e803d007e2a2c4fb403f8032095c6e58aac807b2b2c00c8ab11b9e2b0c01e8dc51562373c561807500e600f41aa83e10466010401f83cb219100fe2038a58807b00f453d98ed145500f651c83f7142e00f49818a14807b00643f4807300e200fc01e807500ee095c20b8a130a9e210c4f08903134205e430b81d094731f5c00c87e900e601c403a80771bae285c2008a5504ae105c51c854f0682210ca3889e3077e25b440393e714e9375e6eb98ed080e28526ebc01904ae372e6e58a3e9b9f2b745564a758d5a556453a4ab195962ac456e801900e600f4020804300ea615c5618aad147e1f5c12b8a591b7628741ee83c30832610455e938113fe08cc7bb90cd21924354277883121a12ac65588ac28d0f1f5c00c87e90d0d372e3eb80190fd201d4039807100ee153c21384171086278c4b68687900e4f9c356868695632b7455680191516658455889ff14b228746e2c4172d1d28265458a089b870f0c19a83589b7b01249e34dbb86865102569c23329052ad6906921535112a963d4899c953b189cd444237846e1462542c659269d29b62df87ed101128c62c895dc8dcf1c7c41446c18e564f3a2fcc4eb2f150fde518984a878f0f141e58a12832b0ac40ca423789a2162a00cc01915a5006e0ae8ffa80330fdc11b86c114b2006400d98d1147e2a14561807300e201d403b83c507be0f1c565885b15ba2af42c58aad0dce159435c9156878f2b0c40f87d529a621949c089fe803700645428ac300e601c401e804300ee006c2f985f90bae2a74b8785bf0a2629b42af91cd1f1a13bc8d5401b8d82213c30d8019150a2b0c0bc8073007e00f400d8077154a076426585d3153a12243f685910b7e17b44b2895512da16cc2d8847508f62ad487b9955147e1ab44058389078e400c7c195972129006631b98d10eca01cc038801b00ea01dc21880d5329a36ec00c8717062936ee218994d349536e60c888ae92f70354be698168d832b0c4e0876500e601c403a807708625eec9dd81ef0c6a2a7499287b50c3618dc55285bf00322ad45428591062a1b0438498cb155908de039801b00ee08dc56185d708624eec54e93250c6e16fc55a848d12f62a124c2c7fd2f7525ee23d91c2914b15948e9423787ee08da343d559156908de2188a5915861d9403a8077046e28fc213868710b62b7455e8aad0dce1f5c35c871d2ab22ad43f5874912f657c4153831d13fd1a1e52c82370d0e28fa213c3bf0796109c50e468795862b2c3ea807500e601c403b854f31a218dc31a8865153a) (ReplayFast.packedGroup 6 0x68725f4da3f17d1581e01d93f8abf716a456f4dfd9bfa2fe46ea55f5893a5dda877c84f10bd43a638287110a29226e291978111363952872c0e510de21f444888892ea6157c0574365868a0d943e85069809a012c8345083a1064394142827721dd439684190e504f6441a841c279050e0a0c874506784f60a1c833506ba0d609e484155edaaa20302ab5d56b1b75578e143992a8b132a842c48aa8abb735642b58565197d575687b9829280e00bcc3a4e2b8a4e38aaae7c4970a3e38aa8d8c15910fd3e26ae791b11f2613a47c451b189d613b48d855cfa35a3e3c27791d6a35f3e4427591aeab833eb4291911cab7b3f6c292851f1f8d56e67b285231f15402e7cc8523201556de13f8283218d001624e80049eef3ddc888559f8aca2d524bac55f0c3e193c4ba897312da4aacd288808ab2f187c2df89612b8901c61e28070ab1b12c42c653d78b224f5cae2557b853e1cb4d6783e6a44f489c54e55718b7e3adaaa7c72112de24ec27895fb0ed955161a286631002574a94fc7dd253d550e0b880fd1bad5506330873f0e3128763e68a1caa4b0a7c48055238ec251e2a8ec8130ad613143b889a52556694c1ed52a5809e4a9210ec21d04913f9e0ad815f02c23f9aa89c0490626031c000886eaa0b03e4258975c940f12e4503421f8cfe087c71a87d0911f24744474ffb84360bec02984b50cfe495cd178ffb2e8553e6082968a9c370cdc3ee8e1aa8730d14a1c5331a66210f40a8815f0b654dfe327937f0ca151de3b39476a9bb088c13854db857e2fe2a6bc705106553163fa87f10fe63112a5bc1fb03fe035431c54b18c9a4172a54c64d202103c60788084a94b42148af864d22b1525e8088fef0c9a4052a48c05100a60ecaa46c9710ca15216029828f010951de06a93d897d32fa430e8bdc8d771aec8ed54718ce22d7a638c2f921e131ae638856b0aca31aaa36cc0b180e262c602498397ae2da44c18c94a8d7191432191d2a8c71c24381988ea6b3094c9a7c7f5071d34666b58d18908f1d4c4239977269e1fd46224d19a6b23462410c6ef0f4620842f246a38eb21a8a913c9e710e6489aa27c7a323f151262df8188a8830cdc1f3524389be490aa1ec60d1c7d274632989d110514fa630593e8a85b47fca1894a291bb0cdc46e4b15950215ac58a54278e4215ac3ba44e78e960a7c18e841710824d24a8889a309cd38fe20c87f5067238fca8689cf1051504e040943ca81f0a5414d837ca7e31c842b598e6a7d31cacaed93bea6b70804b1a82049b5b36b49ad53dbb2362c229e7c33715090d2e137834aa78f18746cb53c5a9e6352a227c44f08d9046e300811b02714ec614b829305c94eb639a875710b61e4a9d1c03501c649829c4c0492fca12649e24ab58c4e2ad21fcc3f92b461f341a8920ca70f1854a1a5381898a1d2c9c4984513c94dfe0748809100a3794a1346f38dee1bcccfa5367821a06029b2d3550c42503a724c62126aa210c4228969292100361a08378801709dcabd8895018a002c0068e488aaf04342ab40c98a4a03221a5c75f2ff2121c06a842b062a0acc157834b00620524c84535d895614ecbe043e98f620fa29aad3550c42279ca4d8d34a6ab18844f39496a69f1d3cd665349853e1d2c18e99d1310d36b630d98d11b594cf60a29221a4425d4a04dc09b018109a613486d733413bbe25c858c9b5b188430e861b1af235ac400875f3236556487b826f090e10ac6d680d5302e3bbc2aa82a715614cee34e923ca6731344b1380f124d2154a993c8132891119e07f964908ce162a98ec71f296e6a42973c4c527f542ee87190dd0d2642ea972c03500720c741615213882e4a344f0890310e2209c3d29212a5531c949549422a5871d6c3c952a1a3d24a8494d52b9b4725f6a954d367007200ec3ed8676a54f04340bf527387165662793c0e304ee4d7479341898fee11ec3a88629099616449398528803300640c452a580324cea94ec01926794a6600c9b26a49f0064d9052438032616a920c019300948fe00c9782a4730064c5f521580326a1a906c01928d90ade00c82b6869700641a551f3803264328f8c01932f1473600c98b4a3870064c2851ab80324d228abc0193025451e00c962a868f00641a3511580324ce20ccc0190331434600c9238a19b0064b6d45ef803217ba865c0192b6d42be00c92a8a14b0064a58505580324ec281ec01925493d7600c8f5c936300644d85013803247ca807c01925853fee00c92a69ff3006494e4fed803247c27d1c019249d3e0e00c9242806300640184085803202127bbcf81057e4362052c0a509c53d26b8288349e77006425b931c88e3054c09f42438106141cb96824308e13ca62729aea9e4b1874a27456f8e4215ba78fc04d1e3d3c8e3149ade8d331f5c34c4f1b8c42523278bc7ef34793c563ee98529b9f01346e74a358ac228d2515c60714553c4e392982e9e1f1f749c24f0d8e1a64f2777c767359139863eb8e608a37053c28d4e55892a395242ec4ad10b93b5e13a97869da718ccd4b43c790b60f1a768c4292b9d3b3e3189adc9d870d14cab4ebf868a50b275ec3452b713aee1a295d486f30d141bc437f868a0dfa1bdc34506f53ae61a295449d6f1f64af14ea98e1a686237dc8130df53a9e39998fc9d4b1f64c7548e18fae2382750c34524813a4e1a2923e9d23)))) (q (q (ReplayFast.packedGroup 6 0xf2c5c658058fb22f52bfec615249d5fc602780550aa10fc61a883f124195fae8b08435234545968b291a4afcb31ac327499b898a266a196c32b065a02124fbc60913ed2746395860d0abe2742befd28519e920864148821104d27dec0184170c423924cae89e10bca21c44fb57dd8e6e66aabe9c75b34d95f3e9568827139e4b648fd89d2af8350544b857bd93c23922a40c72516bd4ed63a9872f053e609ca40931b0f4e4ed228bdb6515f10d8e148836289a7134c28b5521af165484b5e57b58ed24c32bd6d06b2161108e3b2842305625ae418a530d8dbe48cc98685d689a7134cc7957a1b6165e84858863f23b55e8631e864b21714a5e38f92970dcd0bfe431932085e70bcc17f8718a2cb42e421a9164af3b1c7cbd686e6af2f1f9430c542ba85620a2bc9c447092a1202bc8c8912d795e3e92b840906ed37164dc8dc5115d5e1e4438a54ad170434b455783a9ae5dc47a9577b8116547abbbc2b908215dc69279356800b0394002529983c24a625f7c31717dd006e0ab801aad5701b4b5540c981be03222abc15f0aad139e39084e6aedf1c7cc774acb808e2b2a56ec49515b9599e0a7966688471ffc2114fe182ae3f82bb2c2752fbd0dd63ac83749c231f347084ed18c6a3b42a23c68b36053766a488dd88b6b1ec42da4a8b8fc2511a50bc801142d04ae01b812a8e7f1cfc5454dcb81c2372abb0c7dd360947ce40d91f2a2af1c5c8ab575d9c4252cc721574f82de5d8aa6bc7b929ad5d2e07e858aa4433e4c80b8fd7209248844dc56afa22e409c1c49108ac7707a450aca152d5d40aeb1d902a846f06bc11b536781224d9ab9cc76733e25f6a5a3d9f123e525fe4bf867496732d1c4728b3897df1c3438b9352891f123c5f75293a51e4a4c0205409ac5e50241da51bf864e0c94042448789ba46fa111c0552e72121c11155b1ab621dc2adec71d0e462d7a7bfcf7b08723dfa8dbc1c127552fbe5f78ce49f973f2c8db520ba9f6482c0604fdbab7a6aa47ed574381be03ac7d652f389364e8a882d10525e55cfe07180e522455be6b7c90f8ae671c7cbd699b4ae63055c0a88fe2ae5f18640e54fcb8a4e3f2ab96c4b70a255c6610e8718ae1f0d1c1bf5701938209c2b7fc0db01c23d92b7cc38b207d5bce5fc8fceade301ec1eb54ada64a2704a5656df8a261d049fb851709a611b2b6cd6d9225d5b6e3dc87cd0f964152b6bd6d703995b66875869322395b5e0e580bf0821273638189ccada722dc0c056cd94fe181c57856c7b0c244ba7fec76528f13fce7f784391ff93d8e7f98f6286c70d8ca04400b82a6002a04cc09901815b0e2f98618a9bb48f4a6e837ca913047ca44814aaa831c143888510a0db10cc836538b8e0a1c4428c41278f9a1f2c09342a985523fb28d8c34706f5451608a9a2aa20f1fb43f787eb18894416882954080170e2c0055105896662aa869c169023942f68828e6d086e451285ac2dd271540ae81590d3217a0a0488350ada16a42b2709c0071c26382c0ae8e38a13b427473291b11c055b0614c80f08dcb1b9484456bba26a4222b5cc28b29b95136b508ebb31753386383944c99671f644d98cb2891f1ae43598ce085c312b424742cf859e0b82b34d5890eca6344d034c2d878230b2406c7450a2d202e405879f101934863a58d20a17f403c2a94ff1a17e43fc1ab8ff0a95b1d949ec4bb5976a18245d74423884652b2617c565185d551e3839918a2cf18243068cdaa28365443b85135a18a44d215dc2bb17f143060e582db03993fce7f9910106ae4302775c1571dd5443614983e0a1e74f0c25d8688a1db5d94aa396b8a18b10d48b35033aac26252815d0d32189003e277800e97fb2ff4b348b5ea04340848a09033071643ca810d0ed20560e1c81050ed87120e348764127824e3fe21a9c66506a52fce2d7810d17e542d683a876b21691b9688691348447088c01846898dca1b7414a8688acdb1d8cacec5550aa21364246514b8a4e452a9fcd5890eca63449ec5273894219c4939966c801f5f3cace800ea1a70a1413e82832c76434a007c03b10fa22242779747001e4fe2acec8892b394316b1d90c4ad73199c3e8563b84e658ec84150c584fe0a1c862510d88724432b5bc8c304715ad6029828b010958d63e09728a4e749cc4444f6baea653847b5546b8ad6159453446bba8d61aea939c92308c1449638482af054e519a873c0372d6d41ae8ac84352331006e7f3801aa0cf419c8355025893a117a7b1cf631fe503c602780f09ebf035c7af804f010938b68298f7b1c5a446200ac01501813e8602980849ec74404812927321cd3d7e7b18fa101ca037c7af4fa19ede03647d04f6381c203a406d8f62a2434484cb69124a243193432491209b9f0a4414b837c8eeb12c4b1a41338266373c45147738eea1ba43b956b38c96448ab57d10920ee10d488b563581f258d2b55c05500d643dc1ef4237846e16325a4c56b0aca2d22066c0cd02015a8e3b0991aac97055cb2556978dca6bf404256878a0e5cc2b3ec497238159d6149837eace3059cbf5565d80a65972b36c2bf016951c615f9470accf04140a15663a02a192480b565f894e00cab2ec3470062086c1bf564b82b6053c80e4fe182a2057c7f05635802a5e4204fc04d013d3d8606e80e31ec1047608e814aac57227c57a56278ffe0d041da560f8e6e) (q (ReplayFast.packedGroup 6 0x49ecae246c18fba1b02cfad29d032e1094ccb82b509c2137c3378030b3e3067c15bd623056d678e8c090310b4e462251fc721147d677ed05964cb2eb49a4cba59d98eaa200436a97d109565e8ace8c25324fd672e9cd88250e5a2d7ac9bc485326d15162a291ecacd31ce419482a72cd20ba2ce4c1fb0a7e07fac31c75b0652618ace3c4372161598620b96611089389e713916ab36734648c4570d89aa5c32005cf87222e038c005470d8e166d142ac47078e0e1c343c9400ba22e40e47e09149001643d2cd5dafb34a966a606c9688b34342cccc9d19f086a457acc8cfe12c963faacbfd6ff01b23e92bbbc03524c221e4451888732225b241aa9776a1d3001c22b90e8b2f317bc300597799fa16fc679513b85060a1489d4125810601fc09256f1b6ee504cb78858cb2db1f34b76837eb2cf6574306995f9a6e16fc6af595da0f2330acabc08100f2162aca8c7912b1922fe45f8c90b28f2f242df8bd2b26b0db41f046bb8d7664d2a58d4b120a164f67ba864d1f1d1aee35d982cb26b1aec85946db8db61b64042541f8962507ac95c4b13155646e04580911ec9418e828864320c504967d18124b2331c1c3868796a14f501c853970cb20b618456757518ece641241cc735107159be2bc87592ea259bac89d1990c8e468ac82c07f01fe0cc4ab69412b17f12d4a4258a586820deac30c60d14e11e1e417878710c1444ece5989d212a10e4889585da1ee3022c2dd91310c1612ec1598a4b08b03fc3c78eeeb05b42e432090b0ae47056c0975087820e5e6cc8850798b7e3332836d08720da41e2b81daf122215ba63c88860aa27041cbcd8da4a9bf036485ed3672c365382154c81b09b60aa485e4389871211c2a66d0172a62412280dc1552035471e189951310de225400194dea243697c6a0501b82c2406a816c15d02a240b2839d1e1209216a48e3421dac5e0874c0b5071a2425334839907088cf119c2c250738c8e41ca039c073357101f603e9a70aba71acc64651b5893646d2addc3452ba556ceda78d62a03b054c80e54878fb61f745e654818e5a52029e7c72d16954ed62df8d30a21f09b418750d78faa521a846c7e92b66201a845c7d7100d1bf6c1c935684a3094477b8efb0c9239a21fbcf531e9a192473d4251a606612c37e83f7192a64141fb8c8707ee58fcb22908b167e2e846458c91046616fc1e590d704a244da845d64535da1d0c3e99913192216fca2c982d18110fdec82908b1a72422c6a296451a9e2f5c4c18659066e1f7c3a1908d322618e46b0997107ee3342845d645082e422c3a0883b32261ed43e98345221e18849da986116b62f249078d34a76b105c9aa89590c421fcc2c8884313c627844b69217179a2f4ca77927d08e61ab4358910daf462f3a845d3b5320a105cb22910f2116330c3038e4916b66b8c5e4508b882e4d544b486210fe616449df884313c62784481908b221a2eb29dac4172c8a6bb4aaa87430fa6644c887935512d24ed49df9860a76b330c31084170fe6164442189e1175a485e19b997ea21f34b420b87f30c4a210c4f1896d17966a546a0510d902a4f3a845cbb135c22d7a37ed2170dfa443440b908d30b61cd4c868839211645f4887985d03e26294b81510db5da1d0cc8988390f765554add990d211a5c8c845917d221e61740f8879131ce1804c5f910d2aad1bf6c2286fd25ee1eec1a297232dd11bf690b841725ee1eec1a297230dfa2f24846861b19862d6c9da8cf28dfb5c8c20b87f30c4a210c37e89e532322eb45929a011771646631284170fe6210c4f0890313c625b4d709a9516c9645e0c68600b08b6bb4aaa87430f76644cb9198452dd3321c5d087f3192231dcb749a94b08b56ecaaa9645308a618669a88e5305a30cac22d6452aaa6bb43dd87d32e460634b8181cd015204a431284170fe6210c4f1896d11e2279449d9861175a2ee45e68bd30e4e48a42df9459308a10ac5c75861b52a0cdc1ad83c1305a30f2c2dd08d0c661614c2e9860a11b616c846591390c620e2c86cd390b7e3582c84d4e9352962d638f874b33f1623ec479b08b0a7614cc5a59018e9e63f639699f8b1e7240c438957ab1e30634c9a5183a47a0c2a846d17d211a190c8c15861a2fa42343269174b0b76184c2d58eb8b06160404258e78102695ac65d61b26cd62963be98a4b17f1924ce4585db0ba19243259172b16b42dc8f0864323cd6116c229087221f1924325916922e610dc3c8910eb11f6c1c85986472161614ec29988eb14f5d4c4488acab14b1e14956c0f901351e76956879cb147062c0e749638996258cd4c58a18996258cd1b588fa17219248f15851a77e25a49aa584bb0a2612ac30c63b0c7e422ac2ed08b0c8e4222c2dd08f0c9245fac29c63b0c7e42cac28c85f3089612e42f9186b08b46043249090b083320c2af8c74a58b03ccd3450bd8e724b1283fc2571ab932a600384571d2e3ab4d948d9f2e29316662c88e519512c861ab82bf164139b673690bd20fd372600384ef09d23722c1fcd410c0e3332b3fd67f19c9380638587051c021e4ac1cc00708ae02fc9c543b388560ecac17c7e9082e0cdcd2691fea41f609c907949aabdb05d497f504d81f257b2811d03f209a1a4c81158238eb21562131c30b0eb609b413193d8ae5b12ccb965819800e128424a8f30b0271fac8ff5809878a) (ReplayFast.packedGroup 6 0x1e5c43256fda60e20c465896efad5252fab66c37d2d871c4c3e690ef36a95aa631a885ead4b5a9470153078e161c14b5487958f2a4c1ab54c1bf2ca3198c3309b630db958ae3e6837d2e9551c6b5896fa891f1c143858797091d4c1e5f699fca5931f343308667069e423e1bf9694a0ab4b242084ef7852e1efc3e587cd0f8a1ee4a6782fd20a93ad63c9974a9d2f1f341be96511ded396e9398e5a9d0f519c1bd4e018102380436f448fa1d2001c22b86610cc66c447558f03091e338a6e9c0071e82374c74b80049c1f0a5ca714dc1ad9a18243068a7296431f341bd96ef21d2001c22b8eb51c1e3a1c6e09b1116423b32793d0e90c313b763df87c51db93a2e38986610e0a0ba4da98b5e824f1c44389939f1ff2049c74581df0e193b760f181df2db53aae0038e870ce23c0a74dceab050e09ec74d4eab9dba09e47554e4f800e115c38887050a2a531c0d896a91c9e39a47078ecd1d0e3c0c779908f1bde3c9a5c0cb811cd1145e00384570cc2198c6cf85169cdf380cad08e6e9e17001c22b87bf0f961f1433086670f723c2c876509d800e115c0838eeb2139382e0ab815d1c153c9eb15971a9cb71c4c38282e9000e115c3309aac9c3f39ec70f8eeb1cb537be6f782f91ca13bde7398e031c8a287c0954e9f852e1e44c4a4e83800e00ec77b8e4f1d0637047438eb51d3e127c15f804b1e4d49ce00384570f7e1f2c3e286610f720a4c1b390ec9dcf3d443248f4a9bd33ad400386611b823a1ca388f02833306c475a80131dce37a438886670cca1864b618199304601bc03485869dcf06c475a80131dce37a62728de89dcf199c3328619359206626f4c0071b823a1c9398f029b8f5bf47734db78026471c6f441338026001c01d93071d6221e4928889f1b5e02746d940b5800e00ec9838eb110f2221c09980b51b966d5a099cdb71b5e371c0998dd09cc7004c73180e31b696b36b6181b121d152fe00384570e221c14d6651c7808e001c01d886f1122471ca5f5acfa5b61862a33c00708ae1c14333829328cd39c60098e7101d6398a94ac7130e0a595494a567d86d2685a758d67d000d3a5e74b82751d593a0e734815f1ded39967589b1b04fa3a0a5f5ce6517d639ca6f7c04d008e37ba79bc007093a127c79b56eb8f7e1f1402982f91c8e5b6a70bce172dd56b3641897969ccb05840af8e649d636c6c7584e298096012471452b98ece4ae2d64c06f00d21632d41c5cd04a1580639a960082036a0c0808f8334a96ab66cf8ec716bd6aa638587050f2a6d843cc4b858aca65da59ccb39170947be3ff91eeb52f05a4b1b96bf0aa54cfe291933eb5234664326919eb50f319c20a8cb6b50314fc2c259f9b3f2324ac3ac73330e914ce3ac87190a661e62d09da13339d69d607e9246a96352c482f5a71804e007401282ad241969b62559912a1434fcc8505a65a30e4604323917a91fb23f44195a598a161612c89c50b2cb159f624a849f1e5540b6c89919ea03b1294251967ca037406c816901d20f966463c58537345964f62b5848ea4ab49542454fe582b6057c7f250a9b61e679a850d0a11fde3e9480f93ff1b8a42a2243c27b013d03460688486a1c709fc14390e2b1372f9430f8bc4b01307dc50a574bb3fa6ca42fb56ffadfe65fc7ba54eda9da448a7e5d63d1f95592ec9e8f90a9db44747d691191136414a8b6c6470c9641f2847c28705024322844c4a7093e45b27f0d4ed2112423a7efcfe11fbd498ed2c974b17a53f2e1538fe705d130b66168be49f8b3f147e54c2d978a18b4c4d4bc5978a60246164fc58a3e14947e24fdfac9666440aa8fde9fcf51f4931830a8037006c7f39a64a037057c80d5a65a0fa05640ae8feab4c32ca43108b26a4cf0a349334e079c0e43a2844c6430c824222ba5c3c5171d5c662e690b2978b60245e255e589625d2a39ed5e5052a1cf4b8c5a5b87964572d2cc3c1079630f2c93d927226d695e31a9a5390ca4eeacd9c639336569464b69200b49b0f6489b59f5833e67d29a1c7e907960cdc20b95f32685690e036806b07c252428a0d1410ca516e63e7858f08f61fdc4aa92810b715236a0a948cb1ff0a7c40a98feb47f17348e95a3d8aca565a847d1770c9a423a6d8d27d1b6226fc3779a60abf357e493e5a398b22187437d533f892e4cfab05c7d52c15687606a933492ff1c744bf5823809e0154c115a1ba942311acf7d9ef0c5a18ac68459ef9a2a18bc6b24be5b43a2e4c1e28be497b31f543ee8bd880ef1fec03b527f8faa686a297c47b128a263429799ef24fd68de4cb94931695579e23d89d72bce2752d0ec3cb34393c8e31488130ea23c8ad15db0d169568a66a08257186968765f283c118a9686639d87e12ba9681eaf08771015212fcd32510f8aa212bc3834203855e443a08ec203023a08022d1c4150b4564de36a9936b3a31f5440255ab82ce56aac8ac419181949ee3ea8c90869720041a546958e921accc8a869504a611cc4bd434bad460d2a2d1c7d50b453c8e23d865b0b224ad4791927b12ce030c14e898d33a20c52d00d0f7191967e66af8257187d6796d449283294d168e19c85a334f132ce19b8cb2b27f679469a426d8ec209b435545a3b27e69dc2d188f71e2d63de22880a4abcf26344aa85b8a53b1f64af343e987d263da2dcc5b924fd48e694e8425355a19bc91c527b8996))) (q (ReplayFast.packedGroup 6 0x3d6c7568ca90026382c25088c3160104ce05a9b1901a6021c09287bf0f9a06cc77b96eb26fa04cc20683d932820ef2099c7bf0e162164003885f1cf63d6c75680130942012c70f4125b6d2397cb534011816a6c640438011024a26ecd99962a824b5a7438880d30f9666f400384570e0a5e5a008d69d057202d4d8c808701a61efc38887cb0f9a1f1433187b9024a66f40d984092dd657b4ca0969f26fa385c0088e290c324ecc272981924a204cc6da41999eb239ec3218f4c824b1024b4a4087816a034c3df87cb0f9a1c143dc81c7036264ec092848f010e1e4428588350c31021e05a81c70332034c0928db3000e115c9c885f70c2e53ecc618b81010e0bdc74d96ad1cd2001c01d80131c1621bc44880c51bee19146f845f781a602d40e38db3036206643e687b90f961efcc9d86191c9e5a9a0ccc7cd0f721f2c06987bf036264ec0e380b50bee142c0cc86188bef034c05a81c70cc2199ca5e87cd06fe4bfc0ba96a6891f198433394bd1b661f341bf848f271e17dc781448f8cc2199ca5e87cd06fe4c02092c7cd0f721f2c06987bf036264ec05a86610cce52f40e387132d3a265430c40b58e261c1460080b5024a0bac095c48f1bd1049605a96fb016a300406987bf0f961c4c3e687b9036264ec0928ddd091d04963898705016a0b9c3858c01024a1e5c28580f90f9a0dfc06986632d3e482cc8941258f2a02d43e6837f01a6218cc6883d8816b1c3433381250cc2093c1aa8c012f1e3a6478580b5038e398c0d9871101a61f2ccde87951062219430c945309ca5f745f58e073032394442a8e451c0604ac7394855a1ce384a386c7951062217c09280b501a61efc3e6837d20a9049605a81c703661c4406987cb337a1c1460087951062219400384570f7e1c4c3e286610f720ae420482e921da0ddc8158e630c32514c27297dd17d6381cc0c8e5124a236ba05ac1c71cc606cc382870b1802034c3ca883110ca1e5c00384570f7e1c4438986610cca49cc1748bfd10be21546e383551b0a391ca678e99010601ec0f981250e1a514c2c38e1709ca02d26c2c7bf01a61f2c382870b18021e5441888650f2e06cc0e387c52db63614079871324e60ba442f8dc707fe1c44cde86190b9a13942c092949b8f1c2c208962107b130066008dd30cce1984389870505d60d3c6e34dd39802034c3df87cb0e261f3433086670f7206c4c9d8dd3069e3776b4e9ace9ba730046e3d6fb0f9a423a600c7951962034c38887cb337a52fa3cacf070f2a071c72d964e8f2b034c3ca87110f961f34db08c01281e0a54cde81c716f71c4c38282e90e161efc4288f5936523b1cd3047959eb23d043228e7a81a7371c0698b7b13761e540e28f0693771e44507969d0c2e4c3a3cacf070f2a2dec06989bb2d3a185c2e6930f0ed2531c72f8057303237bcb418beb000e00ec22b8e7b1dc23d6c6cf801321c653524ddc0d30f2a531c3e6837d1ba6104470882f72c5606cc4dd937724c63b826e9c79501a6531c194962a8f2b034c5bd87951ba6066638287b90331374e0698b7b141e3c1c3cacb7b01a607140e381b31ba610343ca4dd3add66c6472f8057000e115c3308663141e367cdb28d4696f72dec6e3c1bd0372069c76e4b7b96f61734d9a4019803207226dbc00708ae1f3433083791d566c44b3f8ecc9b6719843319a7a96f7034c385870516f65a744188e012ce65d8c3c9930c96f7034c5bd81c5363206cc6d987cd06fa36dcb61832910c936de3e6837d0e161c1475a4db38cc2198cdb496d52ce52dee0d981c701a60714b75879508123bdc5bd96ef1b6d36be6da8db31b5e004c7754db7852e1c2c38987050f2661f25bdd6eb363219843319b692daa385c6e94795add61efc3e687c507b26504b7a96da83335a7474f8834820303fc25b911481a706643ca81c3038a06e406996fb2d3a36da069c199038a1e5438287b9106a06e40e186150cc2198c36e8cb12c025bec33386652d2a040409a863901a600c2080c6630cc21b74385871102da0a6c08086388f2b06640dc85cd0f2a5bec0cc879503862dec389870505d636deb588de896f71c4c38281c305d606b43308667069e2dec5328e8296f71c1433086630dba1c2c3cc8b79a1de371c7344a1f8536538a3cac1c50331123e3e686610cce3a1c12741998b9a2dec5bc96fb03322de450f848f00ae1f34b4e946706fe185c1ec96a12d3e16342c397c30a3a1e540d88de88f2b3ac470b871326660e0c1d0839f00223a648e38db71bb9123e5bc81992d3a1e5450f86170e0a1c2c3cb94670e26123cb4094fb0621287eb4e92c883332de4b7d8a1f16f21c4c3828e6503626b341759467033239a2732ca1f16f21e540e4870b0e0a217c43287970a1618d430c4a1f9c2e1e545bc87cd19623cdc7389acd21060decb3d938f1cca3a5cb5296f7020e287c43f50838f2a2de433086632e761c4c42f92c92b064b6ccdd86188f2b1c2c38287952ca22dee0d381bd1db92de698396fd2e36015c75881c7037e398c70b81b31062001c01d87130f9a1984877886507f65aa430c84e50b02160c94a96cd2f1e420c728806710f224a44438b791ce6564c6da4b799d622de484e8b7aa52b398c70b800708ae1c4c330870524e64a541748bfd06aa02d41398e99010a0f54db556cd8e261f3438282e92d995c6e418870b0e0a) (q (ReplayFast.packedGroup 6 0x199eac193e28ccb597411d4663987641fc64746618cb61acc6594657aab232322fbc7e9100d16d63f494f68af766ac2a84517b192429a27cd97925d5135eb37879a891f18243ce401988560062245c0a932fd0fe607f995087ef0364c5b42038ec2080a1cdc7d530090d861cd836087e713e4c95436385aa0d8a1a6c60b252226743cf84c50f5251842f2424f808e439211ad63d168d088e3d285b48337181c4ba41998e425472084c109335904ce01b95f4825715ec99c4127903a0fe2084c6f50de5034e0aa9388816b1fdcc384057895e38ca00cc2a7142d004e3e1822280231f84879400f8c524f5a003c72d2a49001609985cd000a004c008800708ae1c4433087050cce493c02b8019016a034c084969d29ae554cd978791049e14640cc8f4b1d2a3b146e8983f093e1724071827d001d042605a805700320014008924f0026001c22b87110cc21c14331866526ae0d34272938b2c1e068c92a81090bee0fda084c0071e96387472c8f3102b65c7a069c011000a001c22b95410332034a05ac0570022004c00384570e221c143dc8bed01a602d441d9b2f034a14640938584816b219405a40d380ae00647a580050c8e3cf205ac057003202d202bc011249e0014009800708ae08d200cc6630cc21b74008924f000a004c103800708ae1c4438287b9003220eca6b9553080e6cbcce78cb10a3237240cd983f175a4d0c6364019800a00449278013000e115c3e686610cce4d5c37e954127160d3cdb081bb1d264e3c5ea8609179500162e680130022001c22b800509ae4e2a002c0130916198c0088661249e00147a880071e8a127c01d86571c32034c0ad812b07e637342758f3900321e447608e1500ae038c0198e3b091e5a445628d531a9635044ae887f0cda1fdc08493ee891f004c0b287050cca595414983df28ce49cc0a490ca800b004c002848b836e122a002c6ad00223d1400386610e0a198c70c815b07e6373400c8cb12daa3ce476084eb000a331c725827d2aa6520c667448b80223bea1f9c4d70027004400384570cc2198c333801300da014c02a8a2f07e639d4db98e7915f25a34125969d16161834c1c8a7688d719c457c43f380265b940098a2f00d601bc00885d71dcd066600886610cc6123c09586070a2e493c38540578022001c22b9b171d15004e2e68057000e115c008846b27161394331866107e659ac0cc87050cce19943dc8bed0b02583c245870d2d3a20ecaa99a670382093c7fc8e1702061c4c00986491e562f0471c47139cde001a386c0570cc6004433083f307ee493c1a685f78d624d1c6a643f78022357c304924f1a81015e008846b09ca0fccb3583f71cea3d14009815f0c863d3c02b8f2d0022001c5f68e390f220a14760446b8cc619841f9846b091e04ac30385170bee1c2e69d86b11a7917de23597fd091d145ebfe983e891f0044bb8446b87e60664235848f2d3a001c008966b1cea3d143218f4f00ae3cb4223804d02be004c1fb84a10076115c5f687911d820a14033892908be6c5ca33965a891f0fcc00380112cd639d47a286431e9e015c796844709420134009815f00760fdc5f687911d820a14033892908be19b4caf968526d2493c890446b802265747a243f3833200447738e788333004400384570332550465883f6833300440cc8cb12f050666008966a82675b9c517805500a22a84b72846a825719843319698824b331c76d8cc881a7198c33086dd00222fb47a840b597da3d6a00ccf530023004403780192ad20064008805500a60144385871315422fec71e4019802201ac03785d7002228bc03686670cc20064b4e824b00d601a403781251062185c00a9b3535921e446f44019802201ac03785d7016a0494507801101a604945bc8018824b0044517805500a601443318f4d1c826d94afd8f3281a700440d980d3009e0144cb4885e81a700440298a2f00da3c2c02a8516816b0044b39801921de0fca00cca2f00aa014c02886610cc65b9c71e8ae715b62b7c3588f5736e5004638287b901a6004400c81c5037202d441a8e6913763bfc3228ef2816b034c00881b9003202d43708a0f033102d600881c30169006600881b9002200640e18124810f020cd3940198032004406987050f725d3c0e2883519625a9a00cc0110372021c0088019024b0714a3887130e0a0bac6f44087803202d46588086816b1f343dc87cb01a61efc00881ad32763c9a043c0190e261c1400881c505d6199c330834f0cc61b740d6870b0f3229943708e828033070c008c0d30f7e1c2c008808700325a74b7681bd0c2a06fc0d3996d02564e3c94c885917d23bfa00cc087002202d409281bf034e04aca638f07141e0062095c9b12dd6560c94c96d12199049605a80870022034c3df87cb0f9a1ee472f90e9034e64ec30c4087810e1c4c38280b505d604ac04387130e0a02d417580110f9a1984333834f06fe0494658961f1641049604387cd0e261c1405a82eb0cce19841a7837f0cc61b7400880d30f7e1f2c3dc9aa9034e64ec5bd40b5837a0042043c1bf002100668748db68023021c00c80d3016a049400384570f7e1c2c38887cb0f9a1984d8c813306fa66f4008883110a23d640cd8d9f365218845ef40118e22034c3e599bd016a6c643e6813306fa004409284111c220bdc24789bb297d123e003803b1cf6) (ReplayFast.packedGroup 6 0x2fe26edcf2b1b5e409c03d808300fe3e8c8759053222206dc0dd81bf1fea3dec895814f0116376c8968f030bba3eb40c081e11172445c4568e749bb736bc81381e303ca3eb488b80d91bb53cb6790912c9e5736bc813810d020a3b748294f279fea124c25b84b1095644a488c911d02b6111c29385a508fa54bc4964f0ba0a644b42ee81809e0f44440df912a9b5f076c7d68daf1fea074c0ef912d22223c0e8298091020e083c0dd81bf1ef644ac06c9af50bba448c0c088b91176228444b888b2fae3dacbc591290a3a1394d344daf836e4442385cdaf0e153bfe25c94849df70a1c04f4ef781c2036c7bd94fb1f593bce0df91109dcf020c1398489088a581a770c1bb22213b760d08ff49d9b068c7bd4ec78c7e44aa762c4ed2a3202ba760d11d1d7f14dca034ebba2523ad6324912a9d63125c24e911d2e164462755c507096262ac76480f90a0e12c43e58eaa9d5b036ca704eab81361cccbfa43bb820a0eec1ab9a7e9d3f0a6c7c14e9b8afa443a74cce991f6e4554291914e9d333a647d8851f1f653a66292914a9bc7378c7cd4e97a952405274ac64d22b9119e322864322a511960c784030316568a0c9cf951eea190c7c8418f83260d440c793e48327100c8ab92dd0e8a20740c982f32409064e05f84030556541c8ab92dd0e8a20740c9803132e62154179846527a214543de84669d271cd442d99ea9d171cac743d48710553a0ea62940c9cf74cb42fe4e798b5e16948224e75821a0e3409f424f811200d41274ddb871a376c0624e73a08245541c590fa9ce33eac1c58f9c9cdf4dac9bf4e698a6e5eaa732c6b30d5e32b2731d5810972397e25599548d6f37941e7843c898f11dc35b94c889870a7c20b87e9251a54444f084c70986240c4d083e7067a0cfcc12473f86521cfa72dc7e935c250c4d4d4e598232563c3414e51ac166c32727c4291e69392e27385c49c8f1034b004e45885a569a720c1c506f938f691891fb0c5a539a71dd61308521f0c20393d096a31f6ccda4a8b8e460c7446f896f15152d3e36793732c5e5e5259dcb51169e2cb42d18b3a9c6f0c745a54e33998641e42e686150c0a16546688ccd198a1fb430e8e33106268f465d863722fd38ce30a91e31c66331c91d9721038a06fc0e3905f202a42cc2378f909c676884714c63719753866431923a8b2b4c142ca45e78b2a0f8c70c8cc30fe6332c71486050c2a189483c884313c627844f38955255621cc328864f04163314666859125ea179c24b94ee8bcf18942f3979f133e04342ba84cf271a2522714c7350fe650e4312884313c6366e4b685c3975a4804666459598da170c2ca8d9b1c3f1854aa987351995366e2ca840d068a386466187f3107a4bdc3028cc5199a17342c8862b282a4d94bcf935520f2095c488917f22d2256470581f925ea4cc410596891f75170e63685951c32330c3f9874b251e27944f089e911be25bc48188751b3629bc2e28b4b2aaa675c3028cc52f3e170a70ec40d3385366e66187f31c324a3c4f2896f18da165401e8b4b0fe64a3c4f092ab2aaa675c3028cc52f3e267c6cd8cba8b8b1d2c391829f26920c744d08e7f08761dc421f827f094a05746e54595975a38642ca8cc28b8732ec6cd93fa8b2b1fcc19b95f31222543c4b688f114de3334c1787d907966a6c9a195eb0b8a170c3d9843b06b6039c140859510fd087610e962f052266da70cc417260a31b270bc7d50fd2667270ac3c10fba5c9421d86e92c06244a709c74b063a1c8c20b829f108254544d198d30c961dc2708c9e91c91382e310948c9c0f57ac1ad91ff100e056c2e3828110fe159c10586529c071d5436797ec8e531ca411989070d5a237c90e83c68cc31fac3304e018c124de42f24df78e3e3c926f8c7dd295e48426f7c74d13312a2e73f822715151236ca6848c9bd30554a964ddd8faa58326ecd27b18e64da464e4dd389761c1cd6b45558eb215526e8d9c72331338e395872519c537363ed8d489b930a0486c4dc78eb256726dbc47b001d36d61a298489b671ccc36d879297fb1ccc5fe4daf882e64526cfc3c11e292d36396872b1699365ecfc8d629b0b61ac60642c5863a0a7c3b982c50d5a61e2068c0b701a132ced148c8899630d2caea4ca998da33344728c188cc7198c6ac4c59a7521c62600d5d109e92ff614e871897f71f6c6a54bed85621efa002c00534e12fae00295908a670014299473d800a1cf25f4c0052b552f060029750855300141544b81800a612a1b2c00506c92dee00299a696f300149564b47800a56ea1f8c00507e10bce00282f2964300148264adb800a42d2562c00529112996002944c859f00141674a2f800a3fea10fc005043d026e002809a8a9b00142a64a17800a37624ddc005345d2676002920c92eb0014ccb495d800a4932051c0050145215600295a88fa30014c7a47cd800a492a3e5c00530551f1600297be8a6b001429a4301800a0c02091c00502450d7e002835e873300141cc4371800a0dc23dfc0052c49047e002811e8f73001471b479d800a55b23ccc0051d751e5e00295508233001408c4795800a497a38cc0050e311d8600287d08e27111c2404711af3e33f2386c7d51ac11c2e62c8d96805300a401784df1fd91c16a53949319991bf671f9aca8deb00145f08ebf19191bce0b6836d25fd19b63ee87db1761)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44ac0e28ff5020e6082099c24f20ee034c03d8083070204cc89584d70b0e5aca1c0c3131ef6093c83b80d304e64d740fa9123204e3ac44854133849e41dc1898f7b006a02640ae80d3077e1a847d681331e82602481341339f5a1a849d581c51fea04cc28e8537303a15a4891413384e601ec0418587224604cc2529119225e0b2436983808627093c04c83bf0a820c4c127907701a6020c26b965903cd135e83b853703cd0c4e04c824f20ee44b45658ec6849f02646d78f2b204e093c7d681e303c2445c1c488ab116e19e412ccf2b02f2135c783424f813236bc81381531e560efc139807b01063b847bd824f225a079488b96af071266a445588af0a3a221c0c885872f161574891424f9b5e409c783807b01066bd42ee91231e7a537a069c24f20ee19e404c911d049e41dc18990531b5e409c0a980d3225a0964766912a84b3022c79040d3806a026488e824f20ee0c4c8298daf204e04345f988af112e09641df827303c607947d696af01b25384bc080d30a3a448cba291289d9b093c779907697e736bc81381530712050488b85af0a1f0794896424f8626414c12c911d01320efc139807f00f6020c103850f1ef6093c7d68ecd2246125c4858bf3204d3b36041807b00fe09cc04c911d04b20c4c829850f1ef6093c7d697c31e6e44b2127c0e1006a05741278ecd2245093e24b824e9d9b01342c3851d29c2225443e8f1f1e65143e77b912b0a1e409c04c82071d992b2e1038aca8a1f143c77bc20701322b2e1df8541838e4eaa287c09902ba0c4c8298259223a2b2c2a0850e959744ac189825901066734b2c96b28a8344ac09d804d04e601ec04193f7300e5fd477b94fb22323eb401d84951596498430388bb26cd143e9ab912a86270c4c04c83bf223a143c81381530a82409c0d181d503ae07647bd8fad2d5e44b429385af26790c4e287911d00fe06c47bd8f2d20ee0c4c24c8f33892a44a4bad91189e5b3dec799912d03e23cb2799d0270b5e3cb40f68fad0a4e5d4c44a88ad29f206b47fa4f2d840e3c2e04c83bf1429143e04c83bf1b5e58ea12cc2590a1e36bc83b809922563b361df863f1d8360248964bf383e62852287c2590a1e1502565d02704e6036c565968b2a0222ac28e96b3110e38e452a91192a0a3dea565d0270b523cd22a0d07728a63aea287c099204e054c88e83bf0a1e3eb42a0905303ae0764b57912d0b5e149c0a288af112e5d4c76645418a1e3eb481382592256139488e8099021a15040f29117071222ac443978b0cf33b847bd45419f5a024404c902702a63cb2287c099204e054c12c912b09ca44741df81e303c2075489696af20a616bc0868145115622dc31e912309ae3dec75591192e3e06d47fa44d7a0a6022c7854259a23a013404c827309ae3dec01a825920ee36bc81381530a1e448cb9f849724c221bc18988af1122414cbc0810d1f5a0e240f091168a1f026412c90771b5e409c0a984d71ef600d4272911d0a06446424a84470626414c086850f01b23eb40f0911707125dd4455450f892a01341399261115e5c7479a4313813236bc8138153077e09cc0ea81d703b23eb4b57912d01b22b2c293831284b3135c7bd84e5223a0264139815d01c2096489185031c72446212cd11d009a125c6e5867920a6224428797530c8a09647d6450fa23a570428f825889af139488e80990a16143c891911909ae150483b44d7a23a111c04c8daf204e054c6ed84d72e86078c0ea912d17e6414a6edd11d2b82147c0f1912c8a83057407484d784e638e20f3d6b32255026688480831bb641dc04c91230c9a4fac8944099a2120a6c0f3808301325964be9957c81334424149829b03ce3aacb63911909ae376c83b912f00f6020c03f8fa321d6147404c858d09ca3b0488e844727fa1502760d10903ce3aac041807b1bb641dc04c957f2256491c31f912c865f06a482940998a3a0a4c14d911909ae431c01c807b010601fc7d190eb009644bc13989dd0eb20cbc04c8ef729f6414c7d694e1112a246c43e854102a2057c88e90272c6e44a2755d5052cca1d6475544d7a25e1294250849b2246446488e95052cca112c26b41e7a212376c83b8293218e00e403d808300fe3e8c875804b053644bc7bd81e71e663ce489681f703e207e481390531f5a3d0425284a10936448c76091189e830384139807b010621bc4858dcb1122448c27297531e7b14742c34f39a212376c83b8f378c863cd6a2991289e6741dc0a88157204e3fd41d091449e07169c829825983de44b20f3d1171bb641dc7bd80e10526431c01c807b010601fc7d190eb0426012c14d912f04e6079c8138151071a096446588d110de22c425384a12dc244a488c885d95863fd20f3c27300f6020c03f8fa305360a4c86390eb042600e46ed90771ef6445c7818fad03ce414c42e815f02ae44a47fa8ac3022a44647998889119e09641c18aae9e673dec04580e12d965d1c7bb8f31838a44aa42ec27300f6020c03f8fa305360a4c86390eb042600e46ed9077222e3c0c7d681e720a607d489680e1225e21744448a550c861914272912922460354d34485d8096233c43e836f04b2096c253911d07061a2c42e91289e070384875804b225e02240628895119e096412d8383071a1a2cb6c902710ba44a40af9a409bb70a4c6ed81d5034606947d68f7b1eee) (q (ReplayFast.packedGroup 6 0x3eb40f681752252079c81385a7225a16a488e970b223201ec46a935d2a7608462728445142507b60ba9129010641dc13581d51f5a0844a7d81ed115e24c407681752252020c83b8eab26ba446488e8e550c92147489599df34b108460ba9129010641dc32691230a163ad2099c1ef026507b60f390270106084483b407b83ce409c0419077115601ec0f6821193725a2c1978ff483db22ac0f6911703ce409c108838d21d601ec0ba9129010641dc0ea8fad1d9216a488e8303060e093c135c64d2245093e3cb935c842305d4894808320ee079c813815103aa3eb40778f03028907b60ba912903ce409c0ea8fad010641dc0f681f920a6155c896407b80f605d4894808320ee07547d68a150c8607e4896407b810641dc7bd88ab02ea44a40f3902703aa3eb403d8643225a07bc0fc9053222e5c0c077808b070610548e2826a82eb020c83b81e7204e05440ea8fad02ea448cb598645225644b40f781f920a6445c086824f115604fc1088f7b01165c0c20a81c504d74a9c13588b8849f020c83b81752d6644ac12781c3049e221c0ea8fad010641dc0ba91230c8a44b40f78ac31c59093e44f81d51f5a020c83b81752246191489681ef049e414a108c08320ee07547d681752246191489681f92d6644ac0e3970282eb020c0ea8fad00f64a940b78175221228547fa81d51f5a020c83b81ed03f2414c896863f225608449ae84e50a163dec52a826b111108460f39027010641dc03d911d0b5e26e4a5988b111560d541ab88d1110e444486383812c5e0924875821118050c4eac5968a83cf07547d6808320ee07d489681f300f62854321864502ce44a4952912283ab0754829808320ee079c0f8912d062606cc7634313810641dc0ea905303ce07c489683610c8a448c25b93eb0625079e1b081d520a6020c83b8a152e0605d40d996bf03cd0e16082981e86c30754829808320ee3aec1b0912d03e206ccb81436181060e8c83b417382a2036c1c1842f01de5a24455851d02e50c4e04193aa84d7020c83b83131fe907560419077250e225445081d5049f02747fa41d583aa44240419077250e224c443824f22220dccadb90c704d6409c44a88ad01de0e14b4587fb02f2030c0fd841303fa186c0868151116e024406d804726ce05fc1e0859106c10dce1b9962f07030ae416f96cb1ef50d864628039135221f41f385bd120a44a44aa8ac30b62125488c41d5810641dc9438895115a09ac81380ef0706093c03d836103aa0db41b48db484d70e041c481f704d644b21d1c643225109ae041907704d644421c4c381049e020c50a81152ce10e06127808320ee4a1c44a88a11fea055cc8883550702566c50a4381810641dc0fb912d0c8a190c89197372251093e0419077250e093c04190771fea2254189c8a10139093e061830b085601ec127910902da0f7a127d0eb01860c2c0419077250e2254456911104b2093c813426b8c7e3cc212cc38b01dd093e0fb81c51d8e44b20eac16d00f60f5a077c15129c9020e077912d03c6079418580831b5e409c077912d03b2414c08681e503c63eb4024807b049e00bc108820304d6086ca3b90c7092200e488e85a922520754ab4424f80a601ec92080831b5e409c077912d03b2414c08681e31f5a0794024807b0926093c89481550b52447425584af0952448c89791192e8600ecb838895115a5f54bf0813f22120a041c19267218e4494188424f81de44b40f281e300f652b40ec90531f5a02446d79027021a12dc2569123223a5ce4bc0863911261764b6941d5812212dc259912322325e0422393c882e722dc31c85d926cd034e029830a810736bc81380ef225a0764829810d010644a44ff88af112e22ac44f81e31f5a5af40698f7a810703bc89681d903ca078c03d81730626075407e808283ab03bc89681d903c60c4c03d81d500aa49020eac0ef225a078c89197431b5e409c0ec8fad223a53b46ed84971b8a2172077cdaf204e01ec127912902e607547d6804f01de4a9491f80852246447425985af22320e8c48e88b30c7a26e4ab341d5849e44a46d7902700f607542d7911d00aa12b492041d581860754127912904b20c4e25b84b3095a53b212cc07b248207546d7902720a60434127912900aa44742938259115e2fcc9f5910884b3225c49897532f0239547bd91231d5644620eacedd03aa3eb412c91232e86093c89481731b5e409c03d95cf223a48cc91f425983ae0754127912902e601ec07e84b70105093e12c90530342083412742599b5e409c2d3861b021a27fc455889f116e034c12c8f7a849f075c0ea8fad1b5e409c03d8ff5020a190489180fd1e4e020e7d0830a80f7020c7859453225201ec82981d703e241dc099c643225902661aa94b2810701ec82981a5222101eea298099077e44a403d90271b5e41dc3218ec080f70264894807b09ca0efc04190770266221c44f8a551ef65f5c8db8ff48267026403d84e5010641dc086804902c209cc4558557071211c48969117071607e48758fad051e0a2406d912f218e129c01c8878810704340b08133115605041c485a7010504ce443889f116e034c7bd978b1f5a078c12c40d3836a5f5c7fa40838a1e445a03dc0d301320efc03d8083049e41dc1898f7b026644b41c0935d0c8a448a1c0d0771f5a191489185870a3a5d4c449863f2756) (ReplayFast.packedGroup 6 0x98c38b91832c62514c5c090cf057e3df2484c6372e521f9c3e0819906724e0c20a890512124d444b489a9078a2cb24d4cd7f19da4efc4d44b13886206645958b132706534c98d87d513b6265c8b3860526552c4e5958431163e22c418b819916262cc459a8c729627653464686372e521ed40cc8763193a0354188963d06164fe41e297cd256611cc5898c98966b18dcb9487c103322cc49f49ac696631f54d8689d512da16fca374b2b963e22c40cc964316662cc45a28b410faa16fc5954b339676330a598c199082a0ce431b84312e521f9c18b8b65078a1f54d3b88f7165b0354d0f830a965765bc9db4b1f93a6216cd3e49d3862e021e31b843101aa4fe404399f2931316347778e5e8f6f0354218863733e6627cb36469b805a06bc9ad4661b1da2f4a10ec4152bad066610e87691806173431b99650ffa1f9c3da84312c861d8c40c87e31c7609c40cc8c13181a2cac409869a84e30354a3e82a70e86103ca1a8325062a48f413882ed005606c49ad41998c6e08743b48c030fc61734cb287fd0fce1ed406a84312c861d8c40c866118aa31246308b37063a18743a4829f0332307caa68741360263b42bb92692c5a1eda330c8150fc61a6c5988b33166a16fc5158591165a1984c768b1e8d371f8c3b480d50e4626246228c51063a16fc515861d1836449caa684d131da2f04c589a5b1729087631b93bb01aa590c34d821d10b6356462389b318a61e5cc768c1c93676a3ccb2421d8c6e65943e080d5043a590c6018c6518964b8c61089d30f2f16fc30e93bf0c0e259496c895512e2654ca77469bb2ca1ff410e86372c8626cc60188b1182a31946318c4b1736205432d869b0f2e164462b49b3b2ca1ff43f386372776590c42d8d59188e317c5cb92010cb61f643f18e3b137e314c60888130b220cdc4d947e38c2a63c23dbcc6117322cdcafe8c5c8d03635ca1d421d903e300cb21996525c61f04621881f180610c431b93bb32ca1ff43f387c125c6087445896430ec630cc06a9335068a16fc3f187d501aa4cd41a28c0513aa273c4ec895512da4b64439927d351a1a0430487b68d031ab499a8c0513ae237c5998c51169a0a7c3588c4f2f2a1a0490f923d07f20c2a3f1cc8d165639443f186ad0d6230346078ed324d21a0210ec81f180622c4b2199650862035497187b50f821f9c99a821d188630145c889d5181669445c44c439892307cd4693e918a92e4660289d512da36f44ea896d11e2310c5c88b8b351a4fa45c94c43abd66a6c11992010d5a5e546214dbd963e6a545984c058faa506c9018b2c8f6f16fc30e94ef133e193c23984bf0ab61eda3f1c6091826302ca5393e913aa30144aa87e306e936be35893e7077e3a82601c63734a50d1e1a283470ec12fce02780552fe26c04d644ba98ec610c49124acb8c1268e2552cae10c3a328a4c4c6952502269c06a898931060a74d6049898cb61d24359869513124a041ed89a7097e49d24e9da8d18ad26a6d468d94916322c421489a90c6e590c76898bd031607fc100914529f65cba4d4c6370852215c97188649217584c3e1926c9163584c3e1863725be0694965485d8c3a4daa1bcce4106f11a6e0c68757331617341ec8bff32be457476c8ed5226e188c208869b10ba0e6c3cb8ba932b22e6a42ecb17000a349a3cbd2010fb21fb44df89b32ae20cdc60a469b8b1e6acc67f449180aa00a424842a98e426a6caf798e4800b1ce440d8005055119e626d818d0c663fb22f0c6332ffd15a63a684c10ac214b22aec93b128a48a42a4cbf92741150684b81a31f09143e33e87608a17185cc0344d783164ada1f5c5e107d5122e3a48565331a4b1a1d1c62112ce279455285e487136b0ca1043818e961c8c18e829f10824d244d19a0686e70d0c200942886c30a0c143876e865f1f64a12430792ce27944e943038e96105c72592a285c3540c478930a84d719fc71a8364849f04540a5409f9f7a027c7dc824f2cfa3e62127c0511f3a027c7dc806b00da093c1c1959906aa0f82127c09f1f7201ac03683de842755ac096409f80a601447ce8e7105c2027c109826b1f31084e1818f65006a0b8402a8fc700460c1c245824f093612547ee8fc32a7a5d9c7d386690425093e170805300a23eac7ce8153049e04347cf81ab1f790c1e0db8fbc860707047de409f804201b41aa83031f4e092404f82df1f79027e036835500420c0c7d3824905c2014c0288e711f5609e47ce815300aa3f1c3508f65006a0c1c7cc9667115e3ef416a807b01c64e8c04f84951fba5f647e1430786aa685a181c2e100a23e740a983571f323ef40db81c1035607147d28f651f3e3f5cc8d968b2a3e22ac303978685c301447ce80551f8e16a4b738fd28427014c7d5821300a23e7473882e11f32685c1aa97151182232c60142e186ae09aea5a9666849f09e41c58dbc83db16a452141e786f662943e1940b29b9075602593d282eb4c941704133ae5a175a041c69b0a9255ca03dc08320ee07547d68175225201ec099905280f707547d6824f224603cc041907703da3dec070803500f622dc44381752252079c8138151009204340458a5502fe13949ae911d09325c74457864324c244b40fc853f2e06445cd058415225e54c4504827b1fea431c1b990ea849f05d489480830c9a41da0f6c1752252020c83b826b03aa))) (q (ReplayFast.packedGroup 6 0xbce02a805315fe422c9f386ad345a2c2a0a1c41325aa27944c68143001e57a4585873305e66b545744143801e57a420992d513c221c40a18b090faa173c1df83c5361a0f2c5248a05279a289a2e7c7330ea6423435692c282872b1c399841325aa278c4b689e5131a003c3ea81430ea6423435682f28287003c9e584130fe21cccaf48669009e027c02882f30d5a4a84a6499d11386148c0b0904335360e2c2e790df2ed646b40a1891f1b75050e45488cb2af2050a2e7d7152a4e3b5a179c05500a61e6c757870705e5108e8ac852322a100562098a95152e526c4f08871361a618c4fe400f802a207c007885e83db0ac41f7400f83da18d40074255aaba1f7419a8aca801f07b4425884f35fa206400a881f00a6011402888650ed21a0c34d9491084627bc5848aef15ce293c54a86090fee11ec81093632b8a003c2b3856304aa259c4b485c110f626344ec88e923d2508c366442383da0054341884f1032212c34d9afd0c36173c0c59afd00a6013c028949f08460c2a2e7d491122a441c2e78339191a297c52e88fb14ad24568838a431476292452288fb88f616fc304800e8b9f1f54407805300a20f1481085cf14ae2a3cd1a8a8c8b9f173c20a8c8d14be5d0452e469b80d601b41ef83e111f62d1a341c63703d90d0e54c932f150100560f68ac7002a217cd7e8b0b0fd618d4578863715d22a5c2df847b1bfe003a00ac1ed00aa013c341873510b600541a19a432aa6185431c859f8cde69521a1c85b068624221f7c053009e1d6c18a434386860154027863931121c5cd2a43438c2a50ca00ac1ed0d06216c30d8015068665841cccad7144229043ec869b28b10d0e203873500d601b4aa98343083e0f7c1bd81ad28e500560f6868310b61cd400f802300de00541f798ed2aa611a430a859f0c720e6402a80530042013c03692b9065252521ccc04f00aa1cd4aa9861531da104c40b806b00a601b41cc83df2b8e4ae4b51832912290e661a283990019245656b8a711572296c500899b15510fbe34181ed002a007c035813900d2014c00e804f0eb607940f881cd0392185c1f780c0802b216c39a806b00d2007c010802300da01bc2068831105a103c09c824903ca07c40e5801525fa18e426a85112f121ab456b8a5b1442396c500468383da1a0c4318ac10c6a2aa45388a2b154124264848ad68d07218cc7687410c2e2b04d7e96e70d064024036806b07c201a400f802300de04e4269846d017e4bec288833117de014c028907103763fc47b18565143122c64d199248d07554c010806d0fc21a0a3dbc59514fd1a0eb23988a8b9f0154027913f0a463eba247d83717a50e2642089a3007907b602780550aa22a2424787b703da188c2e78ad883db013c02a80511bc6123c341806b00a601b4b7399e11fa20f7c1c491b91ce607b21c4c04f00aa01446f18053008a159c323864d071237840dc8f97020a5cacb8885a92145173e0c685ce8f6f187c5508055009e5b9c7e885bf158d173e2189622891f1a0c45885cf159e1edc2478ad68f6f1edc57545cf8d06173c567490994b6095c52045cf9162015402785cf07122aa4bff98608b9f01ac02a804f00a201bc56b8aa91542173c31386131fa2378c53885a9277122c6027805510af154454447778c4a2a32341c04f00a61edc42b885b16321a0c3bb878d26a60c2c1588a6711ca10ac5294683809e01542a88a9912661cd4029802100da68b458788b10d622c0c3f08683121246e42af97b715012426029804f0d263ea429190fa9163015402791c91fb2148c8ec4857809e01542a8806b00d20144036806f10ae2a645499afd2d2e2a4454a86b311625b9c54685bf1cf24702458c04f00aa154454a8a9335fa2a44359806b00d201b4037969700a6511ca3598ed14320f841e5916290af218c4849afd00da01bc458805500a62c1ca23855f14f263b4514885731a22932484c8b100da01bcd7e805500a61594a238ab8916301ac034806d00de5a5c311890915c62b9c2b286b311612426d7e8ade9163015402791bb0a4e3f3242bc35500d60154027806d07060f041eb8e988f6f013c02a855115120154035806f0bae013c3138fd10f2f2b1c34dc5bf154115de02a80530eaa5fe2246c74d349d110626587a50f62187c70043918c3e4ad21c4cfc51fa9098e03f84313439081636798da80ff01fc9718080823b0f14043c3c117a50206601808134fa20c403f87410c6e1344b21996508620354aa6819d0ffa15dc934848d0d361462040cc03071201fe03f863732ca4eec3fe885b010e4c3c3db407f8332020420a8637180622c413196430ec6659421893bb01aa1f9c3fe807f040e4dc4599811d078a2e0c306843f25a2524a08ec4150672110448a891326a2240c1c8838f0276094c102831502f25062040c8b10332590c3cb89a9010224245a04081ac8618dc0cc8c0311621e5c4d489d3078a098c3b19b0d1366276c209887510ae6534221820700ff035408e808100fe371c3c893d893a7242463749b388764b4490149a993661e5c4588c73194a22c49f48c9c92131f542df946f137e21c4d86920316651e5e31b88b118ea32d42189729193e1f04d468ca701aa1e5a131cb1f16262d9c58989d30c6e10c442b994d163e22c418b81992c861d8c40c8909193e32d42df80d5062266dc9fc99f3078a) (q (ReplayFast.packedGroup 6 0x3c00a8055009e3f6c30d8ac10ac2174c21184e5003a0ae4390809f00a60c5c190830b08260794d5c93ff13ca2fe40a8896f008a45ecc7282df0d6a437a00ec00f002a2b04027809f00d20154029801d00da0cc4060807b063a4ae44fe8bf900890d3602a804f14ee2bb41a692b10c3615445484343952e07b6a908044828701a4036833114220c7403d408780d20154027806d066201ec18e8dfb13f9011602a804f2b723e3a021c055009e19bcbed401f802a003c021801f277601142e6805500a2079431b903923224d7c8cf40458b9a01140278051086207ea022c6bb311e01ac02a804f00a201b403781b1035a07c47af9a912141010e0078015003e0154027809f08620d0a00fc413103201a4029804f00da0c2c33794630eca316c38c4015801e015402780150086007c022808726ea1ffc0f6866f34aa2a3454a8a3b0b46295a043c055009e167c54c866f28c625d420b8a56808b003c00a8043003e021c263814326ea1ffc3b4806b00aa014c022804f00a2027c81c919921ea464406f849707be15d4803894d006e04140a788a103aa21f409791a704f20d54c9c9148898f01ac02a804f00de3b3c5468a950baa16fc8cf414387de1394969861b00aa013c38b9a55098e2a32043c043002a015402780870b3e2a62043c043002a1da400780550046013c037809f2332464424b8087200e0f7c272814308d24632043c08706aa0054007919900aa464424b804f013e037c02990f500a240e400f80430ed2011401b8e2b029e146c8d2889d114622444a7848724c253842ba91a704ee416c30684e50e5601ec8d190d70ef617cc2354087802a003c8cc80552322125c027809f01be014c87a80512072007c0218769008a008403680872bd2685c8038037029e15ec2ba933f129609dc13a888700f6436cbc5824905ae3e1a2bdc0552322014481c8497009e027c06f8e2b234a15ec44a94e120b6183478d91a30be62bb494f8a228af7014481c88a12f310f7e06f85751292252c448888729c25e2c82d81a91f0d021e80490db00a643d413a80552322013c04f80512072021cd0b9006828713a427591a303863e1a043c49701be00ca00fc043002a003c035805500a6011400f804f00a2027c1ef873533d60bcc09c9009010e40e48cc90f52322401c86d80df092e04140a78142810f0f7c043873500aa013c337897534aa295c20b8a9887bf013c02a859f152d010e00a94630cde25d4007804f013e01541a183df0a3a010c531857b082e1a6a211c04f013e0154028842287bf005400783de88476a7481f43df80aa013c04f83430ba63f6c28e806b00da1b8cd7e863533020f7c21183870b9d1b8e027809f00aa0d0c7ed851d0c72518ccfa8ad70d9b105c52d4343a332148c8c840878e6a0bcc036806f35fa1b8c9d64015801e005402a804f0c363f6c42b4015801e01b40378015010e0d0c34d9afd0d9a2a5c39a93ad05e61b8a366c015010e0d0c34d800f008615ee58b99810af6294234dcb1d00862a622e9c04f013e015402990f90a4643f21a1c055001e013c00a808708622a647ed81e5009e003c54c80551fb618e45758b190faa01ac03785d50b7e623c30983428b9f2454527457b809e027c035805500da0e0c1ef83c50845131e00e802309c66bf402a84c7151e2bb423d855f2379131e3ab9afd10324dac9b49311152a2c243d087db12ce1d447488bfd15f5021e00a800f00aa013cbf89a5509b6021c31b92fd16322a04579936b15d5021e02780550af65fc46fc806d00de021c1798ad735fa1b8a043c63716390056007808700290f765788dc1133e2ba2043c41325fa013c02a9a5509b6021c1ee446b95de29f4948930910861f9c9ed43dd958e526c5678a7125222aa2043c04f00aa15ec3ac8df9107a01ac029806d00de67ac17986e30aee1aac1ee8a410ba61ed44198835080e06fc48480872949005600a8a890087003c39a99eb05e64024037802308da007c0358139009e027c02a8053008a014402180df0a46402c81f90f9235243740a78105093a050e13a887e8087050c02142f3b3d60084011923b27ee1f8420786173159010e011806f08da40248d6804321bd050e027809f00d60154036806f0aee0f742e984230d9a474a021c055237a013c04f805300da01bc37191dd0d0611aa00ac00f009e027c209805300a201b4037801525aa27944f189e1131a25b40a18043158e0bcc57f84c70a46410c87e838b14a215dc37185cf1615131e02a805300a25be44db8a510aee2c2a179c7e910e2003c027809f08260154029805100da01bc179869b0d5a1b8cce885770d9a148c25190f92df209e44f584c68d9b01540298051237a410c87e85a91d451a6e438805500a668b49cd8af8898f013c04f805500a6011402880df0a4640fc87c96f902a6595a179c7d5131a003c027809f00aa014c022805100da01bc34584c727961b8c81181530b9e27b41798683237a037caf1887b112a2324ce5800f009e027c02a805321f21e6c01082b92eca42eca5e96bd1f151a0e291869321f90bce17994c88b9f1ac44db82f38a464772021c41325aa278c4b68753009e027c035805500da108c0218b1705e62c242bb83de85e72bec3ed872500d601b4037868b0fe21b8c3cd98b110461084530404388261fa417987d5211a1ab43cd83170085) (ReplayFast.packedGroup 6 0x2b62029c06900aa014c03797f90aee1d7c2c54045808a01cc028c06d00d60f840298051076501ce0228015107a217c036806b07c201bc2eb8ac724c6109c550404580e610ac022408782e6411a039c087002a013c41e885f013e01cc00f800f00d60154028905b232240e404896bf233e2b3c2d48a5d13ee6bca043c01500e61b32022c045010e003c0348053009e01bc209831507de024a043c0870eb6003c034806f01271d9c2c54087808a007c00a883d001e01a402a805300da4d4c18b96e9018e0cc43c79a2d010e050c0498a508287034c50689f7287a280c5bd89fa81a71fd4027805127064dc498d820713d267dc0fe40c7809e027c007806900de0ae41948bf90b1a162c05f8dd510a9021e0398a5a808b0a9c0398015008a031c531404580e600540228087146e024e4fa99011491021e38b829d00e6007c00a808713c2240c049927713f1021e20c87f50dfa4af442186050c1267ec576404580e61c3c00a883d00aa014c35586a92d561f043f386ad10be021c02289f904ae282a022c01508321c5c02a804f008a024c4f088430c36189431386212f9a66f46814093802a240cc0a8a5a810f27d45218a4f0b7e3942039c01f28e5008e0a1800e803f007c0c58a5a803f007c0bc8015001e01a402a8053009e01bc20b8093004601cc0f694a3263627a495e808701a616342c584d10ebe1aac2ac87e733ed07b65168609031a288a069c2a706521d6c9a940879616182410b40738046007c3028015107a0086007802100da50d4c03840f0e865c14c2d87910efa555ca3c4023802a007c302883d01a607b403988630e82003c034802300de4fdc99b846d046d01ce06981ed0e8205e40498015082e021c98d89e9003e181441e806b00aa014c011805100da01bc97e83e100e64fdc419933708da1ed43de81af2e1a273454486ab0772346442341ed82f2024c00a8417010e4c6c4f480d307c6007c302883d001e01ac034805300a201b4037858735921d6439a83e1257a01cc41987b50f7a4f6c1dc890880e7005420b92bd004201b4124883d001e01cc3c58a2716122814944968f2db9024e00f8605001e024c0698143906e63b4aa987853591034e00a8179003e034c304814303d9085e0c68aec828700540bc814283db06345014143882e1cb44d0931b13b65c9c56340d3882e28344d08e1326362c444f492bd161615dc063cb1704ae2942049c01f0c0a55540c68dfe810f528c4d089f2803f003c04381f1031a005441e86390a7a007cd64861b01264c24007805500a6013c185878f345a2ae2049c015010e07c40c681d90c3605e441e800f00aa014c4f092ab0c7214f400f9ac901261bdc3a785e915da1aa4cc898452d562852049c18d02f2162400a401f801e15e400f4087810e081c0d081a70126075c02a804f00a2150480291a1206e463c7df808901b204140a785af0a4e53fc0634093802a06340c5841300aa014c20b8a5f12f6295cbcf8a5c810f6264209818d02f2005455493650b222a82039c05500a61e2cd16401595ae0054039800f00d201bc2c58bf30ec6213c00f4073801e1e44218804f01a5011602980512062010e878838b2279007e029804f00da0c2c18a82a73129005656b8069001e01bcd3e8587002a184c302855b15522a845449597158d007617381c72a8d0056d3e8015001e01a4037858b003a2a5cd7e8b0b00aa014c028998114a22ba423d90f9207e0e342189190803b003c034806f0b1610c4d0940159542207cb7380151bfe65ecc82401580aa0144839400f801e005400f8ac1003a010c54c856500aa46f4211806b00de2bac2d485d523a5010e00f800f002a2b0400e8143054e0ae4027809f00aa37e4bf88dfb0fa2186c58a8a8115e61c843038bf9245e1644575401d801e00545608055009e0b7c00e8dfb008601140398a8f13ee66e452b4073803a003c00a8ac105be010c02280bf009e13940f6809e808b1c7c034806d0662021c03d831d26c2280a021c04f00aa00746fd82df001e005400f8ac1008602fc04386391fb5010e0278055003a37ec272800f013e01bc1ef8342803b0b7c00780151582007403980930086085c02287b6808701540278df92fe25f6c021861b097e104cd5c89e513c225bc95587b70e420c5c3a5805500a61dc402086ad2fee0f74179993c8127007416f800f002a2b0440f871f1b82024c10b97f10ece010c30d841321ae11aa10bc21714d1024e16f881f1b82005456092af008a29ca039c01d05be003c00a8ac100a6013c92284c70e3e0d3402780530616104c02a92b9013e51ac87e91bd01261a0c3138072898f003c00e82a700a6013cd198703098e015495c8a7f008a2a5a263c02100da103c7a482e687bf185cb6f42df801e005402a804f15820b7c1ef8fdb00d2014c03684c70c2650dc198830b2dce153e0f2988e898f0b7c53843df80aa013c1ef8e0914d10f7ea1b808685bf003c00a8ac100aa013c272801d008a382410bc7210e9601ac034805500a601b4037856b21fa46f404983170ee2268c8fd986b1476153c87b93091521024e3a58053009e49141858a9108264af434995ae808b139400e82b9001e00545608721009e027c02a8fdb0ba613042b0861b1e7e024c02292e881271d2c40889a513460f6c8fd8093042e61acd5c930904c2105c4678882808b)))) (q (q (ReplayFast.packedGroup 6 0x8c5ae87e907965a3c3ec8e5b036228cc69d4023881e00761cb8c89003a008c6a196451a76014c5ae9aed2aaa1d0c3e98bcb1a820f2c2318d45082e1fa473081b11a7e089c19482ee88c700646a040538046350c00e80531a8a35042318d3f10b620e2231c0231a86118c3a08cc5063a0e5c644829f003a591469d98d50d7223847409867186a089c5e589c5001a0efcd2f880a88c700740118d432c8a34ec41d8d41068a3a045e540538046350c00e83971912105c2318d3f09ce014c6624463803a008c6a196451a760e5c64487351a8220ecb478345179500766a0801d00323512210c2a706150076302839719122a8c553841708c6278443894a71a86130cd2f982f1796185c00e8cc508422d72261c3970cde32ca231c39719661fa4337928c88431cbc2614397a606101c0c7cd430047350469680191a8a008c0c793031965063e6a2818f257632220c7c81f072d008e00c8d45103e008c0c78c89072f386c2318bca831f008c00c8d4508420ffc5e5867926522d72011c0191a8a1fb43ea8c3519661064a759aa5062e66e45ae836b2fbd0066d2f80230eba1ff400c83971a86063cc6792cd186a69e4644418f804600641cb8d430faa697c69687ed0c36063c69d840b1796652464485a3186a4e6c217879913aa163c4aa896d0b66202409d83bf23dd102ed249200831f008c00c861b34be0e5c6a187d50c6e33d49978cc50e6e34b4367820532aa501ca3486851796089cb17821b2402063c4df8c8911de57aa011da5f1a5a34f40118d430d061f5430d86370a0233d434c932f1a7633146a187d508163224ca48bcb240226fcc5e887128362d72205c47b0ea2350c3ea85a3186a10bc205894313aa529ca0d97270c0a2d7437782df017e14a45e5855b0d25102e3ff896d0b7248043cc8bca80470e5c205802319111a0ed2f8d2d1a861f542808757319e30d42d1946f191226fc438941b0d361a0c5ae45019a861f546968d3f18064fd467a40198ffa643c69f8d2d0c6e33d45258d3b00321ab4caa940727861a1c6a1401999ea34fcd2f8d2d0fda00646a199d12bde5dba00ccd3f1a5a33d45258d3b0aca697c2e687e10e7610c420586cd1912140461a8019196243dcc1484530f3114061c18415078a450c8ce91933176281a011cd411a7e173469684311a7a1acc28098d1186a105401145018e921acc30d86370a0233d2366cd2d08624eec992861b0c6e34f467a86b30ea2140623d944f27e9102e2189a02872f1d5c42d9983186a10c4d0989df1a821734d2f9443081a322493183d9330d098e1318c0283630cdc20b9ad927090076153883d068a1b342059aed2916508440b874310c633143e590e10652140400e80bb0362070c69d822704824f846598ec3314a01cc1df99d9072e34f2366cd430d9a1cb4395872516ba331416f8d3a8d9b631c6a187d50fd23224659866f10451ad6312927d29864c22200c40124b91aa63d2879f2bbd1a6e6628a75276d1a4eaca869327361cfc69d469393aa23c4af582270652679a343c81f1a8229d43b48c03086233d46969a5f27ea623469e4683b08e119233cd211139e48c4d7098731911118e6a1866f08c663f45ae4463b08e322420b84631a761c949cd8edb1e26275c4e78d3d186a25bc8fd880104de0d2c215866f054e2114ae59a3b33dd118e204945f28760b7cc6686ad08c633143959399340a34fc18b856125263b0c3fa8c348cdf1d3c3a98d3d069633d22f9c4a3094e46ea2f7c16908cd175e1138e7e8bab18243ea8db0868f216c4e0400f801e0d1a002c00f0009174e0078678831f003c0c74465801e11922e7c00f1b6500a600780288203003c08045c1801e550a2cfc00f217d162600786da89f3003c27c457b801e68522bbc00f31d50fc600783f0865b003c1964561801e46fa11ac00f0469156600798848a83003c8d8453d801e5c3a093c00f024d131e0078f1c88d7003c50e4467801e3cea213c00f0d0d108e0078ab087df003c6eb43df801e3cba1eec00f24850f5e0079240847f003c11f43b9801e48521ccc00f13390e360078e8c86e7003c8f9434d801e47c21a1c00f1d4d0c2e00791cc85e7003c8e142df801e451a12ac00f2229092600797a6846f003c8684217801e17ba0f6c00f215d067600792f882e7003c8524143801e40f2069c00f1eb9031e00789b0813f003c8094093801e403a042c00f24b500c6007803080e7003c042406f80de53c469b406fa422529ccdc95ac80db1cdc3e698930e3101ae2338e9522a901a6034919b0c9a465a034c64324350156b3c85e9098a330a028c7fb04a9013e2e0804584121942011c3c5233a199c8a140218e9656c200fc71d354d0056be0864e801f003c00a8a41003e095c563401f802a003c02280210c2a007c41e8a5b155218845638373073100860078a41002a011400f800f00a220f40118257009e0084505404f802a015402793833422034c98d87470ea60c5c4f4935326461c5c30d819d0eed008e011842514b5008e00f80452446296c0348015008a007c007806d00d6008c1eb825700de103cc1a8bd280df005412b8a0b002a4e0c98d89e92646186cb114069801e2902029c7410701014600a84130832105c9118a36801f003c0298ab9008a0054007855b0e9e1fc402880230c0a18543cb8069245a20fa034c6250c42) (q (ReplayFast.packedGroup 6 0x34d409387108b8b1134cdc80230c0e22fc2e18ab518ed14060cc856d089a103c3a186390a02179c09385c38046181c26285c3190e4efc9fd89690e9e4d54646834b30bd049e0c582ab024d170e011841726aa25a429785b980464efcc9f456d8332113420793870c2a06343dd9a830bfa078c0f293348abb1854d06452f854e0ca421580d52665142e23996090a5202042ad8617017e6034c8345018c2e65c2226c40f0862277a220d3870c2a063431a87bb0bf9066622098bd191e103c3a1850117a263b4aa999d70c0a008c6ac80810a1634cc2e69499089a512c30e8f471e52352467d87d732b20662285c6371a6633ec2af95968a0320546ac87d9066e140431a8d330b9a526401187ed24023bd4a2594e88a0335641e5835531a21734a4c9a4c889b02046ac8d33293218749df896525b225544b6897129de4804327847317a2156c2af943b319a33ec226863735411106d728617080202046ae844126aa25a4a2599d48883104c20b9329191d0c1e3a9855d060d10062008022883f53446c9861d1af9100630a9ae48273046409c43c399220f2c5d043818f526a6a102c6b912fd049604082050ed220f4431874131da185ccc293f7024a0e045d08e81191504963b4883d10c6020430b9807330a63b41028b3f164a105c09242058ed220f443182050a162d92102c741330a324430b8380824b59044f4887513c2240c4f2896f11be0f2c3ec8e6b0d661ab47308081024a55641028c09191660dcc068b3e840b1d041c0825708c6603461b412581022adc6468d470b8a60345b04081840a333c037808119a2049460c83c333722d2cc1b840117590f0e0408ca9024b0494c398c6c824b02040928cd0840b01bc0408cd10e9604946368205175a55744e791fb2bfe61cc60c4205810215b46684081878601bc6668cc30b9a1da4432995d0102081460c83c5083e5a048ae861d0c46008c3f18cba883f33341028c19078a0204cae83c300de1da443285cd22861054d018c6c840b0204cae83c300de1da44328ccd0b9a590c65d85850aca454c1e5820522e5020622098bb00de1da4ac1858d07b20f0c432841f32ba01bc2e687691c6e0204c6f8cbb0aca447a220d95d078601bc3b48865199a330c2e69643197616142b28a4b0c46473c66386350e76008cd1e86052c8e554c71b9301223d107e7199554878701bc2e6876932ba4eec31b8cbb0b0a2292102c40d175901be0378ccf07862eb4665820519a2216c1a38c1907821a0a102c44100df0f0c5d68cc300de33243ee841f183208142808b4b0e5a14bc668874f08323a0a297c6791da231b2280cccb1986107c60c82050cf231b439c99f4840b0f0c5d6841f18320cd43ee880f198601bc66480230b221fe44ea9211169666e46368e1b040a334220fc3c3175a1f740378cc919861fdc2808cd10e9e04946368349083e667c011862b2c32523c9e7450187862eb43ee881f1986332c3ad806f19926344216861b199a170c4e289bf10e2529cd8688250c0a4d5c5a586e90dde4cac153852f19750f0e0378cc919861fdc66583c31036140463685b9199e0494668868106821ffc3cc98d1085a66fc2c785f50c3632ec3e58ccd2bce68aa340c50118da16e46678cc3183219e62d18ccc8b73387c1e14501b0de0f0ec638c6d078616e466844418b2a333a1e1c345199608147238cce840b01bc6648cc30fee207c66180230b224d5c30c861d199a1c142e6995d0faa1bec8ef84411c5101be6658501175a3334661867919a21ff40378739040a331c7449a0f0d9e1ef466799552ebe1a1411383cb240226fc43888ef294e3c3c9ab99dd18d9081633c8cd1040a2eb46668c190786330c340868387b21734cae915e840b01bc33c8a3919a101be33c8cd119862eb4666875500de081466399830d03216c2058cce840b1b3c399820532aa58bcc62406f8cf233445d68ccd18320f0c661807f0b9a32ec1ec995d2402188c76c915d22be3b5489b89bf0c6a216cab8841110e201ba33ccccd19861654667867916966c346cd89d48cf32eb42ca8ccf1986386ccdc8c6c8a03332c2808ccf0cf2179c66846798a023a4c66745018a0219e4668812530de31b233cc7fd358a14066618ccd0faa0d14011856d19a21ff47448cc70c3a1c942808f25197515b609298c718d9140640f85cd26ae1864cae863723bd0e263a58388824b0f8c41e8ca90cf2049435685012ab23322280c679024a333435886b3198e14046654125999a1fa420b896d35362eb40928ccd0fd220f4665928f0ada2794667896f007a2d2c43194448cf333343f4883d07c632a420b89e3257a4a346648753069632ea092c83d07c632a45378a6b0ed214046638ccd0cde2eb41a087d70fd2105c4b68679199e669409246798ed2179a337c7d70fd2105c19b83cb268660bcb4795f30362057c48889bd046210ecd4d80e70d7e235a280c5010b73008c2ca89f7199d140620b83e3107a19bc4f085010b72333a280c41707c620f4c0192bd1992140474487d3068a2eb466683370fd21eca337c417120621c42ca8ccf23ea3894abd8179175a2d2c34098cd09be67fc38245b98b724af466445b9b41e14064008ca88987181c262856b2a9d118e597825716c9063e2048b6280a733ec1a58d508047063c00ecd41003300646a2801d081a2f2c1cb8c89082e) (ReplayFast.packedGroup 6 0x2dcc49802b1d7a1ee4068839f2fe6691c2a698d0817748f415382e7213e5ae46da40ab968e0a9c62c40418e86103c09387690022028c055812331da046405d99d7102e3ff421898d9048262cc3b486dd0b0a17348f693a9097a0d7c0204123868a517c123920905320b9208cc011047602acceb840f0e8663b440b8763016e689c068c763068a636467084d90126049475e812310b210bc0a140b7855a02da05dc7430022554cc7681270ad638ca05bc4dd0e3102ae093876901560b44bf9876528ad02ae3a180112aa6070c05480a3081e1814c7681270ed20dfc0c283410cce517c05583170eca51e425f8e330e4215ac27a893d135a5a6c3b940ab8e86103c17740a3881e1d0c008955331da049c3b487fd0eba028cc6d86ab2ebe12bca1d98332fde6ac4ca240a3815656243ae87430022554c20799d731da049c3b482b9102e0a9c210952304ce09bc05d82f9016e0bb408c8125004a028c068819907ae081c3b48e63062e186c30294031c661c842b591410e9a65dc18341998ffa0724c49836482870db4ac180c70391049631b84e282331da4c768e63062e099cac4861b0ffa205c22a845106ca0d7c0f386ad0c0a38cc2b59427135a21cc89a8652816f02dc0e197f30a7a06142289583280102eea9182a7015656243fe87430022554c20799d731da049c3b4881728fe0b9c7f380b7037a6a042a384e308aa17341af819881571ff43a1801133d6049c3b49681321d0046cdc80ab0022110401140ab8022049c3b4840080830f5cb5d4011824e1da4207874304da0044020980d07ee0204262856b145602ac2c28cf30e9a187c09288f312ce25dc1c885e90ca6193c3d187a90f62082c2e38431153e321c5e490c52bd60aa41ad82811dd502ae02080bb07ed01060208011054e049c3b4840f102e020430b80bf2842638ccad88552a0e6b943da87d3062e089c3b29479097e0812052c74d0aca25fa020c0110082049c3b4840f014a218c5eb8d4f07961ae405540a5802209b40938a2b081e1d0c05d8cf3014a2f2205dc4310eca6594b21994d0c6e1ed413840a5945615ac262874d024a34bc4b389c50d720e041c8401185d6352c00886ad04da0a9c2ec81270ed2103c40b87e1301a591c91d83f727861d9422b975f28f24414caa84bf31560fccb4f8e330e4215ac278893712764b644bb93bf09860ddc372401185d609b40938011014a60347199646814b049c207881719ca185cc718855230a346cb24856522e90046175826d024e139426287210ad6113405d89a5135a4aac49c8873277e13d427880a908ae35bc136840f0e8651fc19383250bb2205c3f083f7047a4f0c3b2984528f200443fe86d10ac2083408c809309a6050c05298f721ee0d4a269c1c9010a10c4b5d41198232048c0e44011a78661141fb8765081e48ec3f085d9024e1da43a198970d120044b4f83770987081c32984310c36187c68598d104e10ddeb5d9681085a0bf48bb806b0aa2626a05dc26d024e1c842b584c509ca0bac1538769081e1d0ca1393f1062e51fc05480bb09ea24dc96c93bf1ade591c1fb81bd1aea39144c483d90dc90bae1368041024e103c3a1871d29e60bac22682270cea25f496c84c3024e1c743a1840f008209b417594f3089a089c33a895f134e63bc4be92d90cd20ddcc718cef175232fa1bbc12731de0ddc3b4840f0e86205c18b97f30ede1dcc37b87470e92156c4cf8cc30c2e508442a84d30a261ed468f84b50d4d11361538127081e1d0c4ca82ed05ce02a418b844d0b9a6574719917c889b13142b58c01284d0bae38e82a70d5a1abc175822705da113405484c50ad613d449b92d909874efc69a42eb8cd20baa226cbd3054e26541738c7319de33a43b287fd2ab21a9c1ec8c1f05ee60d2175c6ad1ac25a6c3b287fd2ab21a9c1ec926306ee4322136c1270ed2103c40b86050c0e6bb4b239ae501021f4ccad8855044e0ddc1368d4b19fa1d342b2897f0d5a636cb4d426d881e181c040995b044e638c18b8817024e1da43029ae50eca1e7425f80bf2c8e0a9ca83885535da1f4c3da820584da2ee45e6874d0aca0812136c12707960bac0938c8b19ee57ac3a685650c3e23cc4a2896f0a161dcc136969a85d71c74c74412592de24ec39084f50ee202a418b947e80830104648804117a60494093874b081e1d0c19b80230c42113426287210c0e15ac1d1893b12de130c27a9925278a02a418b82eb053a4c9c3d687a702111136093883d0ed26b9430b8ccc80830104092c615024e20f43b49ae48083049c3a5840f0e86008c22686590e3a1ae43eb8125270214044f2936d12de4c9c33a991f00811406d6d9640889b20f409383f719162f3412b84170fb20f2c61b8e6b0d5a5564b4d43f7824e1da42078e18875f2aec55f8bd11a9219bc64743079f920fdc7c64201853623e2035c06b20fa41ec320908083331b94889864d20d9049e0cc856d024e080422699b9367d0806297844d081e1734c868d190c7245fa093c1990ada103c2808127040265cc040420180461884c36841710862784481935512d20f8c22688170b724efc69a82010b8633ca100c62109ca105c9aa89690c0e01540bc93bf263e0ae43a98ab5244e0c1c9d082070de21c9c06194411a5e07f41009947075e51ea093c56d0046066420787433336179c30385c51922))) (q (ReplayFast.packedGroup 6 0xf2c6b04205862e3574221820710c208120c3c179030e06cc1f685590df2156cb994205862e10ac153848d1a022154c0b94b7074a3b8a0f3c415078264c20c2cbd70fbe4c146b1818516d208ccc3982e1188106660c59238830b1194092c18503323254c948081033232540c2812517ae310419a93051ac6182c39384c515aa1f7c1e09761332a275c4ea89cf13b624ec47892d910ea0d64b29823d044e08c427b84f1094a03940f38d5d0ed669ac22141e781520aac39c936e833333440cc89cf0cd208120ccc125033219c45eb822d0cd600e40c282b90cd24b6466884c515aa08640e4860b03ce1b0497789d702f605f42cb824684332b545eb8125030a066466892310ce208b43358039066e0ae43ef86690cb2204c1208219117a165c2cc85e30bb60724262833703ce0fb44eb82a3048f24ec43584f109ee222407280ac84332b5426292d90f52072430581e70bd6275c0bd817d127613c427b84a501ca0864b64424195aa2f5c09281850332334426292d90ce208b43358039066e0ae43ef86690cb2204c2c881c9117a182c0f385ad0bd6275c224817b02fa24ec43584f109ee222407296c88433222448d886b0892147c34884828333334410c92d903320a8415186ff0de22f5c19b87df0cd22b5456881c90c16079c4eb89d526da23c433b835d06b211640ac823b047b042c08385ea847721b4b6741998cd202040cc89cf040906660cc80810e4e13145688ad50b32165c5eb8337024a1f7c3348659102648c44cc81c90c16688c41583ed13aa05f44788f0f06ba0a1c0ac812d113a232c43388810d1e0e1c12f419997ae0cdc3ef8659102608640cc88bc843319a44e78cd1040b07240f3c60b1d15066666887e7024a19a432c8813098a1c9c4cc868d0332072608c8d6283331c9c4098659098a26643a38bd725b20cdc09286ad0fbe19a43058e8b0bd64aa44eb89d502f605f49b688f10cee0d741ac8ad51aae11640ac812d0d4e2274129821910cd0616334898319a22f5c3ef8b69260a358c119860b28ca2754478950330e63102092ccd1024a2f5c3348119030a355c6b197b91ac1061633481191ac6204c69c8591030a3404aae89d500ee0d2c6204185b516358a092cbd70fbe19a404087270246358c3058ad31056275c9b698550ce6089c116823108b20204305882b139e48c496c89d511e2275c49d8d5d16d21ce45688ad50652049464a82a70eb6679c17380a90376071cc00855b2fa20614209985f2b4e5a4c7364185866e51041f482a302f621b443488a311c6061483a80eb06450616c0f8af506b504962019842824719a408cd3050022260a068c40708d6652a00ec01d024a324a00ec01d01a2216c08c81230ad6061464e861d0c4632943f18c80830b034442d811902461c8400e98d109ca10c4c8795890fce32343a486b30eda269c940896d0d2a51b41e28143917e202a091caa519350466068885b003a634409284e5008231ac2c298dd10b632340918119193a32046f6898b23721ab473294072785048e64681231936302c1e286b322aa199c8ec41238b7e17348e74041808201fa00ec63701a2049400e81191096050c64f9ac50245050e068885b003a323a08ccd5910b632d200ec01d01a2212cd62401d803a04640088ca5168a32749df896712de18dcd498c80823304946538c9f024a181c39080d1109e212c30d8765277e259c1318c83147e3c8c646401d8ed203444328119003a18c430a8ba1190e31dc6f98a4b191500763b480d110ca00745158c8682331da4068886500820464068884b168228acd628b4282330d541e587d9107a0ae418e8e810232050ca1389a7134a26bc478896d11b621d4c07880710164b94221843b0f56171c2e4820b065e0d6420e822f17ee24320a1c76901a2219442587650d5a1acc64697ed19310466740831d05720f2c3ec83550ed20344432856b0e42212c30d87650b7e4804c4089c5138e323446f896f023221ccc9287730caa1be435686c30d8a082416397ed2ab26554c538c7d07b214dc2a58fb2824b321c3b2881f04c60494640862324f622fc99741258faa16fc90180bb13aa273c4b692d928de4efc603998b18f503464e084e5190e04949dd84312f7669f431a87b501a2050c2df8185339e06fcb00418598d61614d1f41438c6a16fc9928c8d0cb6186c2728143030a673c302819918f6301c409859132d655c45cf41998abe272c915864e830b31ac63f94491945050e64684e50ed215ac359858523ba42c4333906a824f323435886b3195504960929a7d1901049628e99d3024d0346068802281771f542df80ba81a304941318c8710ba034209ad325191904966438263194a32d464086290249049e6408ca5190e377c4c28c8c824b13946ec412381a2329a08cc72112de28fcae998e481a31394c208c830c0e565a05dc623265d02de30488208147008c9df8d38802301043a1801133d661fc09340418e860044aa9840f00821f0c05182412b8e0dfc0e193b0814700443a1840f014601043ff80bb0476554c09398ed1c6615ac2e699eb109221343e187691b6a091c36e82a728f20c3418a98b3064e151405b837b2b061634b4d9178816f04dc09a85610126161425e40418eca0102055c1c306fd010620780a3024e1da440b801131da1d0c02080bb054e2d1cceb87190156) (q (ReplayFast.packedGroup 6 0x173477a8ecb0706197c32d80571d3a09e412e88d3126a04847808dab04e23ba493284b5001a09ac14a867f2ed909c61c1865f0cb6015c74e825d119a23542e68ef50497197432c814d893e117a090c65b0cb2200c14384a70d91015e1d68ee5074a3b2c1d585cd1dea0e0c02c865b0cb2015c7808803050e129c3648991126a23a446a88ff07a210d421983551cce3acc932816501f60a2c706807306ae3a148fb82d71b7e018c77484a909623bb4778804d1609018e32e865908bd015e1d68ee5074a3b2c0a68057075a3b941d28ecb07620eac2e68ef51b56197c32c80630ec22d1c33e92651d0a38341ab8239118e228c21a8e6703a65f5c726406387620eac6d587bb0242092c0318eed095e38c2125c24b1de2093e07480df1cce076c6f3424b851e12e48d58e6701b60be46f340638b9a3bd424c804d00ae0e9476580591b56197c32c80631dd228bc0068e8524ca00e4706887906ae5ada031c5cd1dea126402680590cba196401d80671252117a02bc28f074a3b2c1d883ad075636ac031827f05061eec0908e851d66086c17d8057049e47dca04824b02c619ec11b82f9274e167c50b8719047e4ea2127c9bb071a624a0a9d75b1dd105362198eb282630a2c06940ad81d2039c7788eb30516119a031cdab04f20a1c13f8e9d1e023a141d583b10a1d016e32e865908be124cab440598cbe196c03180591cce055c0ae81511c1a3b2c717805b07060e949328e9d2a520a9202dc0591cce054471781571c1a0534127405980b2074c717814f0342383202cc27100b23b2c0ac81531c1a451471740599c9a02b4706814f1c5e041c02d80590cbe197416a835503b6379c0488867113a04c216ac27107b102b6138805d00b601640a6865f0cba06e40da8ef91b7e022c05682e11c5e055408682d51de90b860da8dbf03b6379c9ef92191d66536c74240ad836a36fc045827100ba018c0a6836d054a3a144628889015a0afcc588eb2854b197c32c82a484e30174031865f0cb60e0c1388ef502b605540b08e0d1c5e3b2c0d08115074a0ea47268e9d04ba233444382e0854b0d541b682a485c336ac0dc81b51df236fc04580af2e8e13942768ee91de2507c1b8427184e238bc0a78e0d00ba016c02c865f0cba06e40d081b51df239346df810d01160b5643388852e8e2b0c77442bb81160ab60da8dbe85570244154c1a11c990a9611c8e8484e30e0c02e80630cbe196c0e981db1c9a379c04882711d3a097444c80c484e3076c6f381df1dfa0e9476581591c1a06e40da8ef91b7e55a4d7a84b71de108566e78330811b188c26585911c0101561948585002266e402a8861011a01bc647801106520ae410a8da91a461d4c313855f082e476c8cc884505ee0bf40f281f113c243f47e782712162417448182d7250e0aa486f889528822314a60421586520c5c10a89cf13b648c443a82a523f63494a1e84171856539c21d843f08560efc322906a854b08544eb893b0e56183415c855f35ce48a4054827105fa0be48cc90fd082a45ec16a81bf0366437c858905d1dae54d4b6542158e560b82046c0813372004415d89a5134621c449f82ab055a31dc438856b1e7e3d0c39099b9002213041ed856b057245ec16a82db21be09c47c7821501860be4046856921fa0a9431388c119722d44bb242ad80220aec4d28871055615ac79f8f430e420ae4156919905ce13041ed83e522f6417416d81b3034a09c40f797a085cf1c8420b82e11a550aae39082ab05c3183441442bb8ad666e418b92e9324a509c3a58d210d5a3214aac82ad186210548cc42ad8ad60ae417e827105b645ea155c74b0e9a34aa154c2b907ca45ec8cc82db05fa09c202ac01106520ae418b9a5700aa0aa466e8ceb19aa33041559a3d19d90aae008935685530aa46868d231a2e28ac69342a9862e157c1548d7b1b22181cacb8d588553157c390874d091a26944d18939127e350c30f854934dd01560089a5733720154040860d0ad60074154874d2f390aa62b5860d05524fa4373979d13ae273c37c874912de48c49898d13284e647461442a98ad61834373979d13ae273c37c874912de48c49898d07284e647461340558eca2064153805519a632f466c85910c3a132c70095dd0fba338c1858bb280ab1d9440c801d00aa34549f48d0880ab1cac15382b900aa4edcaad82a880ab13042af872b0c1a275c4e789d91276251496c923110e648a45fc80551aca188c4e5852d0a56362c37c8473262643dc62940558c1a1cacbd892290982157c9bd899f0c3e015476f852d0ca614acb658751111e1c4a154c7a305520c2caee8be285531f6c3d195dd1b0d09c6b798f8e84db04946a7426789821d34390893b128a25bc38084f527420aec246425f8792082421e41ed833e07b2123d5452ab243dc1a584532c5109063a495f0847b022c0728ec4845b0f2c70342198b3a00c20e4c417053e67120c3c48d1346204c2658dee830b0f8c59c41258cd207240c28c950cd2260c0928187017e0a9c194997333ce5e3c9768205885667b20c3c1250cd206144c180bf1aba32545eb87250e8a1f7caae89d713aa276c9b688f110ea0a9c0f38c41030e19d435686af2ab2355a0c3cbd70e8a02fc40f8d5d2aba275447889db10ea0a9c0f38c41139e48c44eb896f066e17641138225132a0ba418b8187040a) (ReplayFast.packedGroup 6 0x12432f865d13fe22ac056886880cf3bc402d8e6700ca38340448067015b00d4156406781be003477480011c5e0124033851d0a46501c776408980ca0aac7064065801a3ba40008e2f009200dc08286411dfa01942d480631dda379ca0380df0a3a019c04480911b7e068c72640678cbe1974d7c40658c823bf40008e2f020a00dc024865f0cba26e445588690c8e3be40de8dbf0112022c6f381ef1c99018e0068ee9000238bc2d4970b1dd9016e3268ef0808f197432d85a9090100360238ef50cb21974006814c80b35c74ac58062808f016477884b7008e4fac7654047808e383400680011c5e197432c845f1b7654c42508eed07060e2c78092491d390166006865d0cb24092023c00d0cba19640b7974f1e02128422e96bf008d015e0d68e4c808f3bc427584e91b7e070c77c400d924e247c49488d11122229c006849300ca127c24e84a11dea3bc478080471c1a015c07980f91bce5af46df40479152011a02bc0011c5e197c32d816f07be52147659aef1d39011e0008e2f2dc2146c1c1835507824e74765400d801a399c48f88a9000238bc02b8ef5019238340b7804701ce03a4056805b1d663bc474e8e4d0202096476540478192383401d892900ae3bd40008e2f009201640338273008e3acc141827d1d963a141b69270808f0004717804900b224a401d806704e6015c77a80c91c1a05bc46a84671de2011c6f380f109763c0458080c4808f015c77a80c91c1a05bc4918889123e24ac01d80cf1dda011c07b85f91b7d033e32e865b0a4611fa064c929114e000471780592a91031617c8e9c80af00347338929114e00047178057070a3832031c5a92f25016e07081a91b7d015e01d891f1252003473380571c9a003473381ad0c923be202bc8a9000238bc02480590cbe1974b45810d0aae16a409f88671dfa3bb41c180911bce07e47728e751d3a0be49248eb31e02039c1428066808f24a449380011c5e012402c865b0cb212b491f827300ce037c0758de71d665b04b5a825505223c0474e8ecb1bea3a12006c929114e0004717800d2f323832006c91f0076000471780490cbe19740da81a11b7e3934045810d10cd0006006806300ae074c72680011dd200ec32f865d020e076c6f380470122219c48f824b00b63bd202bc0011dd200ec32f865d1cce015c70680c51dfa07d40f58de71c9a011c06d8091020e21a44499706818b399c32286431de25cdc77a4057801a4512000c0571d66000477e81df03ee0314733400180023bc406486411de903260648e670002033a064c0011de2003432f865d03a6077c0ed8e4d1dfa379c023809101922abc4498103022a21a401b8e0c8003000477a84b12e69018e8a28e0c800312c406b8001006e00d47068dbf02c603e4039400180023c0425380571d660a140318e67049e0672000c0631cce015c759800d1b5608840008e9d02423bb411c824f050609f47658e8504363ae499d821e847336ac32d803700722acc11c8e0d1d0a1a74017826b2fb1093e02680e700b2197432d886f125612042d28efd03ee031211cc039006a3a14b438dbe8243112c29c85050241000613b80008443018c7338499033b3bb422595330c863bf2090d7690d3e0884298871881af015c75980631cce0484780829b01ad048613984a700023a7414680d788723b2a000c0e700b200046f381f3018b10dc77240018096197c32d825b1196233c437889500020312031c4b1235603f40e98e4d04e6059402b8eb30cbe196c0ed8de701ba5c1c44a88cf125e096c74e828d317e3b2c0908f0080af197c32d8057096203fc0698ecb00c6399c0b291ab046e5ad41398f011d3a606c77a8121131e232c12e838703ba3b92031c05701a63b2c00691451c1a035c77a85ef21a609cc1488e4d00c63a1206bc0570c923be4782850307f1034e14b827480af015c73380cf9de2033c3268ef4819f05a4bad4063819e08e202bc0571d96003432d865900c63bd425980d302620a4474e8e85228a38341ab958680c703ec0b280571d963bc432f865b00c65ad40398e9d04e60a6478081212a96263a031c65d096a12a47808eed0242263c49597e303be3bf202bd6e3001b173477a80571d3a00340b380631dd2035c139827b04ee3c04759819d046e03ec778864d1ccd035e1308e0d006e018c774800d00ae3a7402585cd1dea0e0c02c865f0cb6097446880d7052609c475982751de2128c127887a84eb12c407f88f884e3003406b82930706197c32d80571d3a097446582611c1a00dc0318ee907423b9402585cd1dea0164bf48ef1096246ac21b8e6681af0e0c32f865b00ae3a7412e88cd1186018c774800d02ce173477a86591d0a5d9415c80d70946129c7788f01046e0a6c7598775057e36fa06bc3830cbe196c02b8e9d04ba233446186591d0a5d94006839d04c20dfc469893511a2383401b80631dd2059c025805910f6035c2638f010d8e0c7cca08eb284c3003402b8e9d0706197c32d8659022a4994ac783551d0a09d4a9540638b9a3bd424f80571d3a0e0c32f865b00c6249c4688260801b015c74e85cd1dea0e0c32f865b1d9609e412e88cd11aa00341258ee8801b3b2c02b8e9d04f20e0c32f865b04ba2334461800d1c1a08e474298a50b9a3bd4469893502423c0425a867f2fb200bc23642398cbe19641ab8238801b))))) (q (q (q (ReplayFast.packedGroup 6 0x18c8bd80fd02d6012403980cf04e64982067c8b7005a033c0129031021a022c05681810bba462204cc0252062043401681b51f02022c04c9187030217740f191888133018c8bd84b1005a03f401290310a0602642c340c5805a691406c80ce80c700b40dc80d71f7a037c0629059004a40c48c380632312177429290bc80c7461c06b8fbd01be031482c809101a600948188ac322de03c40318f812e8e545c9b340f1805a035c7de85d901e25dfc06740f1805a034c06b8fbd0a3a148c31c917103ca05d206bc02d0372078c8c380252062031482c810d005a46242ee81b5047a3e02069c02d0372156cd3240c5834200b2058c1a120b1018e0da802da1221734062905901a6461c01290312302054402481c31f0200d4070808b275e018c016968b2a3e22ac45785d9110e498452a96cb04e6139415c83190c32444491d9895308a65ac8c592c11b9100b684880b10b9a031482c80d3230e070c7c09181275e018c012903102a201242d491710a6e12ac244802d01ae03fc2bd96490b0e44f48c584e5050e372a06bc07b087244f4ac78f7705ca55ba069c649230103162e69181212206b43249186816342440699188811302c48484025804a424404491890c8a190c8bd9737230102c6074917b1e12039c07080db22223e047de80b10189034e322864322f61b848c040cf836a3e02012c1d320b20094044918903b63ef40699001020e46040ad8091025a227445a80cf1f02036480081072f1a4604800815b114204b2069c1dd03b63ef40b280892312451402581b5041e3e04d7a917b2a421394277916f096256340398587065a0994cdb402582ca02248c481d3004a052c0ed955f1f7a035c8008ac3037245bc8c380d31f025f2cbaa851d0a4e45eccd99171096e39ea06bcfbd20b2041c07880f501ae557c82c99b300525d348b880f501224624bff80cf34d222ec8bd88972f0103c682c81071f7a0244aaf91891f02083c06b8d6b33660604bff8029117669a4ba688971fb65d4a06bd453077100960e9905901a63e0408a900102ca076c0a486a11f7a036406b94e1112a0094dae913c81af02248c4851d0a4e5dcc8b840d3811246240de91870c7a606c8bd40cf830217740de9186804b00dc1df8159004a54fc43e408983be033a012d13d04f20a0c143827f011243c4888918b21b200948b740cfa122035c2e69181275e19248c38063019e07ac0fb905922d607d40b3815f1f7a10dc888829701a608dc8b7918b00765c1c44a81d52efa43c2044d13d04fe022486c40d781b607d47de40cf83ee389a031c49f094e1264031864322de462c8b891890a060b2429b8e69308a67a42c240c9821a012407495a4813303147c0853b22e214fc8c485af009204340a088af019244f428e853b22e214fc8c485af021a050445789311caa45bc0f0916b019e61148c5849b08fa111404c40cf886601ea064c5c1018e462c03d828525e5031606280d529f61ce42c240c5a9f60a9c7848535018a59342c240c581da682a058c4fd0a1a0c02044d13d1e1209e4141828721e24444044918a815b036404dc1e31f7902662588468801345ec7c0817101f62494004918b1d3e131c8b8916f09d65e12025c1b9230d0026492889722f63e0407280c70012436404c804b23024004b8b903103424164045809b22de12a48b8978103b63ef204dc88b2eb100267c0917b02e2031c14b809b326a002204dc925111645ec7c080e5018e45c404d84b322de13ac56e97570162461a04dd17101361bcc800409ba30245ec7c080e5006a056c24390f1013613b48c380ad0163069c82c40ad912e5e0417c8fbc8137222c8bd80e52eae41640d39a648013249444580e52002124c25684a9230245bc0ad84eb130e118450980b10cd2002415c970924ae09ec878404b924a03940638493050202648c0815b032228247de804b18e1026624984ad096645c48b7844709d664b2033c423308a2154b24406585b219ec1a740638932127c8b8844b22dd009633e82911e1203ec213918100c64004012913d02e23a7c8b88065023e40c42d4809907c101961d3933a80c7109c8c080fb02d6045408b9749046e40c482c917122f60be42d4889b1f790096213918102c20efc24f8103004a00b410d829120021504b17824d05ae19a4031917b00ca1394c224065aaee1182031cf8104360934334962f0572561202dc7692825011e32d86590936011c93786c6801b1c3c169809a80030004717800d1c1a04142e68ef500ce27fc45580011c5e0034a5d8e0c80af0bd43df40478cba196c24d847e801b00340b78062801b016c0068ee9000238bc77a8067015a36fc0328ef92f8a3bb424c80470372247473388b32d16015a056c06700b6003477480011c5e5f240da81a91dda399c72684990626011a044d53d005a28ba032c6491cce0684726806700ca000471780490cbe1974086808b0bf5019e02d800d1dd2000471785a70b523bf475f8eec80cb0034774805b006e383401c8e85006a36fc0328ef501f2141c25880011c5e5f2412194fd1dda021478085a91d96200c572406581f212c40b7824300e5016e02d85cd1de9018e006815280b7016c7338ef100ca38340008e2f00c6043415440639de2016c73380651c1a019c6f380630112068415d8e4c80c7000471785a700c63bf2044c0011c5e) (q (ReplayFast.packedGroup 6 0x195413e85670abe0c8c307890f11d505ee0268037128a24ec19b881502ae082cc0f887f113a228c45382310452219c4878213099a0a8c1f6803b2a3605ec2af85210e621c020bdc64f0a5a183c37484f282eb1f6419b83cb02de47fc4df88ef06b2089c1ad89c710e626f44a889c512de0114008807f06aa05d40a685cd02f62d7cca794070322042c2c9819d0b6e013404e81a30aca195421b8772834701fc5aa409d866e0f2c3ec91ff137e23bc1ad8037139221d4481942d288210f404e82a305425eca0ced5310b560e0c1ec914c8323485c2d984152a6105ee022801100fe16845aa41758d5a1ae49448b5e82df16fc0a6c01116b501163ec80450fd200441e5814d066e4d0cc178417036257cc3d9822711da24444de835b08766a6c08580e7050a1ab4c0f92891146190c473920f064639845af414d802205349828b3e829b4c14022816f2c7e05d402283cb0fd21f64604833508325164d5e814d13c60c6c18c88f126a225b41978f172cbe6a6a0bac0450fd265840ba81712b7d05d60b7804532c258fc1e587d902ea4234ae1874f0ea632341a5955918fa1b3c63f417582de0114cb0963f0d5a5564646930913c625b49008c8682e31ab43588656808b01149008d38808b4c140b7802302e226fc4778175192a57ac1139289102a240c4de80110fb2011430293f72f8e2da46ab829f0cb61fac1f685df1179011664a804500222da2022c171137e23bcaf583cb02ea1f641ad80391206239440a89c710e626f43f0873b00220d5414f822b07da05f40bd8c4115aa32c46ab865b0fd622f42cb85e3047617240224175866e4c1464a417182de0d54136802282df0654008855d02de3254008855d02de64340ba819102e22dca0c8c6231a0105d6008855d02de2da4008855d02de3404008855d02de64340b89201137e23bc1e583370fb20d6c4de89510fda239430a818d02ea6cfcc278d5682eb11eca9885b682e30a7c47288150c2a06342ae87d9189a343cc278d790cb61facc40875123fe35f44e2834d3182330a0b7c16f268660bc20b8643241e55ba0b7c7e9117e47fc4de91fb153a31da0b5c31d0885054e3f5815282c316445e4415f839233f20adc41709ce2d7cae48b6482b30ebc6ac41538d660902010c7f30c5e00820a7ccb1191905368fe8842828318d40c69ab682631f5440a86ed246e5c9a097c74d251504868369131086e43fa08fc09706120c1459040cf8356033a08bc48d268263ba07ec0fd17d6136cd0541158d5a399432b41058c0e3604c8693bf0c3a2582081c863001103ee1e598af240103d62ad80750c8a19047f540f396be1ac45b640f187a60f5403940df87c24bfcc7040dd8af237ea06bc3d922c1034e3b49956819f06b412840c999be3664678406980d242548499098818f2004a0885b0818b1fcc2c89415139e20a437486ef27f502c69b48d38815b1044004409b8fea0daa04cc7c907e10036384800c81131f646e140838fae4962032c4191c29018e24c85f280c31da4601405f902a4a7202cc81b0469012e40e8ac480874d2c6b1402d82a20322012c1cb06d2073a004c00901121734012804b33c6026c2e69181004a40c402585a922e2678c004806100be00b4800814f01be03748bd9111095614dcd3a97e7018e59243b4868b2a92462cced86ca80130094818802d200204140a7812d0b9a46040129031009616a48b8804322f619048c484a3005a40040a7803700923c244519261001244f41dd827905060a1c86c90f12222462c10d869f0106019492982f10e3100260129031009200b48008037029e17348c0804322f6128c4519261113a22a402585a922e269949d7800900f60a1413b918b21e2514492440438b9a0094818802d200202b40319171013201647de85cd23020094818802d2002041405890910c92607c8c3889d34da010a058c09900c645c425585cd23020094818802d200204140a780491e1203f4d3a85870e6e139402585bd280e1224bf3854322de11143aa8ee72c0e116c38c8073125205c4453913d025e0a0c1438355272644448c582cb0e79026602c8fbd0b9a46040129031005a400428e8099016245c42d48dc4816317340129031005a400429b80adb3c65c4204cc5cd230200b48008025013240c202cc5cd2302016401299e3206200b46f49000813316f4b88405980b245c4031c5cd2302009481885a9009501662a585cd23020094818802d200204140a7970b22de04b4451892500b2078c9d7405981e612aca9d82110b0d012e0129031005a5c448004043af223e0201dd3ed013900260de8008805b00b405880252062043401d804b008645ba025c06322f600948188ac3230227fcb8e99e31d7e45c2021c02d036a3e0404581b9230e00ec0129031021a018c8bd8043110a22d40c085dd2312012c031917b005a06d47c081b9230e13bc07e816b004a40c402481552e3a127c8b884ab0a6e01cc0568ee6808713bc016802520625d1cbc5805d01c63ef409f81412222010c0f199e28087018c8bd802d004a40c425b81010262010a01dc06322f600b401d804bb036460201dc02d009622ac45b8025206205540628fbd013245bc24f88b312422354086806322f600ec25c84ab231645c42d480591b761ac42e5403b915622dc012903102aa03147de809922de127c01d88af005a) (ReplayFast.packedGroup 6 0x3ac0014141882e011c5c486b53401043e48c8842808f105c0a04003893638e4001813f115e498450489f133322892001c003021a258ca2e4035879e0f3424d8811041610d421c884313c600d4457813f01de043cc508047269900d69308a09006a0b0c4f841178aca14b429481172f1905e63f986251022004409a8179066e105ca87884313c2240cd708b5f150a16440114179a60a005c648412d820e6abc096417592a6255495589e3133e1bdc19d4171826a008a0afc7fb0fbe585a0adc179296d056621b807a824341b409084350872442a0a6c05f16bd04d60af8135107a1574431815902e216140ca8615031a38740a693c1082e1734cbb854f233d0566008813502be20f443181750abe065430a8e1d27ee05640ad815c82eb05c42ca813482e3057c09a883d10c61d0430884d5031a23f20b5c7a5067e49f4404813f1df622ba0afc135107a38742ae815f19fa005c5dc415f82be04d420b862725aa2784481801102d6005c0b7dae116c905aec3684170c4e4b544f0890313c625b44aa8753328e2f4c5e48b25053e07241f386a901021ec493e9abf0b621ab43e0847308f644320afc195026a20f470e815d9922005c5d0414d973e005c64041439756005c65b4135831a04d41a6818d0c2a04d43a084d511fa0534431413582860654008814d0aba2f5c04080170269050e0a68e1c82832e240b88ba4826b35845b2815f1921049e00b8d4b16ca324472b829f0e52609a08ad1d5109e4652081c29f102a1d342b2831d25161c8c4d289af1206236c3d7887513420f9cc4384c10992133421f833f067a64cc52a40a5982632b46408b45022a1f7c11980a481f7467c8d28643213503a620b990c81bf07b4cd740af835e0dca04ec34517a5023e18e95b50e461d2c14f93490712139ca8a95e12c0a21dc04786bd0876223421f405f80be20f4038c7690205017e3a58071013a017c61b983734222fc42038ba480bf03ec02f831d0e461d2c06f93490712210427395152bc200d435689a3087610fc047955925160d84074815d015e129444495e306de075457b86453215037e06f82b9013a049a07dc09d0572106461b80fb024f61cc20840fb882e037e04e8407174a005c656409d881a037c038809d2c82368206fc071082e0ffc657409d93d221d44f0890313ca25bc46f8071081a0ffc57e8303195d01c640f82b900e210440c5809d294230da04ec74b30d610644f289e113d225bc438887531a64a2c32586e680e30ffcc5a8c8a80bf0a7c64583ff053a61ec61b8071091d01163a497a9116100de1e0821c8027004c3524017a60a017c01b8c8f002200dc59f8045002201fc01b831d0e463a0400b8c9918fa4804af7848c802f011401b83cb0fb20c743918153191a1ff43ae801106aa5fb400b86d10da60f5a00bc045006e1f6418e801707961c8c0a98c8d0eba0d543fe97ed0d5a01fc02f85cd013a31e42df80fb02dd027618e83cb0e4612344d3896d0285005e0228141008a00dc02f83cb1c9e00443ec80df002e027206fcb4119360c74391843102a604d204ec04506aa00dc02f83cb1c9e004403f92010b7e26f44e3895110e602749fb802329de11cccd8969f328660cca00812723c9027630286172fc9017e022885b1c9e0f2c1aa804510b666041ec803710b622fccd840498b221fb432d9405157900de0228049079600dc3fe83550572017cbdd807f0862643c2e6809d2932037c89b914302d620b44178415187609bcaac83b3196201f450381df22da454a06fc3d93432619204ec0450b9a01241e580370ffa0d5415c805f2f7601fc18e8e8131aa037c04e816f947a4c040b5d1371062456a06fc5bf1a5e6864619409d80920c7402285cd006e1ff4c87843106aa0ae41e5805f0eba01fc07d820d03c6027406f81bb226d03ee30280fb2d3e5a84980858b20e103ee881916d2066454a04ec31d0c360f2c1aa8207041a078c0b580fb01be3ed448b8cf31efa28fca90405f8ffa216cbdd403782de17341e58049008a0cdc3ec8355006e0c5c02f8359080a089c15f817b0fd60274a4c91ff137e240cc139383082605d439d87e124125c4c89b99893139027642d809d078e66042df86ad320630ca0bdcd51276a027202fc16f0092011447688f524622724c1392010826017c3f387eb132635ca02fc04535361ab41e38d32806f05bc1e5804500926704aec9395082605d43f08037044e017a0bacc370ffe264c6a4405f82de012402295eb31f223d439789c92402330c30b99cf2932604c6b94037808a4a24ca786ad096a00dc31a997b031a1854c5585fe806f0124aec816f0796011415c807f066e1f641aa81750cb61fac02f9a9b138a26fc4e4898d11de21d41ad8359088600dc117822b02ae082c0bd9977013a512c68a417b8fd61d44afb8697009a11dc9ee417598720d1c6a8416f8796012402282b900fe0a7c19b87d9063a1c8c740939702a6089c6a387e10ed2173439d928924120a6c14c956122062e14880414d8c6a063430a810b88624c5204ec85b0eae660c1ec99b0809301243f6814c809300440228049029a188c0d1404980220f2c19b80450fb2207c0b791ff138a26fc4de89c71392240c477895110e621d41ad835902ea05340c887ad021616442c981a3033a05ec2db80492a62105404e417b88ea05ea0ced4170886))) (q (ReplayFast.packedGroup 6 0xc30c410980063302082c00316ed03ae0018b7081a3000c5be40c7800632ba056c0031abd02960018c3e813f000c6a6409d8006356a047c0031aa9020e0018bd480fb000c5b34077800633fa027c003159100c604f82b509f20fec26f84e106a200c2023c5092de101160019a568087129425391b4807f15f42aa40378006010a01ac003015900660018c92802f000c69b4011a28a07ea001c00300222d6c00180191a72000c09a9305190e0a7c0118813102e34d400b8bc931da020474984c50e5e34cc18e98d5008a30cc1238d308033000c00c8bc9002e34d200cc13500464c1400c800331da01bc3038c87053e105c01f8e490f62542a00cc74b026a00d4c76802301021314303856b00320e8a01ac037006a4c145d04035806a105c047805e806b0a7c3a58841071223643568034806f1d2c01b829f1082105c1c4887711b21ab401a805e806f4c140ae40358bae4a2200fc2471919000e00f801700222d94982800302e2204c2c8801f006a00dc02080470cd21d5c42d80170022013c0934047806e0d54091403782e200dc02380171ac1011e00b83550022011c3fe8e031a95011e42d8017008e185c9fb8d4a808f005c008813520f233a4c1f87f71b6e01fc65f4037802e00445b28171277e25ac98d8017006e216c3ab80473016101c00e98272706013e20988531879011e00b8d4a806f05c49df801706aa004401b80471002380c6d1404782e2204c9df803712ca005c1aa85911b4e658465b833729964c5a01bc96b2636005c1aa8c6727064c140a14035803e0d540018035006e0462020c65902bd00de00b87e1006e0bfc6774037802e05c46ac856b020900d60b8801f002201fc00b8d59006a4c1401b856519f900de008801716ca005c6a580171ab20c7400895bd0cb200dc14f88dd030e6a8a01bc5911026320409789a700ee029201ac0171ab200443f09305006a4efc26286070e4215ac4b3954f1276237c4b7874d09e2007403f8457058a2d5a01ad305002e35640208cfd0fc2005c1aa801101022d9464898fb063a1c8c01b829f187a122cc148d52803f000c0b88035003e02045e9840d277e259c303809d0c3a204c00880011ac2580403f8d5919fa576c1334035803e000c0b885910c3a00443f685bf006a011c1a2840d01024efc303896512d64b644aa896d263625c4a7785b3282e193c02782070416157c03e960100fe33ea03ec135260a04ec2df87ed002232545688b69053e23940b583e707da104c0ad4047803e020400185bf02e2187400893bf0c0e4b644b8864f0abe2f5c03f8bb8806b05c45158080803f05c430b98ed003e381401a866100fa1da49fb88632c8a004403f876910c61ff4008875d2fda1ab42c8861d10262ee45d08b2509961d3414f8a8b30d21e84023407db1da2f3c2df861731da164430e87490d6647e423d8bb90ed24fdc0208862806b007cc76800317ae185c3f098ed339e2f4200fd8ed179a63b430b874109ca05c400880350cc21fb42df8a4714963a3c4e289bd08ae25bc4a894ef092a111c00f847f125a2354bc2401f8fae007cc40855b25f62c8a01ad8ed17a663b40018171024a004403f85910cb216fc3eb803510b663b430b874117861a645fa875d00fa2e5ccac80d1174d01f63fe955931a243dc137807d280e491c7868510808f16fc3f68957138a57e42d84035b1da185ccc2815d17a26564d09842d171d00664b7928a802b022ca8940038006006400a8035008e185c702815c806b005400c80110fe6189420b884313c2240c0b78bd2802b04d401186250006006406385950c2e381404189e910ea278c4b6895513ca237c4f08903255620f43f0932110c61da400a815d0fe616fc2c89a5d0c4a4bd4a778769002e20f4008881711ca105c99880eb0bda05f4086813f115600d41f3829d053e0a843e289f1164611e44344035882e16442df87f30c4a1e944028809006a043c5928a1b063605aa075c6ff07d500562c885bf0fe61894bcf81751c160054a7792f50416125c2ba894d129222b445a85e52cf2133c08680ef04ae05fa041c0170fc21cec008949b357a4c2404140c7802e1f8439d862500224c140b88591277a1314303896927f6279c9aa874f357a020e20b814f1711006600198ed1be6165430280830c4a04d498280190b224ef4262817512d24feca7789e726aa1d3c2399abd082e61746464083b1da011e2ca81350105000e09a800331da16540238083a60a008c6488591007d011e1a2883d081a4bdc30298ed0b2a011c2df87f30c4a04d43eb80190b224ef4705941512d226f49039354808f0d1441e840d25ee181498298ed0b2a04d402387a3003200fc6454047826a008c31285bf28b21fcc2c88e0b282a05d42d885b30212322c5558209041626f40b5400382f218940088bd30b7e000cd69814c800705e45e986250b7e00443f9930501d651640418591008e000c2d893bd08e625a40a09354810718942df80110fe603aca2c813517462f8c5938bdf1726105c14f884313c627844aa896d120649f404183e70d5a2f843d880c681d71e943eb8b5f174a105c14f950b1085000e0bc930517a6000c023c95112b226f49aa804724f9000e2c885bf0fe6189400894ef0b666974239814110864d544f289e313d221cc9b688df12da21d493e88090d6e00d41e6810f0caa) (q (ReplayFast.packedGroup 6 0x18742c887ed077a0ed409d83bf0b6653d453640a1849606a4bdd409b88f61d4405a407580ea03d480686431fd1024e04981a92775024e0ff875723d621648a287c30f82024c0b38a6507b2560cb3a80728127173404940998b224f52049d2d302421e447f04011835a0042042c1f31fc501967b98f6f0c823dc2018d4d934a9004e00998c703da0f64018819903a6043c2e6823122b5004e981818b2596109415a87c30eb60ac40cb881d008220f40328399250a035455680930f121e0c3c3832b2fb65ae40098485273e0f5c0e381fb311d0196042804100624c0ccdc98c70332062c9658425056a026419982b1014202ec3ed8065177a2e4c04d8b2680cb1f6c032939b165e275411988f117ca0d6205dcc3702462f7a050c0a1186e02ec091dabd078209aa05dcbb125622efa050c0a135766af2050cb2f01422e349588b8a81434e6c4ea88f1080a0f2c5e292b1183d0216020883d00624c0ccdc98c70332062c9658425056a026419982b10c36021405080bb0c5a4d140328b2f182e182c6168f1480cb10641e0806527360c5c4ea92ed26a24d6205dc031072d02861588197103a02841cc40858c360104cdc9303318e06640c592cb084a0ad404c948100621f3c3e182b1032e20741f1808517262c9c5ef84190fb64afc04d86f5177a05cc050d28501261e2497040858c360104c63818b084a065c316862b26b603545dd4041b37202143ad818b25961f0c30d92cd0062008c21282b5318e066419993030132065c40780a10c3618a42c8935b01aa30c45ac8bc700823472042d9b92606631c0cc818b2596109415a8099290200c404289cf1052672c3ee8210810b00c498199b9318e06640c592cb084a0ad404c87c306664b6404299630046048c0504085a5b266e498198c70332062c9658425056a0264a408031066602140a68be504da09bc6c480bb1a2109be9cd89d512da1f6c3068a6d17a63c545ba426d975e335c2058cda829b4c44336882515961fb43fd8c1e8247203c011859126222d4c5db8ce70082308a042c031260666e4c63819903164b2c21282b50132021204ac08b012a0b1a050ccc317ba2dcc6268d710c16367a042c75b072e09b40428c3280634c0ccdc98c70332062c9658425056a02643e783331da267c4018950933ea186c302871b01423a1c4ea89cf024634e4a438b5b19e6026c6194123a3f6048c94d9abd1849048e4788c4116d22f5c6a783c108090286768812302be053405240998f861ef4212875b056261d45a78733312267d44ba809901420c520a6c41903164b2c1998425318e0ac4312897904d60f040414123829a06440c5819705624b2ca3984250666048c1e08191083209ac4bc95ff0c361d4c9ad80d5030d09ae20c89e313d24d4443a934f0876094c18b92ec821315ac2b28108816f02dc01140498fb20122133c7590afa374c35d419f833e00c2063c417018d09961499934834318b4d4440cf8342033a131c2af056600aa09ec29f02790986310824d13ee2784d7f425d849a5ef212dd5390a0600a408742598e561834a15420b841615cc32942118c1a084208ac11523ad095e304802284ab18249558871350a0e42127d0b323a6623c0d981c5038e52c480a8f9108de1394baf91ae83f76a5c0fd42438c5603120cdc7d70d621ad209ec41b356a49da044c3c50b460222098d319132d0476310862502dd04469088bd281e718c4b1a86ea81130444d3c4085802e092c966861b32922f6408e890b1da262f40428d0b1ace2dbc5e982430c121cb40cc833513ae5d84b0a8cc3127616649bd8edf12b502160c598bd17b204744858ed10486275c4ea819919862f243f7896d100e1ab49a888f104960cd412080892e220e4c1299373010a1ccc4da87bd293d0216395860d1276203c0798f151ada341432d875109820af4914403b815a08c42e683c5002e01dc311813100460724409803b003265241ec80831daa55c201dc76904621fbc1e2819b00de1cdc2658813002e188c0d185cd103210548cd91431e22212cac198bb07b23adccac83450fae2fa404f90352e2604f4042943f2006425410582df00fa57649c1829f0632241c91a90e7007625142b184750a5504c6768863535d20062088c7ef0faa105419c9a7729a604c447b89131e2e0e3c21e843b022227fc1058277324509369558871016d018e37f811680874074021806323a1092e3e1818b293d090e413941b0c122daa120c335324108f61a483f4843306c40044025831a0092015c81b0432003a013c02700561992053c2b3014d000e0018d968477000cc4642398006098a11bc003180501860018060846b000c1fe42318006657a117c0032eed08ae00199668453000cad9422180060e6a10fc003141d032600180c8843b000cb6b4213800630ba108c003176907b60018bfe83ab000cc1e41d380064d5a0e4c00329e106d600193a48363000c42f41a9800621920d3c0031635068e0018acc833b000c63141958006315a0c8c0031895061e0018d0c82fb000c5c1417b800632d20bcc003193d05d60018d9482e3000c653416f800635a20b5c0031b1d057e0018d6282bb000c634415b800631920a7c0031aed05360018d828287000c6954141800633c209fc003170d04d60018d16824f000c208412580062e6a091c00317b504660018be6821f) (ReplayFast.packedGroup 6 0x42403441158982131409a410baef2475a079d9b90031039e0f181e50621039669a8625278d00be40c87650f39009e0178026812706c40b34075b0da0b02035c2910a8e0a2a034c10f03a65de408a402d804600b4118806900ee159400b8189011d01a63fe81a92f7500b6011806500d265dc304927f13b221cc4e792d913aa25b44aa91cb0faa2a0c6798cf90baa1fb42c8861d2cee2b2c2d986c50d86193c3288223005901a603287d50e3e132c3a68df70c1201a430f85650546095454d927f024258542e48941134a273c07387b125b248c408b945a80cb019401140698e3e182412a861f0aca663a032c0ad00c233f438f8043946234d2019ca59104d00a613f827d00e5003e31a800e803765dc4e8995c801f003c0c685cd04ca4b3ccc5802908622164ac4931503fe1f042488603285e1c5c00d98bb2b06080447c858702e60b6200dc093038e562413288590f860a1c00d82eb024d006e0ff91450036071c30283790812089c91e8033222609e40fd804300d601a403a843520d242ac032904f20ce03941174033846255bc45f9a37053e1cb44eb88df243a0c32014c00500fd003e0c6810b037e003c3e081b901e61f3c014842f325d00a6132885101e606342e681bd0065003e079818d0052173413288190c0613840de81b9027e21440078033885e0f649319139226e3fdcc93825b043e09dc84481dd21fe0784814913b1ec200ca09fc84d001103ce0c685cd04ca2164ac491eb01e60adc98a87c3092206e40df992f07b2498c8989139226e44cc45f85a5082a30ca092c1cb2182630a088c7d517f502de4b289d5016d038e12b8230812b388c2188fca80bf19247e9404b81c6039c7ba4039857200d4c39814105720c7403d823327be00d405083e324c6062c82b8039083235840af87ef24c60c74391811114b2275c4ea89db11be23c44b688750886379404a812d04822f5a01cc2b9063a01ec11993df24c600d40a0818b25960d8c86a8333032e02841f18039083a2e740ae890d1be2052c45696e1205d00e6931803902b60494752813f00bd00e63a58039057200d40c592cb0f9e1f0c3de9263063a01ec11993df20ae044452c96112f5e276c252828110ea110c016804b205d050615c831d00f608cc9ef8035084a498c8a4413f85720024c1b831d00f600d4391874b03164b2c3de87c306c6498c0ad87d90fd257c40a986ad033a62a4a054007827e001c2188413084a10ac64a927b1c2e6044609413f800e109400c40078862104c003987f0856061403d823305fa1a840be855b042604fc0d3815d020600242b5937102860504103864d1bf658cc12742138ab61a8403e82132e7a0ab40e9810f1fae139ca90934884271d2cd088212855b1d2caa6861b108a27944f089e911be25bc4818875060505f60af817d0e961c8c3b8884113450816c659286830b10c4003842b063a05f659788e502f9001e2188413040a06143a580070856118a0c2c42b063a0612102c431040a1d2c2098007055a1d2c38f961d13ca27844f4896f10e221d43b886e70c9610fa156c42b165d0a8e38f848d134a095401140fd854e0bdc15180fd05590c165fc9a6e8603105c70b41398272072a05dc40900dd02863b480a080df1da403740538ed202ea018c03100a5099e1338052818b031402940418082014a009c01300a500ee01d8052808f1da4023405780ae014a07ec0fd00a5037606e805284771da411d42158ed2085217fc52f00a501b60368052800b0014029403f807e014a17dc5cf00a50be65f6805285ef618c02942f58a66014a022c76900890bc6854805285df64dc02942edaf46014a175d66900a50ba6cd1805285cf145c02942e58b12014a170c6a300a50b66c8c805285ab4ccc02942d38aee014a165da2500a50b261968052858b1da4abe42c38ed240ca15fc37500a509a61348052857b68c402942bb9472014a15adb0f00a50acebca805285631da4c5c42af8ed23ca2156d64d00a50aae978805285531da475442a5869a014a151c95d00a50a861a18052853760ec0294295b192014a149d97d00a505de0bb805285231f2c02942498492014a147c7bf00a50a364ee805285174cd40294287a5a6014a142c76913010a0e36c805283531da40d4427f8dae014a13ec6d500a509ee3c7805284f31e3402942778f16014a13ac78900a509c63c0805284df1dfc029426d8ef2014a135c75900a509963ab805284bb1ce4029424b8e6e014a11bc73300a508ce3b486de84230ca402941fb8f22014a0f9c58300a507b62bf8052833315f4029418f8af2014a0b9c32b00a505b62c0805282cf1e4c029414d8f36014a088db0d0221048e32491608243187c12a92d6807f3a6c01f40c5b0e6004a04ec16d04c9003638a800c80db1f1c036406f83520022029cd33018a08dc67d809d00a64fa40468a310e5a2d8c04e87dd17a2373416f806e818b014c2ec841f013a18240628d7d13ee097464d84190316686a062c0530bb2107c04e8609018a3572029c023013a35643ea8053293204841f18ed115c251646ae4121a9321734699802300a60e0c33182370c6a33ec794997b00dd014e0118c3b00a601146ae40539a6606a4004999f013a323c70d841717a2014c4f098f3031d014e94d92bd00a503de3a985d081eb03dc0e540bb8e8a2034af28518816b)))) (q (q (ReplayFast.packedGroup 6 0x3024026c7990b1e4ad40114045800e003c12b8045294e273c96c95c5004501160238045000e003c02684cb0faa095ca5380b7049a273c478896d12e64b6495a85e90f521ec40898161153e08b2026c007001e008a023c007001e187c3118d2c808b001c0078257294e02dc4e7896d25b201143d487ed256a325a022c8bf0faa0f0c404403d93a2020200ec513003900e600382e8805b0754088809e8057501c173816d0a25008693183d9210a048c8af401d9f12020200ac0c5000f0054003801d005601dc041804f002e0064010806902be65ec016402f88e611ec87b808e80430cdc31185650e9a1fcc94d9661082e27944f089e92a1a25144b7890310ea0084a20825f0642018a015c0a1337200aa00ec007002a0074041402bb0fe0054003803500fa00e4981401d802e01840af874b0676278c4b692010159005605d80070056006400a807700c2057c20b874b034601f418e8723053e2104273951511b2268c040843f0ee20c0c2f0931b0046192c7084015800e00ac00c81a3009e02ec03e80150046040c20b806932f6057a00ac02b00320a7c391851d0bb2132caf0802d02bd001e38f8015003a001c9b08022800f001c01e802f336a275c4b7801d0e3e01c42049b23091900f600e8007002a1c7c01e8023146234e201ec015003a00bc01e99b5139e47ecc358045008e36141808c54808f007401799b5139e47ecc358015007a66e49818b2f035200e2022d1fb30ae6a6201ed9b5139e47ecc39803d1c7a0684648403db0e666d44e791fb2536325ccda89d712de1d3438f84171046240414e983114f500be00e871f0f465774017401d803a00ba015d84701a1007638f86091052273c8fd800700e261fc00e818b33720ffca508039165e61ac594805116e5007638f86091052273c8fd89d712de0074003987f005600d4153803d0e96098498e986b3062302a01ec00730fe00ac01a807100721c7c3048829139e47ec96c801d002a321406a804d01020ac4650402b803a001c0388409192a1c7c3048829139e47ec4eb896f04c24c74c35802b0d5a00f459e834b165d00aeaac8c0a803b00ac00e800707c60114c3f803500e200e406a82a7008e0204026c0bf1bfa2152023c71f0c1220a44fb83e313b621d44ea88f113ae24ecc3f803500e200e42b593e930022f7462680a917f21f741e081e71fae3f3c0238fb8808b27dc003987f07c600d4038871f0c1220a44e792d901aa10ac1a59a47062e0b7416d80450dee1d244cf8d78808b1c7c41489d712de6494bce80810ab665d46fd402b800e01c420489f716d21c7c003987f003a182441489d711be27dc18e829f00f60b1c003987f00e2102406a80152f6a64348f08fd3021e1394c0e401d800e27dc6804007800e028400a871f003a02040378127017e00ac3a68565008a275c4a2896f091a0c5c017861f099614b40618094808b095c373402f802a008a015c01500461d94022861b003a001c050806f024e00ac2e68061103200ba022c1a9277500be38f86091052276443989cf25b202043a280bf0416011425f86f7252e5e742ad8571283a14540df802e808b18244cf8cf2805f071404080bf057213fca0382cf15b600bc3268fe520de3db48329454805f19447bc911b21860824026828124a100ae18b801d0102001c050806f024e02fc3b28431005e0a9caa3830d0512086c11d81a92e010076050801d00c200540164007802a028403080bb000e095c032823b005a22fc8e58c8c802b0114029818d30fe01c42048015339a00ac2ad805b00f60c74acf405b831a0154204805b036e02147299453311d0216919988e80b7085410780f480ab1f0c3e783dd0c0100ae00a818d339a61fc02980710812001c02a9abf2ffe1f3c01581e3041e06dc0dd82a9042a0162015dabf0b361f040c699cd0812001c02d802506ce02e4142802b00f6374416282252b05016e50a82c32f590156040860d01cd0056c3f805300e210240038355031a176430981bf038e071402a801530ee5de200ad05d21623e3c00a901080ab184c2b5808080a7034c02980810ad60114038987f01a6014c15c818d0bb2015419080df01ce06fc0e381c500b64174ab28f8e80b70c84c3f805305725de402d86332d7e041407d818d0bb2064c5fc81092a36558c08680851f310426831905e820b0634209987681cf0634ce6810a81bf1834040405580a6020403d82cd05ba0154306979c80ab014c40d87470e32136c02a40d381a606a401a40d3831a1764050987f00e200e406f84250c66085c0cf9abf0c0a06fc0e381c5010268dcbbc8b4913ae3e3c858901120ba24ec4b7856f2ac5034600394aa80a750dcc2684b1017e1354309881b031a6afc2f087bb0f82113c02980d305be04e2034c15f0102045c03081090242634431a81150c36007409a80810e4263bc356955925d20c5c3b286350c360184bbc8109025e034415380e703a6043c03484372159034608280eb1bbe034209ac721134a268c9558939127e28d42b4847321ee04d40a7816f31fe0c1209ad3bf139605aa090c06100ed045e08b85cd0102018431a801704620abc03b4117822e05bc09a80810ad606540908170826b018411a4117822e187430f8061030d045e08b8179032202042b58121882a018403441178102045c515815a822f020400e841500c2) (q (ReplayFast.packedGroup 6 0x400d8011009e014c09b81b1000e631c85b813b0c363dd4015801d0bb218240e980430032057c03b80ad311e42cc47284170fd2132c2e485c70ab60b4c0a2894704e636e200ec001000e06c400d80110276013c029802b1eea04dc31c801d031a009480d977b20a100ae85b801d21664fcc015822a80a700040d890b700a63dd402f81ab00ca4144842810d0116498c1c184711156221c45b817f03020f8c3038035057202ca02fc0010362001c0e798a303e207bc02dc28b0069014e00081c10431013e000804f0382006cd41404f800206c4027801b039e0194029806300be07e402d4065800e0da450f83d91c1e019415a987a80b7016ccd04065800e0da450f809d1c1e0bc401a405f80be3f5a031c00103620072029c001009e00440d886390bb2007410290610c92417a00ec6e115860072027c00103560862008c001003606c4027801103d6407c7f181ad00a64122008c001009e06c40088fe30036407c029904900b3071410c40538c96192482186e1208d0046000801b036207dc2e68053002201640e581630c720094cc9805b8c925faa012c1cf0396001c0128a1f1c1e0af408d4059800200440d881f70b9a011c0e290071c4240540318e96808f000410c4011800206c400d81f70b9a426c8598fef00b207140fb81f50036004411e804680b300040d8801b03ee1734859909b0c72067c0234053800206c400d85cd00b23fbc0e081c300a5016600081b10036173402880530382598a029c00104a101460008052809f000400d81b100b2016c02781f51f4a17347e986491fae0144029c1c70431014600081b103ea006c7d285cd1fa619247eb8f9f020e5bfc0288f64809f00040d8805900b604a400d8007203e3e7480c81070092013c0e58f690b9a0384029404f9c86407c094809701da013c15281cd018217c414840618116041c443889f116e5b2c6d2817f05720d541f1803480b707ac0f78f9c80b3000400d81b100b207c40f5901f207210dc03d805b209206cc10c405b800206c400d901f0c9619248219047020210d48174059800204a400d821900b601842e686390002071c0d8988f000e016415298e680b3000440d81b1311e030c003806500ce09b402c40658002067c40d81b1311e030c0038065322e1f3c03482b505a901a600390c104de09d45bc80351b9e0b4a032c4e109aa049415e40618b9a0004094801b039606c406196ff00c241447ba90b3020e0142030c0010252006c0e581b100c2416c72e94b100c6417a030c0010362030c00d96ff00c237547c38f912c96018e21b807b0c72001c2f882f9008d018600081070122055c0d8800700c21764a8d908705720d54062803480c3043c272952080b7000410c8129003606c40fb901f2032036c083804f03963da42e68053a08e014600086050c3618e42ec951b04626434cbb986d01ed013e0009019020e04a4b9881c72092192c3249043208e541407c9a69096e40ec27295a1207e616431c401b8002006c026c1bf0431012600086388037000400d8638808704cc0e9401b83be076430d80430002006c0db8218808f000407488be803700042e68383040e06c400382a5008e006c1184047a08e54c480a4043800207940cf881b0362001c02180fd0069010e00081e5033e077c0ec81e3040e186c10c800106aa176400389ab0b9a010c01b82a50102006c12c4043800206c4021905b2072467c803809102aa421a022c81b046e08fc38c4005831a18cc0024043800206c47e04041a4d21f92017c60b005d00ee306860702e100bea49926b25dd00b63069a9f2405003e395860d1bb900060179643000e003c0009929036a00b402080230032010c0418337008a00ea021c041005e590c03b8007000200b40568265085e214c11883410542027c34c803b8576023a017c041014a08e401780410462001c2e68415086200ec8cf402f80020104079402d8082005a000c007001e010cb218041015a008c03b8017000200bc0264001800e010c023802d0082005400781b5015a099400b81c900020d043cc87ed2c8601dc01198cf0c3608c421787ff1032026497a80490102254c12981772556589c1de80f12b8a052405e81f30c0a5654036404d800e010c023802d046e010400a800f036a02b400b81c900020d041a283550462173421787ff0706206409d9599076e0efc40586ad1cb20acc1b38ffe8093026c123808e808f010c0208007002a003c0da80ad04ca005c0e4800106821e641a287ed2c8601dc01198cf0c3608c421787ff103202d4129802f101249f41df86ad23de1e5409d949d01360bb4047402f937a254401794ee80031fb400c812701060884000833732110116056804900ed010e0208007008601fc0078045002e008c056807d003201dc9c1890512aa2af4218808f00764c92022c041000e10a401d84d680870294020c239008661cc003883d0081010e0218cfd000e003c011804318ee1f54003800f04ae09945418a87294e02244ea89d9184a633c4b6887332ee33cc30d87ed1cdd010e0228d35000e003c0238023008602349f4872d0222020416f8b64808f29640468022808b01140278007001e095ca5389cf25b2011c044804d00465714619404d800e003c12b94a7139e4b64026404f808a1f54003800f04ae22fc02394a7016e273c4b692d928de) (ReplayFast.packedGroup 6 0x10cc02e401fb05a06fc8eb4017800e011c3f4801b0006005c374872b107e02044f189e10556063c4b688710d5a529cce886050b76623c0dd8294802f001c023801b0a3a000c00b8207036e06ec0d281bf052a0204306825923ce405c7c990610b9254dc44e88912ea6078c7eb4017802e000c00d8029000e1f5441289d512da1ab493e85f7139e47eca4d841324625e943a7980f29ce10d48b28e7d00d6031401a801f181500a60038003018a006c15580810faa20944e791fb2936104cbd2874f00523234aac9a0900ea00bc20c8c0a8053000c3ea8825139e47ecd68401780061f5441289d512da011c1df801714da1ab401480070006006c15580810c1a14740db81bb037e479c0f181df244100a600187d5104a27544b683bf072a17242dd80170d5a273c8fd949b008e006c20b8419000e0aac040860d082600a403d814d0ab610dc0164029800e383c14b802901fe066447c94cd03666722014ce0f311e06cc0e394b12c96022c0969496802f1f542fb908d137e1ba4b0140038462000a008d26301ad000e00b8003003600440038055003600a404084d1031e09ac02786250fe6000c42189e312aa25b401585910b6211cc0189aaa8057001c15586ad02326a6c0ba402980aa013c0149851004500a600d80030023001c20980c501aa016a001c00700aa013cc63801b023a000c01b80d505fe0d2c00580810056004401493bf25ce25ac4b4874f2636279ca738c8c8023013c03880ea8017001c135824b051a0aac0c780dd008204ac14c8ec31f05000e02a804f023a002c00185cd0462467c85991e303e207e40fb905f010e3f4a001d8c70005002e00d800700aa0124005804f0a3a0aac04080110052074c02ed1a303ae07940ee81e120c2479c8248fd70c4a5fec02e90bc8053013c2098417295605c2008c6210c0e479c0f181d903be07947eb90612092468c0488417254e586c065400b800e015400d826b0092083c10682e500525d8c04181e303be0794a5580851e32468c8168011031e09c41f792791dfe2de40054085809e105c063817b02f2066c6464083841a5d8c02a804f023a01248f380e323c5015600d8007008b001400a8035000e6a342cd87c10f9e18cc0c699cd09b60014135881b01aa0b841319a4b051e0114101830f0ba6495c02a80a680e305bc0bc8deb029d00be2c8862b005d01963ea85b5240501560e380aa8003001c11b826b03320a0c000404189a201046fd402784ae000a008c00700220a4c0404011802213940e94011831a18142048071004e0bcc40d805503a20dfc1bd9475017e0b5c171822705a20efc04080650c1a61b402f80ad013e39dc17a801080e3181400d85cd00e26732024c10f000e01240c7801a809301240de8007041e083402f801b04d60afc14d82fb2c7101260de8007041e08340f1810f04960124135818f09a20a6c2a9963905ca000203fd853038a07b425c83df04f64eaa000c001012501f600080e480ef00040584037800200da03ac0010e1501c600080ce80070004001406f8002028a036c0010e1901a60008b3880cf0004d434065800208a2031c00111c901860008b0c80bf00040d840598002319a02bc0011941014e0008cb680a30004626404f8002057a021c00116fd00f60008d9c807700045eb40218002353a00ec0011aad006e00081b10022006c00e803b010200848f381d309de13b4aba91b3283e476a010c5cd000206c400e80110076181401091e28077000400e8011036217348f180010076181400897ff003a65dcc8682310ea661b490988bf2f9e03dccf299b916e900ee00080112ffe06c400e91e704ae17340008011003a06c411891e28057000404080c9082e00ea00ec01d0056189c679402b800234e200ec0010c461894680401b800200440d8801b003a3e5431186251a5216fc2e68f90803b000401e80010362004400e85cd0325007600080110362173410c81c730a5006e00080110362006c015804321723dd4bd0985301f20074d344043800200ac00881b10085013682494b3202d010e021804d1f2618ec31e8f9130363e3a026c0010079010e00081b11f2a00f60dd82188057006c0288025800206c40268f748037000400881b1040e006c01280511f2a3da40c9864502d25afc7c740258002081c00881b12f42614c25b80192cb20094b9a904a804b0004008801daffe346200dc0010362004400d8219036606bc00c401b800204ec10380110362001c0fe8219003600740e38f951ece064c6ea864529663e3c1aa923334d213ec02b99431efd0076000801103fa07fc0d897a130a6072c96280bf084a087408f83552eb9006e0e281c100333e5431f8f928023000400c80590002006431c8613031a176400e80110276006c2e68fdf0c0a186c0d88219038e008482f90151f22022c030908711560d54b7083830782698a010c00104626434cbb8705250601d200ec0010b9a006400d861b036242cc31c823132ee184c01e4019800218e4000801d0032004409d801b036217640c685cd004a1924118990d299a38fc1c188bf318e0082012c001039a417c80a810d303e5c44a98889d070622d4010818308122394cf68b65027a33f200ec0010032004400d81b1000e3fbc024818d216e04ec2e6988f216637a411593f302da616200cc001003600640e09a828033))) (q (ReplayFast.packedGroup 5 0x8c036800d06960354005807d00ee0202006c00705fe00d2002c0030046182400a8001000e0024029805900ce0ce4002806904ba102452c8bd300660044d3b89d5038e244c47882a703cd001609895cc8003005400380030faa006c1358001006a004c16586ad051a02049db89d512da003c00680050046005c40383cb0075005e3f58dac8027001c000821100690006003801b002e07b40098047038e06fc0668007002e01e400082c8802f000400780f1002e01cc0098047038a06fc00785cd028d005e0038013008e0714007834106fa181400194a713b621d44e7923113aa25b40e381bf0812003413982691b9e091403d8a1500963fcc209801706aa1f540218c8d007a0184ae68ea10f561afc35b90e68003001c00986050006011ca5389d512da0714007800d00360004177801d002f0d046d780208027011c003801306aa003c1c1801b0a3a102400b8f93003206dc0d2901720c2041c00f816503b63f5c06c94e1041e07740ef8895234600fc450956901e25c8c16494b8803f0d5400783832b32412200cc0130036003c1c183550812005c7c9851d216e00648248151003e4184cd480d51fad007e82481ab2b32405a00cc0070036000c007838306aa102400b94a7139e4b64006801903d6099cb9a98528033001c14a8081339a01ba00bc51d037607040d790b7202e41846d2889d112222a40779049002e53ec7568fd6802f001c14682ab031e134405e824902d2623a009c007003609ac00186090c1a008c04084db04960a540578046801f001c00980030036003402a8023001e001c30494a713aa25b43ea93e924fa020435682aa801f015c0318050801b001c00d851d0006011c00b86210c4a003c15580810c1a00340db81bb034a06fc80b8f9320c2022c0838181117222ec456889713725d4c82481db1fad003600380030faa006c00782ab01024edc4eb893b0e56183400b861b008e1fa400f90b72f423d5432281ed004a006427a800d097e1bdc14781592819009600380030faa006c00782ab01024edc4ea896d002e183400f90b70c860e5430d98530fd2099c31296c5216e02a40e591ff086a01340f491a2803f001c00187d50036003c1558081276e27544b680170c42186c02387e9036607140e3801f072a5c646f285cd0212064c80a808b0796421a00fc61b0b76190c2e49063032600ac7f7400f800e005c310861b008e1fa400d80030d5a00e4040860d001e16ec32186410b92007c014985300fe06cc0e380251fde4144015c08b2a6e041cbcd4029800e000c02380170c36006c01c80810c1a1fa4356800f0c86190400f827b00f60194310851d037e) (q (ReplayFast.packedGroup 1 0x5400080030036003c652800918aa009c71f4009801e002400684090015003e30482431a69002e5ba8ca5069664046c64005802a000c00080050036) (ReplayFast.packedGroup 0 0xbe006c0038045000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40948 : (runProg 6 (evenMask 217) (s40948,get4 s40948 0) p40948).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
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
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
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
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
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
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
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
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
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
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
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
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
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
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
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
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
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
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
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
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h42 h48 h64 h78 h79 h87 h96 h106 h107 h112 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s40948 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u121 Z3040 121),(R (R Z7136 u30 30) u64 64),(R u1 Z4 1)⟩,⟨(R u79 Z755 79),(R (R Z4152 u42 42) u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1533,(R Z5416 u124 124),Z1533,Z1533⟩,⟨Z2346,Z6106,Z2346,Z2346⟩⟩,⟨⟨(R u68 Z172 68),Z3357,Z7441,(R u68 Z172 68)⟩,⟨(R u4 Z986 4),Z4512,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1789,(R Z5539 u124 124),Z1789,Z1789⟩,⟨Z2607,Z6354,Z2607,Z2607⟩⟩,⟨⟨Z384,Z3589,Z7637,Z384⟩,⟨(R u87 Z1165 87),Z4690,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z1957,(R (R Z5716 u42 42) u106 106),Z1957,Z1957⟩,⟨(R u53 Z2736 53),(R Z6561 u30 30),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z3778,(R (R Z7762 u30 30) u64 64),(R (R Z621 u14 14) u15 15)⟩,⟨Z1340,Z5189,Z1340,Z1340⟩,⟨Z2068,(R (R Z5815 u107 107) u124 124),Z2068,Z2068⟩,⟨Z2897,(R (R Z6847 u30 30) u64 64),Z2897,Z2897⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3175,Z7221,(R u65 Z26 65)⟩,⟨(R u65 Z849 65),(R (R Z4276 u42 42) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u79 Z1591 79),Z5452,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u48 Z2404 48),(R Z6168 u64 64),(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨(R u65 Z214 65),Z3415,Z7468,(R u65 Z214 65)⟩,⟨(R u53 Z1041 53),(R (R (R Z4556 u42 42) u106 106) u107 107),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1834 4),(R Z5558 u107 107),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2658,Z6414,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z428 65),Z3633,Z7674,(R u65 Z428 65)⟩,⟨(R u32 Z1202 32),Z5076,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z1983,Z5746,Z1983,Z1983⟩,⟨(R u53 Z2756 53),Z6614,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u78 Z679 78),Z3823,Z7791,(R u78 Z679 78)⟩,⟨Z1373,(R (R Z5330 u42 42) u106 106),Z1373,Z1373⟩,⟨Z2190,(R Z5860 u124 124),Z2190,Z2190⟩,⟨(R u57 Z2916 57),Z6940,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z3233 u64 64),Z7280,(R u68 (R u65 Z64 65) 68)⟩,⟨Z901,(R (R Z4332 u42 42) u106 106),Z901,Z901⟩,⟨(R (R u32 Z1631 32) u64 64),(R (R Z5472 u42 42) u106 106),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u48 Z2459 48),(R Z6230 u64 64),(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨Z277,Z3488,Z7506,Z277⟩,⟨Z1095,(R (R Z4576 u42 42) u106 106),Z1095,Z1095⟩,⟨(R u53 Z1874 53),Z5661,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2681,Z6478,Z2681,Z2681⟩⟩,⟨⟨(R Z515 u15 15),Z3682,Z7699,(R Z515 u15 15)⟩,⟨(R u121 Z1265 121),(R Z5106 u107 107),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2013,(R (R (R Z5765 u42 42) u106 106) u124 124),Z2013,Z2013⟩,⟨(R u117 Z2787 117),(R Z6670 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u78 Z695 78),Z3860,Z7825,(R u78 Z695 78)⟩,⟨(R u32 Z1395 32),Z5368,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u48 Z2249 48),(R Z5990 u30 30),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u121 Z2937 121),(R Z7008 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z3314 u96 96) u112 112),(R Z7394 u64 64),(R u4 Z154 4)⟩,⟨(R Z943 u23 23),(R Z4412 u124 124),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R Z1738 u42 42),(R Z5500 u124 124),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6298,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u4 Z345 4),Z3534,(R Z7560 u64 64),(R u4 Z345 4)⟩,⟨Z1120,(R Z4606 u107 107),Z1120,Z1120⟩,⟨(R u117 Z1917 117),Z5693,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2715,(R Z6530 u64 64),Z2715,Z2715⟩⟩,⟨⟨(R u4 Z566 4),Z3733,(R Z7729 u64 64),(R u4 Z566 4)⟩,⟨Z1317,(R (R Z5152 u42 42) u106 106),Z1317,Z1317⟩,⟨Z2033,(R (R (R Z5787 u42 42) u106 106) u124 124),Z2033,Z2033⟩,⟨(R u117 (R u87 Z2845 87) 117),Z6720,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u79 Z739 79),Z3882,(R Z7845 u64 64),(R u79 Z739 79)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5392,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2304,Z6050,Z2304,Z2304⟩,⟨(R u121 Z2977 121),Z7048,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3075 u64 64),Z7155,(R u1 Z11 1)⟩,⟨(R u48 (R u32 Z777 32) 48),(R Z4178 u124 124),(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨(R u78 Z1543 78),(R (R Z5421 u42 42) u106 106),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u48 Z2351 48),Z6122,(R u48 Z2351 48),(R u48 Z2351 48)⟩⟩,⟨⟨(R u1 Z176 1),Z3375,(R Z7447 u30 30),(R u1 Z176 1)⟩,⟨(R u68 Z999 68),(R (R Z4516 u42 42) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1813 u107 107),(R (R Z5543 u42 42) u106 106),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2611,Z6366,Z2611,Z2611⟩⟩,⟨⟨(R u1 Z395 1),Z3595,(R Z7642 u64 64),(R u1 Z395 1)⟩,⟨(R u87 Z1175 87),(R Z4700 u124 124),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1964,(R Z5721 u107 107),Z1964,Z1964⟩,⟨(R u117 Z2741 117),(R (R Z6568 u30 30) u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z3786,(R (R Z7767 u30 30) u64 64),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1347,Z5313,Z1347,Z1347⟩,⟨(R Z2080 u112 112),(R Z5825 u124 124),(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨Z2901,(R Z6862 u64 64),Z2901,Z2901⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3182 u30 30) u64 64),(R Z7238 u30 30),(R u65 Z30 65)⟩,⟨Z866,Z4300,Z866,Z866⟩,⟨(R u79 Z1595 79),Z5456,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2412,Z6182,Z2412,Z2412⟩⟩,⟨⟨Z228,Z3422,(R Z7473 u64 64),Z228⟩,⟨(R u117 Z1056 117),(R (R Z4560 u42 42) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1848 68),Z5565,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2662,Z6430,Z2662,Z2662⟩⟩,⟨⟨Z440,Z3641,(R Z7681 u64 64),Z440⟩,⟨(R u87 Z1212 87),Z5087,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z1998,(R Z5751 u124 124),Z1998,Z1998⟩,⟨(R u53 Z2760 53),Z6630,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u78 Z683 78),Z3829,(R Z7802 u64 64),(R u78 Z683 78)⟩,⟨Z1377,Z5338,Z1377,Z1377⟩,⟨Z2198,Z5871,Z2198,Z2198⟩,⟨(R u57 Z2921 57),Z6968,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3242,(R Z7289 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨Z911,Z4352,Z911,Z911⟩,⟨Z1680,(R (R Z5478 u107 107) u124 124),Z1680,Z1680⟩,⟨(R u48 Z2467 48),Z6246,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),Z3495,(R Z7512 u30 30),(R (R Z306 u15 15) u23 23)⟩,⟨(R Z1102 u30 30),(R (R Z4581 u42 42) u106 106),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u53 Z1883 53),(R (R Z5667 u42 42) u106 106),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2690,(R Z6492 u64 64),Z2690,Z2690⟩⟩,⟨⟨(R u79 Z531 79),Z3689,(R Z7704 u64 64),(R u79 Z531 79)⟩,⟨(R u121 Z1274 121),Z5127,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2020,(R (R Z5775 u42 42) u106 106),Z2020,Z2020⟩,⟨(R u53 Z2807 53),Z6678,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z699 78),Z3864,Z7830,(R u78 Z699 78)⟩,⟨(R u32 Z1406 32),(R (R (R Z5373 u42 42) u106 106) u107 107),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u48 Z2261 48),Z6006,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u121 Z2941 121),Z7022,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3319,Z7416,(R u68 Z160 68)⟩,⟨Z952,Z4472,Z952,Z952⟩,⟨(R Z1760 u106 106),Z5508,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2560,(R Z6310 u30 30),Z2560,Z2560⟩⟩,⟨⟨(R u4 Z352 4),Z3550,Z7576,(R u4 Z352 4)⟩,⟨Z1125,(R Z4616 u107 107),Z1125,Z1125⟩,⟨Z1935,(R Z5699 u124 124),Z1935,Z1935⟩,⟨(R u53 Z2721 53),(R Z6537 u30 30),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z581 68),Z3739,(R Z7736 u30 30),(R u68 Z581 68)⟩,⟨Z1326,(R (R Z5156 u42 42) u106 106),Z1326,Z1326⟩,⟨(R u48 Z2041 48),(R Z5794 u107 107),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2859,(R Z6763 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z743 79),Z3886,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1470 u30 30),Z5396,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2319,(R Z6062 u30 30),Z2319,Z2319⟩,⟨(R u57 Z3000 57),Z7076,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u57 (R u53 Z3116 53) 57),(R Z7162 u64 64),(R u1 Z15 1)⟩,⟨Z811,Z4188,Z811,Z811⟩,⟨(R Z1548 u96 96),Z5427,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2382,Z6138,Z2382,Z2382⟩⟩,⟨⟨(R u1 Z186 1),Z3382,(R (R Z7452 u30 30) u64 64),(R u1 Z186 1)⟩,⟨(R u68 Z1008 68),Z4536,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1817 u107 107),(R (R (R Z5548 u42 42) u106 106) u124 124),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2621,Z6382,Z2621,Z2621⟩⟩,⟨⟨(R u1 Z402 1),Z3614,(R (R Z7651 u30 30) u64 64),(R u1 Z402 1)⟩,⟨(R u87 Z1179 87),Z4716,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1971,Z5726,Z1971,Z1971⟩,⟨(R u117 Z2747 117),Z6581,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u78 Z632 78),Z3794,(R Z7781 u64 64),(R u78 Z632 78)⟩,⟨Z1364,(R Z5318 u107 107),Z1364,Z1364⟩,⟨(R u57 Z2095 57),Z5833,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2905,(R Z6877 u64 64),Z2905,Z2905⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3200,(R (R Z7256 u30 30) u64 64),(R u65 Z34 65)⟩,⟨Z879,Z4310,Z879,Z879⟩,⟨(R u87 (R u79 Z1599 79) 87),Z5463,(R u87 (R u79 Z1599 79) 87),(R u87 (R u79 Z1599 79) 87)⟩,⟨Z2441,(R Z6194 u30 30),Z2441,Z2441⟩⟩,⟨⟨Z251,Z3428,(R Z7478 u64 64),Z251⟩,⟨(R u117 (R u87 Z1064 87) 117),(R (R Z4568 u42 42) u106 106),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u68 Z1857 68),Z5576,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2668,Z6450,Z2668,Z2668⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z3647,(R Z7688 u30 30),(R (R Z465 u14 14) u42 42)⟩,⟨(R Z1234 u96 96),(R Z5093 u107 107),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2004,(R (R (R Z5756 u42 42) u106 106) u107 107),Z2004,Z2004⟩,⟨Z2779,Z6646,Z2779,Z2779⟩⟩,⟨⟨(R u78 Z687 78),Z3833,(R Z7814 u64 64),(R u78 Z687 78)⟩,⟨Z1387,Z5357,Z1387,Z1387⟩,⟨Z2210,Z5962,Z2210,Z2210⟩,⟨(R u57 Z2928 57),Z6985,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3258,(R Z7306 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨Z916,Z4364,Z916,Z916⟩,⟨(R u65 Z1698 65),Z5483,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R u48 Z2477 48) u64 64),Z6262,(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩⟩,⟨⟨(R u79 Z322 79),Z3505,Z7518,(R u79 Z322 79)⟩,⟨Z1108,(R (R Z4585 u42 42) u106 106),Z1108,Z1108⟩,⟨(R u117 Z1900 117),(R (R Z5671 u42 42) u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2695,Z6502,Z2695,Z2695⟩⟩,⟨⟨(R u4 Z551 4),Z3716,(R Z7717 u64 64),(R u4 Z551 4)⟩,⟨(R u121 Z1280 121),Z5136,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2025,(R (R Z5779 u42 42) u106 106),Z2025,Z2025⟩,⟨(R u53 Z2818 53),Z6694,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u78 Z703 78),Z3874,Z7835,(R u78 Z703 78)⟩,⟨Z1418,(R (R Z5378 u42 42) u106 106),Z1418,Z1418⟩,⟨(R (R (R (R Z2291 u106 106) u107 107) u112 112) u124 124),Z6022,(R (R (R (R Z2291 u106 106) u107 107) u112 112) u124 124),(R (R (R (R Z2291 u106 106) u107 107) u112 112) u124 124)⟩,⟨(R u121 Z2945 121),Z7028,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3331,Z7428,(R u68 Z164 68)⟩,⟨Z967,(R (R Z4476 u42 42) u106 106),Z967,Z967⟩,⟨(R Z1764 u106 106),Z5528,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2576,Z6326,Z2576,Z2576⟩⟩,⟨⟨(R u68 Z366 68),Z3566,(R (R Z7596 u30 30) u64 64),(R u68 Z366 68)⟩,⟨(R u87 Z1156 87),Z4644,(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z1945,Z5707,Z1945,Z1945⟩,⟨(R u53 Z2725 53),(R Z6545 u30 30),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z589 68),Z3758,(R (R Z7753 u30 30) u64 64),(R u68 Z589 68)⟩,⟨Z1330,(R Z5163 u107 107),Z1330,Z1330⟩,⟨(R u48 Z2047 48),(R Z5806 u107 107),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2883 u64 64),Z6788,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u79 Z747 79),Z4125,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1478,Z5406,Z1478,Z1478⟩,⟨Z2323,Z6078,Z2323,Z2323⟩,⟨(R u57 Z3010 57),(R Z7108 u30 30),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 (R u117 Z3142 117) 121),(R Z7187 u64 64),(R u65 Z22 65)⟩,⟨Z833,Z4272,Z833,Z833⟩,⟨(R u32 Z1560 32),(R (R Z5444 u42 42) u106 106),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R (R Z2395 u106 106) u112 112),Z6154,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩⟩,⟨⟨(R u65 Z206 65),Z3388,Z7458,(R u65 Z206 65)⟩,⟨(R u68 Z1015 68),Z4552,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1827 4),(R Z5553 u107 107),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2639,Z6402,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z421 65),Z3619,(R Z7666 u64 64),(R u65 Z421 65)⟩,⟨(R u32 Z1193 32),(R Z4728 u124 124),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z1975,Z5731,Z1975,Z1975⟩,⟨(R u117 Z2752 117),(R Z6600 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u79 Z638 79),Z3801,(R Z7786 u64 64),(R u79 Z638 79)⟩,⟨Z1368,(R Z5324 u124 124),Z1368,Z1368⟩,⟨(R u57 Z2102 57),Z5837,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2909,(R Z6900 u64 64),Z2909,Z2909⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3208,(R Z7264 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨Z888,Z4322,Z888,Z888⟩,⟨(R u32 Z1623 32),(R (R Z5468 u42 42) u106 106),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R (R Z2448 u107 107) u112 112),Z6214,(R (R Z2448 u107 107) u112 112),(R (R Z2448 u107 107) u112 112)⟩⟩,⟨⟨(R u78 Z263 78),Z3445,(R Z7487 u64 64),(R u78 Z263 78)⟩,⟨Z1076,(R (R Z4572 u42 42) u106 106),Z1076,Z1076⟩,⟨(R u68 Z1863 68),Z5586,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2677,Z6462,Z2677,Z2677⟩⟩,⟨⟨(R Z490 u106 106),Z3672,(R Z7694 u30 30),(R Z490 u106 106)⟩,⟨(R u57 Z1248 57),Z5101,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2009,(R (R (R Z5760 u42 42) u106 106) u107 107),Z2009,Z2009⟩,⟨(R u117 Z2783 117),Z6658,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u78 Z691 78),Z3841,Z7820,(R u78 Z691 78)⟩,⟨Z1391,(R (R Z5363 u42 42) u106 106),Z1391,Z1391⟩,⟨Z2215,Z5978,Z2215,Z2215⟩,⟨(R u121 Z2932 121),(R Z6991 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3263,(R (R Z7361 u30 30) u64 64),(R u4 Z145 4)⟩,⟨(R Z938 u23 23),(R (R Z4382 u42 42) u106 106),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1718,Z5487,Z1718,Z1718⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6286,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u4 Z335 4),Z3527,(R (R Z7530 u30 30) u64 64),(R u4 Z335 4)⟩,⟨Z1115,(R Z4592 u107 107),Z1115,Z1115⟩,⟨(R u117 Z1909 117),Z5683,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2704,Z6515,Z2704,Z2704⟩⟩,⟨⟨(R u4 Z560 4),Z3722,(R Z7722 u64 64),(R u4 Z560 4)⟩,⟨(R Z1310 u30 30),Z5147,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2029,(R (R (R Z5783 u42 42) u106 106) u124 124),Z2029,Z2029⟩,⟨(R u117 Z2835 117),(R Z6706 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u79 Z735 79),Z3878,Z7840,(R u79 Z735 79)⟩,⟨(R (R Z1442 u96 96) u124 124),(R (R Z5387 u107 107) u124 124),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2295,Z6034,Z2295,Z2295⟩,⟨(R u57 Z2950 57),Z7034,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3351,(R Z7434 u30 30),(R u68 Z168 68)⟩,⟨(R u4 Z978 4),Z4500,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1776,(R Z5533 u107 107),Z1776,Z1776⟩,⟨Z2598,Z6342,Z2598,Z2598⟩⟩,⟨⟨(R u68 Z373 68),Z3575,(R Z7617 u64 64),(R u68 Z373 68)⟩,⟨(R u87 Z1161 87),Z4676,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z1951,(R (R Z5712 u42 42) u106 106),Z1951,Z1951⟩,⟨(R u53 Z2729 53),(R Z6553 u30 30),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z599,Z3762,(R Z7757 u30 30),Z599⟩,⟨Z1336,Z5171,Z1336,Z1336⟩,⟨Z2059,(R Z5810 u107 107),Z2059,Z2059⟩,⟨Z2891,Z6824,Z2891,Z2891⟩⟩,⟨⟨(R u79 Z751 79),Z4136,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1498,Z5411,Z1498,Z1498⟩,⟨Z2336,Z6094,Z2336,Z2336⟩,⟨(R u57 Z3014 57),Z7119,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3072,Z7140,(R u1 Z5 1)⟩,⟨(R u79 Z756 79),Z4160,(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R u78 Z1534 78),Z5417,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2347,Z6110,Z2347,Z2347⟩⟩,⟨⟨(R u68 Z173 68),Z3359,Z7442,(R u68 Z173 68)⟩,⟨(R u4 Z987 4),(R (R Z4513 u42 42) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1790,Z5540,Z1790,Z1790⟩,⟨Z2608,Z6358,Z2608,Z2608⟩⟩,⟨⟨Z387,Z3591,Z7638,Z387⟩,⟨(R u87 Z1167 87),Z4692,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z1961,(R Z5717 u107 107),Z1961,Z1961⟩,⟨(R u117 Z2737 117),(R Z6562 u30 30),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z3780,(R Z7763 u30 30),(R (R Z622 u14 14) u15 15)⟩,⟨Z1341,(R Z5190 u124 124),Z1341,Z1341⟩,⟨Z2072,(R Z5816 u107 107),Z2072,Z2072⟩,⟨Z2898,Z6851,Z2898,Z2898⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3179 u64 64),(R Z7226 u64 64),(R u65 Z27 65)⟩,⟨(R u65 Z851 65),Z4284,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1592,Z5453,Z1592,Z1592⟩,⟨(R u48 Z2406 48),Z6170,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨(R u65 Z218 65),Z3417,Z7469,(R u65 Z218 65)⟩,⟨(R u53 Z1043 53),(R (R Z4557 u42 42) u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1836 4),Z5562,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2659,Z6418,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z430 65),Z3635,(R Z7677 u64 64),(R u65 Z430 65)⟩,⟨(R Z1205 u23 23),Z5077,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z1984,Z5748,Z1984,Z1984⟩,⟨(R u53 Z2757 53),Z6618,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u78 Z680 78),Z3826,(R Z7793 u64 64),(R u78 Z680 78)⟩,⟨Z1374,Z5332,Z1374,Z1374⟩,⟨Z2193,(R Z5861 u124 124),Z2193,Z2193⟩,⟨(R u57 Z2917 57),Z6943,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z3234 u64 64),(R Z7282 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨Z903,(R Z4336 u107 107),Z903,Z903⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z5475 u107 107),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R u48 Z2461 48),(R Z6232 u64 64),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z281,Z3489,Z7507,Z281⟩,⟨(R Z1097 u30 30),(R (R (R Z4578 u42 42) u106 106) u124 124),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u53 Z1877 53),(R (R (R Z5663 u42 42) u106 106) u107 107),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2683,Z6482,Z2683,Z2683⟩⟩,⟨⟨Z517,Z3683,Z7700,Z517⟩,⟨(R u121 Z1268 121),Z5107,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2014,(R (R Z5766 u42 42) u106 106),Z2014,Z2014⟩,⟨(R u117 Z2788 117),(R Z6671 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u78 Z696 78),Z3861,(R Z7826 u64 64),(R u78 Z696 78)⟩,⟨Z1398,Z5369,Z1398,Z1398⟩,⟨Z2250,Z5994,Z2250,Z2250⟩,⟨(R u121 Z2938 121),(R Z7015 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R (R Z3315 u96 96) u112 112) u124 124),(R Z7396 u64 64),(R u4 Z155 4)⟩,⟨(R u87 Z944 87),Z4416,(R u87 Z944 87),(R u87 Z944 87)⟩,⟨Z1741,Z5501,Z1741,Z1741⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6302,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u4 Z346 4),Z3546,(R Z7566 u64 64),(R u4 Z346 4)⟩,⟨Z1121,(R Z4608 u107 107),Z1121,Z1121⟩,⟨Z1919,Z5694,Z1919,Z1919⟩,⟨(R Z2716 u124 124),(R Z6532 u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u68 Z574 68),Z3735,Z7730,(R u68 Z574 68)⟩,⟨Z1319,(R (R Z5153 u42 42) u106 106),Z1319,Z1319⟩,⟨(R u48 Z2035 48),(R (R Z5788 u42 42) u106 106),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u117 Z2846 117),Z6725,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u79 Z740 79),Z3883,(R Z7847 u64 64),(R u79 Z740 79)⟩,⟨Z1447,Z5393,Z1447,Z1447⟩,⟨Z2308,Z6054,Z2308,Z2308⟩,⟨(R u121 Z2979 121),(R Z7052 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3077 u64 64),(R Z7157 u64 64),(R u1 Z12 1)⟩,⟨(R u48 (R u32 Z778 32) 48),(R Z4180 u124 124),(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨Z1544,(R Z5422 u107 107),Z1544,Z1544⟩,⟨Z2356,Z6126,Z2356,Z2356⟩⟩,⟨⟨(R u1 Z180 1),Z3376,(R Z7448 u30 30),(R u1 Z180 1)⟩,⟨(R u68 Z1002 68),(R Z4518 u107 107),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1814,(R (R Z5545 u42 42) u106 106),Z1814,Z1814⟩,⟨Z2613,Z6370,Z2613,Z2613⟩⟩,⟨⟨(R u1 Z396 1),Z3596,(R Z7643 u30 30),(R u1 Z396 1)⟩,⟨(R u87 Z1176 87),Z4704,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1965,(R (R Z5722 u107 107) u124 124),Z1965,Z1965⟩,⟨(R u117 Z2742 117),Z6570,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z3787,(R (R Z7768 u30 30) u64 64),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1349,Z5315,Z1349,Z1349⟩,⟨(R Z2081 u112 112),Z5828,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨Z2902,(R Z6868 u64 64),Z2902,Z2902⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3183 u30 30),Z7242,(R u65 Z31 65)⟩,⟨Z869,(R Z4302 u124 124),Z869,Z869⟩,⟨(R u87 (R u79 Z1596 79) 87),Z5460,(R u87 (R u79 Z1596 79) 87),(R u87 (R u79 Z1596 79) 87)⟩,⟨Z2413,Z6186,Z2413,Z2413⟩⟩,⟨⟨Z244,Z3424,Z7474,Z244⟩,⟨(R u117 Z1058 117),(R (R Z4565 u42 42) u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1851 68),Z5573,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2665,Z6442,Z2665,Z2665⟩⟩,⟨⟨(R Z461 u14 14),Z3642,(R Z7684 u64 64),(R Z461 u14 14)⟩,⟨(R u87 Z1215 87),Z5088,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z1999,Z5752,Z1999,Z1999⟩,⟨(R u53 Z2761 53),Z6634,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u78 Z684 78),Z3830,Z7803,(R u78 Z684 78)⟩,⟨Z1381,Z5339,Z1381,Z1381⟩,⟨Z2204,(R Z5914 u30 30),Z2204,Z2204⟩,⟨(R u57 Z2922 57),(R Z6970 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3243,(R Z7291 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨Z913,Z4354,Z913,Z913⟩,⟨(R u65 Z1689 65),(R Z5479 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u48 Z2469 48),Z6250,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨(R (R Z307 u15 15) u23 23),Z3498,Z7513,(R (R Z307 u15 15) u23 23)⟩,⟨Z1103,(R (R Z4582 u42 42) u106 106),Z1103,Z1103⟩,⟨(R u53 Z1885 53),(R (R Z5668 u42 42) u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2691,(R Z6493 u30 30),Z2691,Z2691⟩⟩,⟨⟨(R Z543 u107 107),Z3690,Z7712,(R Z543 u107 107)⟩,⟨(R u121 Z1276 121),(R (R Z5128 u42 42) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2021,(R (R (R Z5776 u42 42) u106 106) u124 124),Z2021,Z2021⟩,⟨(R u53 Z2808 53),Z6682,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u78 Z700 78),Z3866,(R Z7831 u64 64),(R u78 Z700 78)⟩,⟨(R u32 Z1407 32),(R (R Z5374 u42 42) u106 106),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R Z2266 u42 42),Z6010,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z2942 121),Z7023,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3321,Z7421,(R u68 Z161 68)⟩,⟨(R u87 Z954 87),(R (R Z4473 u42 42) u106 106),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨Z1761,Z5521,Z1761,Z1761⟩,⟨Z2573,Z6314,Z2573,Z2573⟩⟩,⟨⟨(R u4 Z353 4),Z3551,(R Z7577 u64 64),(R u4 Z353 4)⟩,⟨Z1126,(R Z4620 u107 107),Z1126,Z1126⟩,⟨Z1937,Z5703,Z1937,Z1937⟩,⟨(R u53 Z2722 53),(R Z6538 u30 30),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z583 68),Z3741,(R (R Z7740 u30 30) u64 64),(R u68 Z583 68)⟩,⟨Z1327,(R Z5157 u107 107),Z1327,Z1327⟩,⟨(R u48 Z2044 48),(R Z5795 u107 107),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2878,Z6767,Z2878,Z2878⟩⟩,⟨⟨(R u79 Z744 79),Z3914,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1471 u30 30),Z5403,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2320,Z6066,Z2320,Z2320⟩,⟨(R u57 Z3001 57),Z7077,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u57 (R u53 Z3122 53) 57),Z7164,(R u1 Z18 1)⟩,⟨(R u1 Z814 1),Z4254,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1553,(R Z5428 u124 124),Z1553,Z1553⟩,⟨(R u78 Z2383 78),Z6142,(R u78 Z2383 78),(R u78 Z2383 78)⟩⟩,⟨⟨(R u1 Z187 1),Z3384,Z7455,(R u1 Z187 1)⟩,⟨(R u68 Z1010 68),Z4540,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1818,(R (R Z5549 u42 42) u106 106),Z1818,Z1818⟩,⟨Z2623,Z6386,Z2623,Z2623⟩⟩,⟨⟨(R u1 Z405 1),Z3615,Z7655,(R u1 Z405 1)⟩,⟨(R u87 Z1180 87),Z4718,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1972,Z5727,Z1972,Z1972⟩,⟨(R u117 Z2748 117),Z6582,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u78 Z633 78),Z3795,Z7782,(R u78 Z633 78)⟩,⟨Z1365,Z5319,Z1365,Z1365⟩,⟨(R u57 Z2097 57),Z5834,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2906,(R Z6880 u64 64),Z2906,Z2906⟩⟩⟩,⟨⟨⟨Z35,Z3205,Z7259,Z35⟩,⟨Z882,Z4311,Z882,Z882⟩,⟨(R u32 Z1611 32),(R (R (R Z5464 u42 42) u106 106) u107 107),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u79 Z2442 79),Z6202,(R u79 Z2442 79),(R u79 Z2442 79)⟩⟩,⟨⟨(R Z253 u14 14),Z3430,(R Z7482 u64 64),(R Z253 u14 14)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R (R Z4569 u42 42) u106 106),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u68 Z1859 68),Z5583,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2671,(R Z6453 u30 30),Z2671,Z2671⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z3649,(R Z7690 u30 30),(R (R Z466 u14 14) u42 42)⟩,⟨Z1235,Z5094,Z1235,Z1235⟩,⟨Z2005,(R (R (R Z5757 u42 42) u106 106) u107 107),Z2005,Z2005⟩,⟨(R u117 Z2780 117),(R Z6650 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u78 Z688 78),Z3835,(R Z7816 u64 64),(R u78 Z688 78)⟩,⟨Z1388,Z5359,Z1388,Z1388⟩,⟨Z2212,Z5966,Z2212,Z2212⟩,⟨(R u57 Z2929 57),Z6986,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3259,(R Z7342 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨Z917,Z4368,Z917,Z917⟩,⟨(R u65 Z1700 65),Z5484,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R u48 Z2478 48) u64 64),Z6270,(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩⟩,⟨⟨(R u87 Z323 87),Z3506,Z7520,(R u87 Z323 87)⟩,⟨Z1110,(R (R Z4586 u42 42) u106 106),Z1110,Z1110⟩,⟨(R u117 Z1903 117),(R Z5676 u107 107),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2696,Z6510,Z2696,Z2696⟩⟩,⟨⟨(R u4 Z554 4),Z3718,Z7718,(R u4 Z554 4)⟩,⟨Z1282,Z5137,Z1282,Z1282⟩,⟨Z2026,(R (R (R Z5780 u42 42) u106 106) u124 124),Z2026,Z2026⟩,⟨(R u53 Z2820 53),(R Z6698 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u79 Z732 79),Z3875,(R Z7836 u64 64),(R u79 Z732 79)⟩,⟨Z1422,(R (R (R Z5379 u42 42) u106 106) u124 124),Z1422,Z1422⟩,⟨(R (R (R Z2292 u106 106) u107 107) u124 124),(R Z6026 u64 64),(R (R (R Z2292 u106 106) u107 107) u124 124),(R (R (R Z2292 u106 106) u107 107) u124 124)⟩,⟨Z2946,(R Z7030 u64 64),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3337,Z7429,(R u68 Z165 68)⟩,⟨Z970,Z4484,Z970,Z970⟩,⟨Z1765,(R Z5529 u124 124),Z1765,Z1765⟩,⟨Z2581,Z6330,Z2581,Z2581⟩⟩,⟨⟨(R u68 Z367 68),Z3568,Z7599,(R u68 Z367 68)⟩,⟨(R u87 Z1157 87),Z4648,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z1947,(R (R (R Z5708 u42 42) u106 106) u107 107),Z1947,Z1947⟩,⟨(R u53 Z2726 53),(R Z6546 u30 30),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z590 68),Z3759,(R Z7754 u30 30),(R u68 Z590 68)⟩,⟨Z1331,(R Z5164 u107 107),Z1331,Z1331⟩,⟨(R u48 Z2050 48),(R Z5807 u107 107),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2884 u64 64),Z6790,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u79 Z748 79),Z4128,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1495,Z5407,Z1495,Z1495⟩,⟨Z2325,Z6082,Z2325,Z2325⟩,⟨(R u57 Z3011 57),Z7112,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u121 (R u117 Z3148 117) 121),Z7191,(R u65 Z23 65)⟩,⟨(R u65 Z840 65),(R (R Z4273 u42 42) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1566,Z5449,Z1566,Z1566⟩,⟨Z2401,Z6158,Z2401,Z2401⟩⟩,⟨⟨(R u65 Z207 65),Z3390,(R Z7460 u64 64),(R u65 Z207 65)⟩,⟨(R u68 Z1016 68),(R (R (R Z4553 u42 42) u106 106) u107 107),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1828 4),(R Z5555 u107 107),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2645,Z6406,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z422 65),Z3620,Z7668,(R u65 Z422 65)⟩,⟨(R u32 Z1196 32),Z4729,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z1976,(R Z5740 u124 124),Z1976,Z1976⟩,⟨Z2753,Z6602,Z2753,Z2753⟩⟩,⟨⟨(R u79 Z639 79),Z3803,Z7788,(R u79 Z639 79)⟩,⟨Z1369,Z5325,Z1369,Z1369⟩,⟨(R u121 Z2126 121),(R Z5854 u124 124),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2910,Z6914,Z2910,Z2910⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3209,(R Z7271 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨Z895,Z4328,Z895,Z895⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R Z5469 u42 42) u106 106),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u48 Z2455 48),Z6218,(R u48 Z2455 48),(R u48 Z2455 48)⟩⟩,⟨⟨(R u78 Z268 78),Z3446,(R Z7500 u64 64),(R u78 Z268 78)⟩,⟨Z1079,(R (R Z4573 u42 42) u106 106),Z1079,Z1079⟩,⟨(R u68 Z1864 68),(R (R Z5653 u42 42) u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2678,Z6466,Z2678,Z2678⟩⟩,⟨⟨Z493,Z3675,(R Z7695 u30 30),Z493⟩,⟨(R u57 Z1250 57),Z5103,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2010,(R (R Z5762 u42 42) u106 106),Z2010,Z2010⟩,⟨(R u117 Z2784 117),Z6662,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u78 Z692 78),Z3854,Z7821,(R u78 Z692 78)⟩,⟨Z1392,(R Z5364 u107 107),Z1392,Z1392⟩,⟨Z2242,Z5982,Z2242,Z2242⟩,⟨(R u121 Z2933 121),(R Z6996 u30 30),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3292,(R Z7369 u64 64),(R u4 Z149 4)⟩,⟨(R Z940 u23 23),(R (R Z4384 u42 42) u106 106),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R Z1734 u42 42),Z5494,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6290 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u4 Z339 4),Z3528,(R Z7538 u64 64),(R u4 Z339 4)⟩,⟨Z1116,(R Z4600 u107 107),Z1116,Z1116⟩,⟨(R u117 Z1911 117),(R Z5684 u124 124),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2705,Z6518,Z2705,Z2705⟩⟩,⟨⟨(R u4 Z561 4),Z3726,Z7723,(R u4 Z561 4)⟩,⟨(R Z1311 u30 30),(R (R (R Z5148 u42 42) u106 106) u107 107),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2030,(R (R Z5784 u42 42) u106 106),Z2030,Z2030⟩,⟨(R u117 (R u87 Z2836 87) 117),(R Z6710 u64 64),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u79 Z736 79),Z3879,(R Z7841 u64 64),(R u79 Z736 79)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z5388 u107 107),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2296,Z6038,Z2296,Z2296⟩,⟨(R u57 Z2951 57),(R Z7035 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3352,Z7438,(R u68 Z169 68)⟩,⟨(R u4 Z980 4),(R Z4502 u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1782,Z5534,Z1782,Z1782⟩,⟨Z2599,(R Z6346 u64 64),Z2599,Z2599⟩⟩,⟨⟨(R u68 Z377 68),Z3581,Z7620,(R u68 Z377 68)⟩,⟨(R u87 Z1162 87),(R Z4684 u124 124),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z1952,(R (R Z5713 u42 42) u106 106),Z1952,Z1952⟩,⟨(R u53 Z2731 53),(R Z6554 u30 30),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z618,Z3763,(R (R Z7758 u30 30) u64 64),Z618⟩,⟨Z1337,Z5182,Z1337,Z1337⟩,⟨Z2060,(R Z5812 u107 107),Z2060,Z2060⟩,⟨Z2892,(R Z6828 u64 64),Z2892,Z2892⟩⟩,⟨⟨(R u79 Z752 79),Z4144,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1499,(R Z5412 u124 124),Z1499,Z1499⟩,⟨Z2342,(R Z6098 u64 64),Z2342,Z2342⟩,⟨(R u57 Z3015 57),Z7123,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3073 u64 64),Z7141,(R u1 Z8 1)⟩,⟨(R u79 Z757 79),Z4172,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1535,Z5419,Z1535,Z1535⟩,⟨Z2348,Z6114,Z2348,Z2348⟩⟩,⟨⟨(R u68 Z174 68),Z3372,(R Z7443 u64 64),(R u68 Z174 68)⟩,⟨(R u4 Z989 4),(R (R Z4514 u42 42) u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1797,Z5541,Z1797,Z1797⟩,⟨Z2609,(R Z6361 u30 30),Z2609,Z2609⟩⟩,⟨⟨(R u1 Z389 1),Z3593,Z7639,(R u1 Z389 1)⟩,⟨(R u87 Z1169 87),Z4694,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z1962,(R Z5719 u107 107),Z1962,Z1962⟩,⟨(R u117 Z2738 117),(R (R Z6565 u30 30) u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z3783,(R Z7764 u30 30),(R (R Z623 u14 14) u15 15)⟩,⟨Z1344,(R Z5191 u124 124),Z1344,Z1344⟩,⟨(R Z2077 u112 112),Z5823,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨Z2899,Z6852,Z2899,Z2899⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3180 u30 30) u64 64),Z7232,(R u65 Z28 65)⟩,⟨Z859,Z4289,Z859,Z859⟩,⟨(R u87 (R u79 Z1593 79) 87),(R (R Z5454 u42 42) u106 106),(R u87 (R u79 Z1593 79) 87),(R u87 (R u79 Z1593 79) 87)⟩,⟨(R u48 Z2407 48),Z6174,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨(R u65 Z219 65),Z3418,Z7471,(R u65 Z219 65)⟩,⟨(R Z1044 u23 23),(R (R Z4558 u42 42) u106 106),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u4 Z1837 4),(R Z5563 u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2660,Z6422,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z431 65),Z3637,Z7678,(R u65 Z431 65)⟩,⟨(R u87 Z1209 87),(R (R Z5078 u42 42) u106 106),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z1986,Z5749,Z1986,Z1986⟩,⟨(R u53 Z2758 53),Z6622,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u78 Z681 78),Z3827,(R Z7795 u64 64),(R u78 Z681 78)⟩,⟨Z1375,Z5334,Z1375,Z1375⟩,⟨Z2194,Z5862,Z2194,Z2194⟩,⟨(R u57 Z2918 57),(R Z6945 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩⟩,⟨⟨⟨Z88,(R Z3235 u64 64),Z7285,Z88⟩,⟨Z905,Z4340,Z905,Z905⟩,⟨Z1659,(R Z5476 u107 107),Z1659,Z1659⟩,⟨(R u48 Z2463 48),Z6234,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z3491,Z7510,(R (R Z302 u15 15) u23 23)⟩,⟨(R Z1098 u30 30),(R (R (R Z4579 u42 42) u106 106) u124 124),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u53 Z1879 53),(R (R Z5664 u42 42) u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2684,Z6486,Z2684,Z2684⟩⟩,⟨⟨(R Z518 u15 15),Z3684,Z7701,(R Z518 u15 15)⟩,⟨(R u121 Z1270 121),(R Z5112 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2016,(R (R Z5767 u42 42) u106 106),Z2016,Z2016⟩,⟨(R u117 Z2789 117),Z6674,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u78 Z697 78),Z3862,Z7827,(R u78 Z697 78)⟩,⟨(R u32 Z1401 32),(R Z5370 u124 124),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2252,Z5998,Z2252,Z2252⟩,⟨(R u121 Z2939 121),Z7018,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R (R Z3316 u96 96) u112 112) u124 124),Z7399,(R u4 Z157 4)⟩,⟨(R u87 Z948 87),Z4418,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z1744,(R Z5506 u124 124),Z1744,Z1744⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6306,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u4 Z347 4),Z3547,Z7567,(R u4 Z347 4)⟩,⟨Z1123,(R (R Z4609 u107 107) u124 124),Z1123,Z1123⟩,⟨Z1924,(R Z5695 u124 124),Z1924,Z1924⟩,⟨(R Z2717 u124 124),(R Z6533 u30 30),(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u68 Z577 68),Z3737,(R Z7731 u64 64),(R u68 Z577 68)⟩,⟨Z1322,(R (R (R Z5154 u42 42) u106 106) u124 124),Z1322,Z1322⟩,⟨(R u48 Z2038 48),(R Z5792 u107 107),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u117 (R u87 Z2847 87) 117),(R Z6730 u64 64),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u79 Z741 79),Z3884,(R Z7848 u64 64),(R u79 Z741 79)⟩,⟨Z1461,(R Z5394 u124 124),Z1461,Z1461⟩,⟨Z2316,Z6058,Z2316,Z2316⟩,⟨(R u121 Z2981 121),Z7070,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3078 u64 64),Z7158,(R u1 Z13 1)⟩,⟨(R u79 (R u78 Z785 78) 79),Z4184,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨(R u78 Z1545 78),Z5423,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u48 Z2362 48),(R Z6129 u30 30),(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩,⟨⟨(R u1 Z181 1),Z3378,(R Z7449 u30 30),(R u1 Z181 1)⟩,⟨(R u68 Z1004 68),(R Z4520 u107 107),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1815 u107 107),(R (R Z5546 u42 42) u106 106),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2618,Z6374,Z2618,Z2618⟩⟩,⟨⟨(R u1 Z398 1),Z3609,(R Z7646 u30 30),(R u1 Z398 1)⟩,⟨(R u87 Z1177 87),Z4707,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1966,(R Z5723 u107 107),Z1966,Z1966⟩,⟨(R u117 Z2744 117),Z6574,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z3789,(R Z7775 u64 64),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1358,Z5316,Z1358,Z1358⟩,⟨(R Z2082 u112 112),(R Z5829 u124 124),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨Z2903,Z6869,Z2903,Z2903⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3197,Z7243,(R u65 Z32 65)⟩,⟨Z873,Z4308,Z873,Z873⟩,⟨(R u87 Z1597 87),(R Z5461 u124 124),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2415,Z6190,Z2415,Z2415⟩⟩,⟨⟨(R Z249 u14 14),Z3425,Z7475,(R Z249 u14 14)⟩,⟨(R u117 Z1059 117),(R (R Z4566 u42 42) u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1853 68),(R Z5574 u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2666,(R Z6446 u64 64),Z2666,Z2666⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z3644,(R Z7686 u64 64),(R (R Z462 u14 14) u42 42)⟩,⟨(R u87 Z1218 87),Z5090,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2001,(R (R (R Z5753 u42 42) u106 106) u107 107),Z2001,Z2001⟩,⟨(R u53 Z2762 53),Z6638,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u78 Z685 78),Z3831,(R Z7807 u64 64),(R u78 Z685 78)⟩,⟨Z1384,(R (R Z5353 u42 42) u106 106),Z1384,Z1384⟩,⟨Z2206,Z5954,Z2206,Z2206⟩,⟨(R u57 Z2926 57),(R Z6981 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3244,(R Z7292 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨Z914,Z4356,Z914,Z914⟩,⟨(R u65 Z1692 65),(R Z5480 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u48 Z2472 48),(R Z6253 u30 30),(R u48 Z2472 48),(R u48 Z2472 48)⟩⟩,⟨⟨(R u87 Z317 87),Z3500,Z7514,(R u87 Z317 87)⟩,⟨Z1104,(R (R Z4583 u42 42) u106 106),Z1104,Z1104⟩,⟨(R u53 Z1887 53),(R (R (R Z5669 u42 42) u106 106) u124 124),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2692,(R Z6494 u30 30),Z2692,Z2692⟩⟩,⟨⟨Z546,Z3691,Z7713,Z546⟩,⟨(R u121 Z1277 121),Z5130,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2023,(R (R Z5777 u42 42) u106 106),Z2023,Z2023⟩,⟨(R u53 Z2809 53),(R Z6686 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u78 Z701 78),Z3868,Z7833,(R u78 Z701 78)⟩,⟨(R u32 Z1412 32),(R (R Z5376 u42 42) u106 106),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R (R (R (R Z2289 u106 106) u107 107) u112 112) u124 124),Z6014,(R (R (R (R Z2289 u106 106) u107 107) u112 112) u124 124),(R (R (R (R Z2289 u106 106) u107 107) u112 112) u124 124)⟩,⟨(R u121 Z2943 121),Z7025,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3323,(R Z7424 u30 30),(R u68 Z162 68)⟩,⟨(R u87 Z956 87),(R (R Z4474 u42 42) u106 106),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R Z1762 u106 106),(R (R Z5522 u42 42) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2574,Z6318,Z2574,Z2574⟩⟩,⟨⟨(R u68 Z361 68),Z3563,Z7582,(R u68 Z361 68)⟩,⟨Z1127,Z4632,Z1127,Z1127⟩,⟨Z1939,(R Z5705 u124 124),Z1939,Z1939⟩,⟨(R u53 Z2723 53),(R Z6541 u30 30),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u68 Z586 68),Z3749,(R Z7746 u30 30),(R u68 Z586 68)⟩,⟨Z1328,(R Z5160 u107 107),Z1328,Z1328⟩,⟨(R u48 Z2045 48),(R Z5802 u107 107),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2880 u64 64),Z6781,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u79 Z745 79),Z3950,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1472 u30 30),Z5404,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2321,Z6070,Z2321,Z2321⟩,⟨(R u57 Z3002 57),Z7079,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u57 (R u53 Z3123 53) 57),(R Z7166 u64 64),(R u65 Z20 65)⟩,⟨(R u1 Z817 1),Z4258,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u32 Z1554 32),Z5429,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u78 Z2384 78),Z6146,(R u78 Z2384 78),(R u78 Z2384 78)⟩⟩,⟨⟨(R u1 Z192 1),Z3385,Z7456,(R u1 Z192 1)⟩,⟨(R u68 Z1012 68),(R Z4544 u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1822 4),(R (R Z5550 u42 42) u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2634,Z6394,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z415 65),Z3616,Z7656,(R u65 Z415 65)⟩,⟨(R u87 Z1181 87),Z4720,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1973,Z5728,Z1973,Z1973⟩,⟨(R u117 Z2750 117),Z6594,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u78 Z635 78),Z3799,Z7783,(R u78 Z635 78)⟩,⟨Z1366,Z5322,Z1366,Z1366⟩,⟨(R u57 Z2099 57),(R Z5835 u124 124),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2907,(R Z6882 u64 64),Z2907,Z2907⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3206,Z7260,(R u4 (R u1 Z36 1) 4)⟩,⟨Z885,Z4314,Z885,Z885⟩,⟨(R u32 Z1612 32),(R (R Z5465 u42 42) u106 106),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u79 Z2443 79),Z6206,(R u79 Z2443 79),(R u79 Z2443 79)⟩⟩,⟨⟨(R Z254 u14 14),Z3441,Z7484,(R Z254 u14 14)⟩,⟨(R u117 Z1067 117),(R (R Z4570 u42 42) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1860 68),(R Z5584 u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2672,(R Z6454 u30 30),Z2672,Z2672⟩⟩,⟨⟨(R u78 Z472 78),Z3651,(R Z7691 u30 30),(R u78 Z472 78)⟩,⟨(R u57 Z1239 57),Z5097,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2007,(R (R (R (R Z5758 u42 42) u106 106) u107 107) u124 124),Z2007,Z2007⟩,⟨(R u117 Z2781 117),(R Z6652 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u78 Z689 78),Z3837,Z7818,(R u78 Z689 78)⟩,⟨Z1389,Z5361,Z1389,Z1389⟩,⟨Z2213,Z5970,Z2213,Z2213⟩,⟨(R u121 Z2930 121),Z6987,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3260,Z7344,(R u68 (R u65 Z118 65) 68)⟩,⟨Z926,Z4374,Z926,Z926⟩,⟨(R u65 Z1703 65),(R Z5485 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R u48 Z2479 48) u64 64),Z6274,(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩⟩,⟨⟨(R u87 (R u79 Z327 79) 87),Z3517,(R Z7521 u64 64),(R u87 (R u79 Z327 79) 87)⟩,⟨Z1113,(R (R Z4587 u42 42) u106 106),Z1113,Z1113⟩,⟨(R u117 Z1905 117),(R Z5678 u107 107),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2698,Z6513,Z2698,Z2698⟩⟩,⟨⟨(R u4 Z555 4),Z3719,Z7720,(R u4 Z555 4)⟩,⟨Z1288,(R (R Z5138 u42 42) u106 106),Z1288,Z1288⟩,⟨Z2027,(R (R Z5781 u42 42) u106 106),Z2027,Z2027⟩,⟨(R u117 Z2833 117),(R Z6700 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u79 Z733 79),Z3876,Z7837,(R u79 Z733 79)⟩,⟨Z1423,(R (R Z5380 u42 42) u106 106),Z1423,Z1423⟩,⟨(R (R (R Z2293 u107 107) u112 112) u124 124),(R Z6028 u64 64),(R (R (R Z2293 u107 107) u112 112) u124 124),(R (R (R Z2293 u107 107) u112 112) u124 124)⟩,⟨(R u57 Z2947 57),Z7031,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3339,Z7430,(R u68 Z166 68)⟩,⟨(R u4 Z973 4),Z4494,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1770,Z5530,Z1770,Z1770⟩,⟨Z2582,Z6334,Z2582,Z2582⟩⟩,⟨⟨(R u68 Z371 68),Z3570,(R Z7604 u64 64),(R u68 Z371 68)⟩,⟨(R u87 Z1158 87),Z4674,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z1948,(R (R Z5709 u42 42) u106 106),Z1948,Z1948⟩,⟨(R u53 Z2727 53),(R Z6549 u30 30),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u68 Z592 68),Z3760,(R Z7755 u30 30),(R u68 Z592 68)⟩,⟨Z1332,(R Z5169 u124 124),Z1332,Z1332⟩,⟨Z2053,(R (R Z5808 u107 107) u124 124),Z2053,Z2053⟩,⟨(R Z2885 u64 64),(R Z6792 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u79 Z749 79),Z4132,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1496,Z5408,Z1496,Z1496⟩,⟨Z2332,Z6086,Z2332,Z2332⟩,⟨(R u57 Z3012 57),(R Z7117 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u121 (R u117 Z3149 117) 121),Z7197,(R u65 Z24 65)⟩,⟨(R u65 Z843 65),(R (R Z4274 u42 42) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1579 u15 15) u23 23),Z5450,(R (R Z1579 u15 15) u23 23),(R (R Z1579 u15 15) u23 23)⟩,⟨(R u48 Z2402 48),Z6162,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨(R u65 Z208 65),Z3412,Z7461,(R u65 Z208 65)⟩,⟨Z1023,(R (R (R Z4554 u42 42) u106 106) u107 107),Z1023,Z1023⟩,⟨(R u4 Z1831 4),(R (R Z5556 u107 107) u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2648,(R Z6409 u30 30),Z2648,Z2648⟩⟩,⟨⟨(R u65 Z424 65),Z3621,(R Z7672 u64 64),(R u65 Z424 65)⟩,⟨(R u32 Z1197 32),Z4732,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1977,Z5742,Z1977,Z1977⟩,⟨(R u53 Z2754 53),Z6606,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u79 Z640 79),Z3806,Z7789,(R u79 Z640 79)⟩,⟨Z1370,Z5326,Z1370,Z1370⟩,⟨(R u121 Z2128 121),Z5856,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2911,(R Z6916 u64 64),Z2911,Z2911⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3211,Z7275,(R u68 (R u65 Z62 65) 68)⟩,⟨Z897,(R (R Z4329 u42 42) u106 106),Z897,Z897⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R (R Z5470 u42 42) u106 106) u124 124),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R u48 Z2456 48),Z6222,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨(R u78 Z269 78),Z3477,Z7501,(R u78 Z269 78)⟩,⟨Z1082,(R (R Z4574 u42 42) u106 106),Z1082,Z1082⟩,⟨Z1865,Z5659,Z1865,Z1865⟩,⟨Z2679,Z6470,Z2679,Z2679⟩⟩,⟨⟨Z503,Z3677,(R (R Z7696 u30 30) u64 64),Z503⟩,⟨(R u57 Z1253 57),Z5104,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2011,(R (R Z5763 u42 42) u106 106),Z2011,Z2011⟩,⟨(R u117 Z2785 117),Z6666,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u78 Z693 78),Z3858,(R Z7822 u64 64),(R u78 Z693 78)⟩,⟨Z1393,Z5365,Z1393,Z1393⟩,⟨(R u48 Z2247 48),Z5986,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u121 Z2934 121),(R (R Z7000 u30 30) u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z3312 u96 96) u124 124),(R Z7387 u64 64),(R u4 Z152 4)⟩,⟨Z941,(R Z4388 u107 107),Z941,Z941⟩,⟨Z1735,(R Z5496 u124 124),Z1735,Z1735⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6292 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u4 Z340 4),Z3530,(R Z7551 u64 64),(R u4 Z340 4)⟩,⟨Z1117,(R Z4602 u107 107),Z1117,Z1117⟩,⟨(R u117 Z1913 117),Z5685,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R Z2713 u124 124),Z6526,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u4 Z563 4),Z3729,Z7724,(R u4 Z563 4)⟩,⟨(R Z1313 u30 30),(R (R Z5149 u42 42) u106 106),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2031,(R (R Z5785 u42 42) u106 106),Z2031,Z2031⟩,⟨(R u117 Z2843 117),(R Z6712 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u79 Z737 79),Z3880,(R Z7842 u64 64),(R u79 Z737 79)⟩,⟨(R Z1444 u124 124),(R Z5389 u107 107),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2299,Z6042,Z2299,Z2299⟩,⟨(R u57 Z2953 57),(R Z7036 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3353,Z7439,(R u68 Z170 68)⟩,⟨(R u4 Z982 4),(R Z4504 u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1787,Z5536,Z1787,Z1787⟩,⟨Z2601,(R Z6348 u64 64),Z2601,Z2601⟩⟩,⟨⟨(R u68 Z378 68),Z3586,(R Z7622 u64 64),(R u68 Z378 68)⟩,⟨(R u87 Z1163 87),Z4687,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z1954,(R (R (R Z5714 u42 42) u106 106) u124 124),Z1954,Z1954⟩,⟨(R u53 Z2732 53),(R Z6557 u30 30),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z619,Z3775,(R Z7759 u30 30),Z619⟩,⟨Z1338,Z5185,Z1338,Z1338⟩,⟨Z2062,(R Z5813 u107 107),Z2062,Z2062⟩,⟨Z2893,Z6834,Z2893,Z2893⟩⟩,⟨⟨(R u79 Z753 79),Z4148,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1531,Z5414,Z1531,Z1531⟩,⟨Z2344,(R Z6100 u64 64),Z2344,Z2344⟩,⟨(R u121 Z3036 121),(R Z7127 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3074 u64 64),(R Z7144 u64 64),(R u1 Z9 1)⟩,⟨Z758,Z4175,Z758,Z758⟩,⟨(R u78 Z1536 78),Z5420,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u48 Z2350 48),Z6118,(R u48 Z2350 48),(R u48 Z2350 48)⟩⟩,⟨⟨Z175,Z3373,(R Z7444 u30 30),Z175⟩,⟨(R u4 Z990 4),(R (R Z4515 u42 42) u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1803,(R (R (R Z5542 u42 42) u106 106) u107 107),Z1803,Z1803⟩,⟨Z2610,(R Z6362 u30 30),Z2610,Z2610⟩⟩,⟨⟨(R u1 Z392 1),Z3594,Z7641,(R u1 Z392 1)⟩,⟨(R u87 Z1174 87),Z4696,(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z1963,(R Z5720 u107 107),Z1963,Z1963⟩,⟨(R u117 Z2740 117),(R (R Z6566 u30 30) u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z3784,(R (R Z7765 u30 30) u64 64),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1346,Z5192,Z1346,Z1346⟩,⟨(R Z2078 u112 112),Z5824,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z2900,(R Z6855 u64 64),Z2900,Z2900⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3181 u30 30) u64 64),(R Z7237 u64 64),(R u65 Z29 65)⟩,⟨Z864,Z4296,Z864,Z864⟩,⟨(R u87 Z1594 87),(R Z5455 u107 107),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R u48 Z2409 48),Z6178,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z225,Z3420,Z7472,Z225⟩,⟨(R u117 (R u87 Z1053 87) 117),(R (R Z4559 u42 42) u106 106),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u4 Z1838 4),Z5564,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2661,Z6426,Z2661,Z2661⟩⟩,⟨⟨Z436,Z3639,Z7679,Z436⟩,⟨(R u87 Z1211 87),Z5080,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z1995,(R Z5750 u124 124),Z1995,Z1995⟩,⟨(R u53 Z2759 53),(R Z6626 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u78 Z682 78),Z3828,(R Z7796 u64 64),(R u78 Z682 78)⟩,⟨Z1376,Z5336,Z1376,Z1376⟩,⟨Z2196,(R Z5867 u124 124),Z2196,Z2196⟩,⟨(R u57 Z2920 57),(R Z6958 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3237,(R Z7286 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨Z908,Z4346,Z908,Z908⟩,⟨(R u1 Z1663 1),(R Z5477 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u48 Z2465 48),Z6238,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨(R Z303 u15 15),Z3493,(R Z7511 u64 64),(R Z303 u15 15)⟩,⟨(R Z1100 u30 30),(R (R (R Z4580 u42 42) u106 106) u124 124),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u53 Z1881 53),(R (R Z5666 u42 42) u106 106),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2689,(R Z6490 u64 64),Z2689,Z2689⟩⟩,⟨⟨(R u79 Z525 79),Z3686,Z7703,(R u79 Z525 79)⟩,⟨(R u121 Z1271 121),Z5114,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2018,(R (R Z5774 u42 42) u106 106),Z2018,Z2018⟩,⟨Z2806,Z6677,Z2806,Z2806⟩⟩,⟨⟨(R u78 Z698 78),Z3863,(R Z7829 u64 64),(R u78 Z698 78)⟩,⟨Z1403,Z5372,Z1403,Z1403⟩,⟨(R u48 Z2259 48),Z6002,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u121 Z2940 121),(R Z7021 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3317,Z7412,(R u4 Z158 4)⟩,⟨(R u87 Z950 87),Z4420,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z1750,(R Z5507 u124 124),Z1750,Z1750⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6309 u30 30),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u4 Z351 4),Z3548,Z7572,(R u4 Z351 4)⟩,⟨Z1124,(R (R Z4612 u107 107) u124 124),Z1124,Z1124⟩,⟨Z1928,Z5697,Z1928,Z1928⟩,⟨(R Z2718 u124 124),(R Z6534 u30 30),(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u68 Z580 68),Z3738,(R Z7735 u30 30),(R u68 Z580 68)⟩,⟨Z1325,(R (R Z5155 u42 42) u106 106),Z1325,Z1325⟩,⟨(R u48 Z2039 48),(R (R Z5793 u107 107) u124 124),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u117 (R u87 Z2848 87) 117),(R Z6747 u64 64),(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u79 Z742 79),Z3885,(R Z7850 u64 64),(R u79 Z742 79)⟩,⟨(R Z1469 u30 30),Z5395,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2318,(R Z6061 u30 30),Z2318,Z2318⟩,⟨Z2999,Z7071,Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u57 (R u53 Z3110 53) 57),Z7160,(R u1 Z14 1)⟩,⟨(R u79 (R u78 Z786 78) 79),Z4186,(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R u78 Z1546 78),Z5425,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R (R Z2373 u14 14) u42 42),(R Z6130 u30 30),(R (R Z2373 u14 14) u42 42),(R (R Z2373 u14 14) u42 42)⟩⟩,⟨⟨(R u1 Z182 1),Z3380,(R Z7450 u30 30),(R u1 Z182 1)⟩,⟨(R u68 Z1006 68),Z4524,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1816 u107 107),(R (R Z5547 u42 42) u106 106),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2620,Z6378,Z2620,Z2620⟩⟩,⟨⟨(R u1 Z401 1),Z3613,(R Z7647 u30 30),(R u1 Z401 1)⟩,⟨(R u87 Z1178 87),Z4708,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1968,(R Z5724 u107 107),Z1968,Z1968⟩,⟨(R u117 Z2745 117),Z6578,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u78 Z631 78),Z3793,Z7778,(R u78 Z631 78)⟩,⟨Z1363,(R (R Z5317 u42 42) u106 106),Z1363,Z1363⟩,⟨Z2083,Z5830,Z2083,Z2083⟩,⟨Z2904,(R Z6873 u64 64),Z2904,Z2904⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3199,(R Z7247 u64 64),(R u65 Z33 65)⟩,⟨Z875,Z4309,Z875,Z875⟩,⟨(R u79 Z1598 79),Z5462,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2418,(R Z6193 u30 30),Z2418,Z2418⟩⟩,⟨⟨(R Z250 u14 14),Z3427,Z7476,(R Z250 u14 14)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R (R Z4567 u42 42) u106 106),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u68 Z1854 68),Z5575,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2667,(R Z6448 u64 64),Z2667,Z2667⟩⟩,⟨⟨(R Z464 u42 42),Z3645,(R Z7687 u64 64),(R Z464 u42 42)⟩,⟨Z1221,(R (R Z5092 u42 42) u106 106),Z1221,Z1221⟩,⟨Z2003,(R (R (R Z5755 u42 42) u106 106) u107 107),Z2003,Z2003⟩,⟨(R u53 Z2763 53),Z6642,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u78 Z686 78),Z3832,(R Z7811 u64 64),(R u78 Z686 78)⟩,⟨Z1386,Z5355,Z1386,Z1386⟩,⟨Z2207,Z5958,Z2207,Z2207⟩,⟨(R u57 Z2927 57),Z6983,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3247,Z7302,(R u68 (R u65 Z115 65) 68)⟩,⟨Z915,(R Z4360 u124 124),Z915,Z915⟩,⟨(R u65 Z1694 65),Z5482,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R u48 Z2475 48) u64 64),(R Z6254 u30 30),(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩⟩,⟨⟨(R u87 (R u79 Z321 79) 87),Z3501,Z7517,(R u87 (R u79 Z321 79) 87)⟩,⟨Z1107,(R (R Z4584 u42 42) u106 106),Z1107,Z1107⟩,⟨(R u53 Z1891 53),(R (R Z5670 u42 42) u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2693,Z6498,Z2693,Z2693⟩⟩,⟨⟨(R u4 Z548 4),Z3692,Z7715,(R u4 Z548 4)⟩,⟨(R u121 Z1279 121),(R Z5135 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2024,(R (R Z5778 u42 42) u106 106),Z2024,Z2024⟩,⟨(R u53 Z2817 53),Z6690,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u78 Z702 78),Z3873,Z7834,(R u78 Z702 78)⟩,⟨(R u32 Z1413 32),(R (R Z5377 u42 42) u106 106),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R (R (R Z2290 u106 106) u107 107) u112 112),Z6018,(R (R (R Z2290 u106 106) u107 107) u112 112),(R (R (R Z2290 u106 106) u107 107) u112 112)⟩,⟨(R u121 Z2944 121),(R Z7026 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3327,Z7427,(R u68 Z163 68)⟩,⟨(R u87 Z961 87),(R (R Z4475 u42 42) u106 106),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R Z1763 u106 106),(R Z5523 u107 107),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2575,Z6322,Z2575,Z2575⟩⟩,⟨⟨(R u68 Z365 68),Z3564,Z7586,(R u68 Z365 68)⟩,⟨Z1128,(R Z4640 u124 124),Z1128,Z1128⟩,⟨Z1942,(R Z5706 u124 124),Z1942,Z1942⟩,⟨(R u53 Z2724 53),(R Z6542 u30 30),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z587 68),Z3756,(R (R Z7747 u30 30) u64 64),(R u68 Z587 68)⟩,⟨Z1329,(R (R Z5162 u107 107) u124 124),Z1329,Z1329⟩,⟨Z2046,(R (R Z5804 u107 107) u124 124),Z2046,Z2046⟩,⟨(R Z2881 u64 64),Z6787,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u79 Z746 79),(R Z3962 u124 124),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1473,(R Z5405 u124 124),Z1473,Z1473⟩,⟨Z2322,Z6074,Z2322,Z2322⟩,⟨(R u57 Z3003 57),(R Z7081 u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 (R u117 Z3136 117) 121),(R Z7169 u64 64),(R u65 Z21 65)⟩,⟨(R u1 Z823 1),Z4266,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u32 Z1557 32),Z5443,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u78 Z2394 78),Z6150,(R u78 Z2394 78),(R u78 Z2394 78)⟩⟩,⟨⟨(R u65 Z202 65),Z3386,Z7457,(R u65 Z202 65)⟩,⟨(R u68 Z1013 68),Z4548,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1825 4),(R Z5551 u107 107),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2635,(R Z6398 u64 64),Z2635,Z2635⟩⟩,⟨⟨(R u65 Z418 65),Z3617,(R Z7659 u64 64),(R u65 Z418 65)⟩,⟨Z1182,(R Z4724 u124 124),Z1182,Z1182⟩,⟨Z1974,Z5730,Z1974,Z1974⟩,⟨(R u117 Z2751 117),(R Z6598 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u79 Z637 79),Z3800,Z7784,(R u79 Z637 79)⟩,⟨Z1367,Z5323,Z1367,Z1367⟩,⟨(R u57 Z2100 57),(R Z5836 u124 124),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2908,Z6898,Z2908,Z2908⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3207,Z7261,(R u4 (R u1 Z37 1) 4)⟩,⟨Z887,Z4316,Z887,Z887⟩,⟨(R u32 Z1614 32),(R (R Z5467 u42 42) u106 106),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u79 Z2447 79),Z6210,(R u79 Z2447 79),(R u79 Z2447 79)⟩⟩,⟨⟨(R u78 Z262 78),Z3443,(R Z7485 u64 64),(R u78 Z262 78)⟩,⟨(R u117 Z1069 117),(R (R Z4571 u42 42) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1862 68),(R Z5585 u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2674,Z6458,Z2674,Z2674⟩⟩,⟨⟨(R u78 Z478 78),Z3671,(R Z7692 u30 30),(R u78 Z478 78)⟩,⟨(R u57 Z1242 57),(R Z5099 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2008,(R (R (R Z5759 u42 42) u106 106) u107 107),Z2008,Z2008⟩,⟨(R u117 Z2782 117),Z6654,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u78 Z690 78),Z3840,Z7819,(R u78 Z690 78)⟩,⟨Z1390,Z5362,Z1390,Z1390⟩,⟨Z2214,Z5974,Z2214,Z2214⟩,⟨(R u121 Z2931 121),Z6989,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3261,(R Z7352 u64 64),(R u4 Z144 4)⟩,⟨Z932,Z4380,Z932,Z932⟩,⟨Z1712,Z5486,Z1712,Z1712⟩,⟨Z2507,Z6278,Z2507,Z2507⟩⟩,⟨⟨Z334,Z3521,(R Z7526 u30 30),Z334⟩,⟨Z1114,(R (R Z4588 u42 42) u106 106),Z1114,Z1114⟩,⟨(R u117 Z1907 117),Z5681,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2699,Z6514,Z2699,Z2699⟩⟩,⟨⟨(R u4 Z557 4),Z3721,Z7721,(R u4 Z557 4)⟩,⟨Z1302,(R Z5145 u124 124),Z1302,Z1302⟩,⟨Z2028,(R (R Z5782 u42 42) u106 106),Z2028,Z2028⟩,⟨(R u117 Z2834 117),Z6702,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u79 Z734 79),Z3877,(R Z7839 u64 64),(R u79 Z734 79)⟩,⟨(R Z1441 u96 96),(R (R Z5381 u42 42) u106 106),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),Z6030,(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨(R u57 Z2948 57),(R Z7033 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3341,(R Z7433 u64 64),(R u68 Z167 68)⟩,⟨(R u4 Z976 4),Z4496,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1771,(R (R Z5532 u42 42) u106 106),Z1771,Z1771⟩,⟨Z2585,Z6338,Z2585,Z2585⟩⟩,⟨⟨(R u68 Z372 68),Z3574,Z7615,(R u68 Z372 68)⟩,⟨(R u87 Z1160 87),Z4675,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z1949,(R (R Z5711 u42 42) u106 106),Z1949,Z1949⟩,⟨(R u53 Z2728 53),(R Z6550 u30 30),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z595,Z3761,(R Z7756 u30 30),Z595⟩,⟨Z1335,Z5170,Z1335,Z1335⟩,⟨Z2057,(R Z5809 u107 107),Z2057,Z2057⟩,⟨Z2890,Z6795,Z2890,Z2890⟩⟩,⟨⟨(R u79 Z750 79),Z4134,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1497,(R Z5409 u124 124),Z1497,Z1497⟩,⟨Z2334,Z6090,Z2334,Z2334⟩,⟨(R u57 Z3013 57),(R Z7118 u30 30),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3158,(R Z7201 u64 64),(R u65 Z25 65)⟩,⟨(R u65 Z845 65),(R (R Z4275 u42 42) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u87 Z1590 87),(R Z5451 u124 124),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R u48 Z2403 48),(R Z6166 u64 64),(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨(R u65 Z212 65),Z3413,Z7466,(R u65 Z212 65)⟩,⟨(R u53 Z1032 53),(R (R (R Z4555 u42 42) u106 106) u107 107),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1833 4),(R Z5557 u107 107),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2649,(R Z6410 u30 30),Z2649,Z2649⟩⟩,⟨⟨(R u65 Z427 65),Z3632,Z7673,(R u65 Z427 65)⟩,⟨Z1198,Z5073,Z1198,Z1198⟩,⟨Z1982,(R Z5744 u124 124),Z1982,Z1982⟩,⟨(R u53 Z2755 53),Z6610,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u79 Z641 79),Z3814,(R Z7790 u64 64),(R u79 Z641 79)⟩,⟨Z1372,Z5329,Z1372,Z1372⟩,⟨(R (R Z2131 u106 106) u107 107),Z5859,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u57 Z2914 57),(R Z6931 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z3232 u64 64),(R Z7277 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨Z899,(R (R Z4330 u42 42) u106 106),Z899,Z899⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R Z5471 u42 42) u106 106),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u48 Z2458 48),Z6226,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨(R u78 Z274 78),Z3483,(R Z7502 u30 30),(R u78 Z274 78)⟩,⟨Z1088,(R (R Z4575 u42 42) u106 106),Z1088,Z1088⟩,⟨Z1871,(R Z5660 u124 124),Z1871,Z1871⟩,⟨Z2680,Z6474,Z2680,Z2680⟩⟩,⟨⟨(R Z514 u15 15),Z3680,Z7698,(R Z514 u15 15)⟩,⟨(R u57 Z1254 57),(R (R Z5105 u42 42) u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2012,(R (R Z5764 u42 42) u106 106),Z2012,Z2012⟩,⟨(R u117 Z2786 117),(R Z6669 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u78 Z694 78),Z3859,Z7824,(R u78 Z694 78)⟩,⟨Z1394,Z5367,Z1394,Z1394⟩,⟨(R u48 Z2248 48),(R Z5989 u30 30),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u121 Z2936 121),Z7005,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z7391 u64 64),(R u4 Z153 4)⟩,⟨(R Z942 u23 23),Z4392,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R Z1736 u42 42),Z5499,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6294,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u4 Z341 4),Z3531,(R Z7556 u64 64),(R u4 Z341 4)⟩,⟨Z1119,(R Z4604 u107 107),Z1119,Z1119⟩,⟨(R u117 Z1914 117),Z5686,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2714 u124 124),(R Z6529 u64 64),(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u4 Z564 4),Z3732,(R Z7726 u64 64),(R u4 Z564 4)⟩,⟨Z1316,(R (R Z5151 u42 42) u106 106),Z1316,Z1316⟩,⟨(R u48 Z2032 48),(R (R (R Z5786 u42 42) u106 106) u124 124),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u117 Z2844 117),Z6716,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u79 Z738 79),Z3881,Z7843,(R u79 Z738 79)⟩,⟨(R (R Z1445 u96 96) u124 124),Z5391,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2302,Z6046,Z2302,Z2302⟩,⟨(R u57 Z2955 57),Z7038,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3355,Z7440,(R u68 Z171 68)⟩,⟨(R u4 Z984 4),Z4508,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1788,Z5538,Z1788,Z1788⟩,⟨Z2602,Z6350,Z2602,Z2602⟩⟩,⟨⟨(R u68 Z379 68),Z3587,(R Z7633 u30 30),(R u68 Z379 68)⟩,⟨(R u87 Z1164 87),Z4688,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z1955,(R (R Z5715 u42 42) u106 106),Z1955,Z1955⟩,⟨(R u53 Z2735 53),(R Z6558 u30 30),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z3776,(R Z7760 u30 30),(R (R Z620 u14 14) u15 15)⟩,⟨Z1339,Z5186,Z1339,Z1339⟩,⟨Z2066,(R (R Z5814 u107 107) u124 124),Z2066,Z2066⟩,⟨Z2895,(R Z6838 u64 64),Z2895,Z2895⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4150 u42 42) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u78 Z1532 78),(R Z5415 u124 124),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2345,Z6102,Z2345,Z2345⟩,⟨(R u121 Z3038 121),(R Z7132 u30 30),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40948 ok40948)
